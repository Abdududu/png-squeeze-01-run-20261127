// png-squeeze-01-run-20261127 — entry v1.
//
// Squeezes 1280x720 RGBA screenshots into the smallest lossless PNG.
// Pipeline (per instance): decode to RGBA, enumerate the kit's scale forms
// (channel + palette by count / by luminance), try filter choices 0 / pairs /
// brute per form, keep the winner by zlib-6 file bytes, then re-encode the
// winner's raw stream with an optimal-parsing deflate (iterated dynamic
// Huffman tables, greedy block splitting) and keep whichever of that and
// Node zlib-9 is smaller. Deterministic: every budget is by work, never by
// the clock; no Date, no random, no environment input.
//
// Written from scratch for this bounty. Node 22, builtins only.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { deflateSync, inflateSync, inflateRawSync } from 'node:zlib';
import { pathToFileURL } from 'node:url';

// ---------------------------------------------------------------------------
// PNG codec (own implementation of the PNG / zlib container format)
// ---------------------------------------------------------------------------

const PNG_SIG = Uint8Array.of(137, 80, 78, 71, 13, 10, 26, 10);
const CHANS = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 };
const OK_CHUNKS = new Set(['IHDR', 'PLTE', 'tRNS', 'IDAT', 'IEND']);

const CRC_TAB = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = (c & 1) ? (0xedb88320 ^ (c >>> 1)) : (c >>> 1);
    t[n] = c;
  }
  return t;
})();

function crc32(buf, start, end) {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TAB[(c ^ buf[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}

function adler32(buf) {
  let a = 1, b = 0;
  for (let i = 0; i < buf.length;) {
    const end = Math.min(buf.length, i + 5552);
    for (; i < end; i++) { a += buf[i]; b += a; }
    a %= 65521; b %= 65521;
  }
  return ((b << 16) | a) >>> 0;
}

function chunkBytes(type, data, out, at) {
  const v = new DataView(out.buffer, out.byteOffset, out.byteLength);
  v.setUint32(at, data.length);
  out[at + 4] = type.charCodeAt(0);
  out[at + 5] = type.charCodeAt(1);
  out[at + 6] = type.charCodeAt(2);
  out[at + 7] = type.charCodeAt(3);
  out.set(data, at + 8);
  v.setUint32(at + 8 + data.length, crc32(out, at + 4, at + 8 + data.length));
  return at + 12 + data.length;
}

function pngOf(chunks) {
  let size = PNG_SIG.length;
  for (const [, d] of chunks) size += 12 + d.length;
  const out = new Uint8Array(size);
  out.set(PNG_SIG, 0);
  let at = PNG_SIG.length;
  for (const [t, d] of chunks) at = chunkBytes(t, d, out, at);
  return out;
}

function ihdrOf(w, h, ct) {
  const d = new Uint8Array(13);
  const v = new DataView(d.buffer);
  v.setUint32(0, w);
  v.setUint32(4, h);
  d[8] = 8;
  d[9] = ct;
  return d;
}

function paethPred(a, b, c) {
  const p = a + b - c;
  const pa = p > a ? p - a : a - p;
  const pb = p > b ? p - b : b - p;
  const pc = p > c ? p - c : c - p;
  if (pa <= pb && pa <= pc) return a;
  return pb <= pc ? b : c;
}

function unfilterRow(ft, src, prev, bpp, out) {
  const n = src.length;
  if (ft === 0) { out.set(src); return; }
  if (ft === 1) {
    for (let i = 0; i < n; i++) out[i] = src[i] + (i >= bpp ? out[i - bpp] : 0);
  } else if (ft === 2) {
    for (let i = 0; i < n; i++) out[i] = src[i] + (prev === null ? 0 : prev[i]);
  } else if (ft === 3) {
    for (let i = 0; i < n; i++) {
      out[i] = src[i] + (((i >= bpp ? out[i - bpp] : 0) + (prev === null ? 0 : prev[i])) >> 1);
    }
  } else {
    for (let i = 0; i < n; i++) {
      const a = i >= bpp ? out[i - bpp] : 0;
      const b = prev === null ? 0 : prev[i];
      const c = prev !== null && i >= bpp ? prev[i - bpp] : 0;
      out[i] = src[i] + paethPred(a, b, c);
    }
  }
}

// Decode a PNG (bit depth 8, colour types 0/2/3/4/6, the accepted chunks
// only) to RGBA. Returns { ok, why?, width, height, rgba }.
function decodePng(bytes) {
  const fail = (why) => ({ ok: false, why });
  if (!(bytes instanceof Uint8Array)) return fail('not bytes');
  if (bytes.length < 8) return fail('too short');
  for (let i = 0; i < 8; i++) if (bytes[i] !== PNG_SIG[i]) return fail('bad signature');
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = 8;
  let header = null, palette = null, trns = null;
  const idat = [];
  let idatDone = false, ended = false;
  while (at < bytes.length) {
    if (ended) return fail('bytes after IEND');
    if (at + 12 > bytes.length) return fail('chunk cut short');
    const len = view.getUint32(at);
    if (len > 0x7fffffff || at + 12 + len > bytes.length) return fail('chunk overruns file');
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    if (!/^[A-Za-z]{4}$/.test(type)) return fail('bad chunk type');
    if (crc32(bytes, at + 4, at + 8 + len) !== view.getUint32(at + 8 + len)) return fail(`${type} CRC mismatch`);
    const data = bytes.subarray(at + 8, at + 8 + len);
    at += 12 + len;
    if (!OK_CHUNKS.has(type)) return fail(`chunk ${type} not accepted`);
    if (header === null && type !== 'IHDR') return fail('first chunk is not IHDR');
    if (type !== 'IDAT' && idat.length > 0) idatDone = true;
    if (type === 'IHDR') {
      if (header !== null) return fail('IHDR twice');
      if (len !== 13) return fail('IHDR is not 13 bytes');
      const dv = new DataView(data.buffer, data.byteOffset, 13);
      header = { width: dv.getUint32(0), height: dv.getUint32(4), depth: data[8], colourType: data[9], compression: data[10], filter: data[11], interlace: data[12] };
      if (header.width === 0 || header.height === 0) return fail('zero size');
      if (header.depth !== 8) return fail('bit depth is not 8');
      if (!(header.colourType in CHANS)) return fail('bad colour type');
      if (header.compression !== 0 || header.filter !== 0) return fail('bad compression/filter method');
      if (header.interlace !== 0) return fail('interlaced');
    } else if (type === 'PLTE') {
      if (palette !== null) return fail('PLTE twice');
      if (header.colourType !== 3) return fail('PLTE without colour type 3');
      if (idat.length > 0) return fail('PLTE after IDAT');
      if (len === 0 || len % 3 !== 0 || len > 768) return fail('bad PLTE size');
      palette = data;
    } else if (type === 'tRNS') {
      if (trns !== null) return fail('tRNS twice');
      if (idat.length > 0) return fail('tRNS after IDAT');
      const ct = header.colourType;
      if (ct === 3) {
        if (palette === null) return fail('tRNS before PLTE');
        if (len > palette.length / 3) return fail('tRNS longer than palette');
      } else if (ct === 0 || ct === 2) {
        if (len !== (ct === 0 ? 2 : 6)) return fail('bad tRNS size');
        for (let i = 0; i < len; i += 2) if (data[i] !== 0) return fail('tRNS sample over 255');
      } else return fail('tRNS with colour type ' + ct);
      trns = data;
    } else if (type === 'IDAT') {
      if (idatDone) return fail('IDAT chunks not in a row');
      if (header.colourType === 3 && palette === null) return fail('IDAT before PLTE');
      idat.push(data);
    } else {
      if (len !== 0) return fail('IEND is not empty');
      ended = true;
    }
  }
  if (!ended) return fail('no IEND');
  if (idat.length === 0) return fail('no IDAT');
  const { width, height, colourType } = header;
  const bpp = CHANS[colourType];
  const stride = width * bpp;
  const expected = height * (stride + 1);
  let raw;
  try {
    raw = inflateSync(idat.length === 1 ? idat[0] : Buffer.concat(idat), { maxOutputLength: expected + 1 });
  } catch (e) {
    return fail('IDAT does not inflate: ' + String(e && e.message).split('\n')[0]);
  }
  if (raw.length !== expected) return fail(`IDAT inflates to ${raw.length}, not ${expected}`);
  const samples = new Uint8Array(height * stride);
  for (let y = 0; y < height; y++) {
    const ft = raw[y * (stride + 1)];
    if (ft > 4) return fail(`row ${y} filter ${ft}`);
    unfilterRow(ft, raw.subarray(y * (stride + 1) + 1, (y + 1) * (stride + 1)), y === 0 ? null : samples.subarray((y - 1) * stride, y * stride), bpp, samples.subarray(y * stride, (y + 1) * stride));
  }
  const n = width * height;
  const rgba = new Uint8Array(n * 4);
  if (colourType === 6) rgba.set(samples);
  else if (colourType === 2) {
    const key = trns === null ? -1 : (trns[1] << 16) | (trns[3] << 8) | trns[5];
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 3, d += 4) {
      rgba[d] = samples[s]; rgba[d + 1] = samples[s + 1]; rgba[d + 2] = samples[s + 2];
      rgba[d + 3] = ((samples[s] << 16) | (samples[s + 1] << 8) | samples[s + 2]) === key ? 0 : 255;
    }
  } else if (colourType === 0) {
    const key = trns === null ? -1 : trns[1];
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const g = samples[i];
      rgba[d] = rgba[d + 1] = rgba[d + 2] = g;
      rgba[d + 3] = g === key ? 0 : 255;
    }
  } else if (colourType === 4) {
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 2, d += 4) {
      rgba[d] = rgba[d + 1] = rgba[d + 2] = samples[s];
      rgba[d + 3] = samples[s + 1];
    }
  } else {
    const entries = palette.length / 3;
    const lut = new Uint8Array(entries * 4);
    for (let e = 0; e < entries; e++) {
      lut[e * 4] = palette[e * 3];
      lut[e * 4 + 1] = palette[e * 3 + 1];
      lut[e * 4 + 2] = palette[e * 3 + 2];
      lut[e * 4 + 3] = trns !== null && e < trns.length ? trns[e] : 255;
    }
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const e = samples[i];
      if (e >= entries) return fail(`pixel ${i} names palette entry ${e}`);
      rgba[d] = lut[e * 4]; rgba[d + 1] = lut[e * 4 + 1]; rgba[d + 2] = lut[e * 4 + 2]; rgba[d + 3] = lut[e * 4 + 3];
    }
  }
  return { ok: true, width, height, rgba };
}

// ---------------------------------------------------------------------------
// Image analysis, forms, filters, candidate selection
// ---------------------------------------------------------------------------

// What the image holds: opacity, greyness, and its colours when at most 256.
// A colour key packs RGBA into one exact integer (r*2^24 + g*2^16 + b*2^8 + a).
function analyse(rgba) {
  const n = rgba.length >>> 2;
  let opaque = true, grey = true;
  const counts = new Map();
  let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    const r = rgba[d], g = rgba[d + 1], b = rgba[d + 2], a = rgba[d + 3];
    if (a !== 255) opaque = false;
    if (r !== g || r !== b) grey = false;
    if (!many) {
      const key = r * 16777216 + g * 65536 + b * 256 + a;
      const k = counts.get(key);
      if (k === undefined) {
        if (counts.size >= 256) many = true;
        else counts.set(key, 1);
      } else counts.set(key, k + 1);
    }
  }
  const colours = many ? null : [...counts.entries()].map(([key, count]) => ({
    key, count,
    r: Math.floor(key / 16777216), g: Math.floor(key / 65536) % 256,
    b: Math.floor(key / 256) % 256, a: key % 256,
  }));
  return { opaque, grey, colours };
}

// The one fully transparent value the image may key by tRNS instead of an
// alpha channel: every non-opaque pixel is that exact value at alpha 0, and
// no opaque pixel shares the value. Null when there is none.
function transparentKey(rgba, grey) {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v;
    else if (key !== v) return null;
  }
  if (key === -1) return null;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (v === key) return null;
  }
  return key;
}

function samplesOf(rgba, ct) {
  const n = rgba.length >>> 2;
  if (ct === 6) return rgba;
  const ch = ct === 0 ? 1 : ct === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (ct === 0) out[s] = rgba[d];
    else if (ct === 4) { out[s] = rgba[d]; out[s + 1] = rgba[d + 3]; }
    else { out[s] = rgba[d]; out[s + 1] = rgba[d + 1]; out[s + 2] = rgba[d + 2]; }
  }
  return out;
}

// Palette entries in trial order: transparent ones first (by alpha), then by
// count (most common first) or by luminance.
function paletteForm(rgba, colours, order) {
  const lum = (c) => 299 * c.r + 587 * c.g + 114 * c.b;
  const entries = [...colours].sort((x, y) => {
    const ta = x.a === 255 ? 1 : 0, tb = y.a === 255 ? 1 : 0;
    if (ta !== tb) return ta - tb;
    if (ta === 0 && x.a !== y.a) return x.a - y.a;
    if (order === 'luminance') return lum(x) - lum(y) || x.key - y.key;
    return y.count - x.count || x.key - y.key;
  });
  const index = new Map(entries.map((c, i) => [c.key, i]));
  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  entries.forEach((c, i) => {
    plte[i * 3] = c.r; plte[i * 3 + 1] = c.g; plte[i * 3 + 2] = c.b;
    if (c.a !== 255) transparent = i + 1;
  });
  const trns = transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.a);
  const n = rgba.length >>> 2;
  const indices = new Uint8Array(n);
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    indices[i] = index.get(rgba[d] * 16777216 + rgba[d + 1] * 65536 + rgba[d + 2] * 256 + rgba[d + 3]);
  }
  return { plte, trns, indices };
}

// The forms an image can be written in: palette forms when it has at most
// 256 colours (a non-grey image then takes palette only), plus the channel
// form (grey / grey+alpha / RGB / RGBA, with a tRNS key when one exists).
function formsOf(rgba) {
  const { opaque, grey, colours } = analyse(rgba);
  const forms = [];
  if (colours !== null) {
    for (const order of ['count', 'luminance']) {
      const p = paletteForm(rgba, colours, order);
      forms.push({ colourType: 3, bpp: 1, samples: p.indices, plte: p.plte, trns: p.trns, order });
    }
    if (!grey) return forms;
  }
  const key = opaque ? null : transparentKey(rgba, grey);
  let ct, trns = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
  }
  const bpp = { 0: 1, 2: 3, 4: 2, 6: 4 }[ct];
  forms.push({ colourType: ct, bpp, samples: samplesOf(rgba, ct), plte: null, trns, order: null });
  return forms;
}

const chunkBytesOf = (form) => (form.plte === null ? 0 : 12 + form.plte.length) + (form.trns === null ? 0 : 12 + form.trns.length);
// PNG overhead besides IDAT data and PLTE/tRNS: signature 8 + IHDR 25 + IDAT header 12 + IEND 12.
const PNG_OVERHEAD = 57;

// Filter one row of `cur` (stride samples, bpp per pixel, `prev` the row
// above or null) by `type` into out.
function filterRow(type, cur, prev, bpp, out) {
  const n = cur.length;
  if (type === 0) { out.set(cur); return; }
  if (type === 1) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (i >= bpp ? cur[i - bpp] : 0);
  } else if (type === 2) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (prev === null ? 0 : prev[i]);
  } else if (type === 3) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (((i >= bpp ? cur[i - bpp] : 0) + (prev === null ? 0 : prev[i])) >> 1);
  } else {
    for (let i = 0; i < n; i++) {
      const a = i >= bpp ? cur[i - bpp] : 0;
      const b = prev === null ? 0 : prev[i];
      const c = prev !== null && i >= bpp ? prev[i - bpp] : 0;
      out[i] = cur[i] - paethPred(a, b, c);
    }
  }
}

const BRUTE_CONTEXT = 32768;
const BRUTE_LEVEL = 4;

// Distinct adjacent byte pairs in a filtered row (the 'pairs' heuristic).
function pairsOf(row, seen, stamp) {
  let n = 0;
  for (let i = 1; i < row.length; i++) {
    const pair = (row[i - 1] << 8) | row[i];
    if (seen[pair] !== stamp) { seen[pair] = stamp; n++; }
  }
  return n;
}

// The filtered raw stream of an image's samples by `choice`: a fixed filter
// 0..4 for every row, 'pairs' (fewest distinct byte pairs per row) or
// 'brute' (each row's filter by zlib-4 size after the previous 32 KiB).
function filtered(samples, width, height, bpp, choice) {
  const stride = width * bpp;
  const raw = new Uint8Array(height * (stride + 1));
  if (typeof choice === 'number') {
    for (let y = 0; y < height; y++) {
      const at = y * (stride + 1);
      raw[at] = choice;
      filterRow(choice, samples.subarray(y * stride, (y + 1) * stride), y === 0 ? null : samples.subarray((y - 1) * stride, y * stride), bpp, raw.subarray(at + 1, at + 1 + stride));
    }
    return raw;
  }
  const trial = Array.from({ length: 5 }, () => new Uint8Array(stride + 1));
  for (let t = 0; t < 5; t++) trial[t][0] = t;
  const seen = new Uint32Array(65536);
  let stamp = 0;
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    const before = raw.subarray(Math.max(0, at - BRUTE_CONTEXT), at);
    let type = 0, best = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRow(t, cur, prev, bpp, trial[t].subarray(1));
      let cost;
      if (choice === 'pairs') cost = pairsOf(trial[t].subarray(1), seen, ++stamp);
      else cost = deflateSync(trial[t], before.length === 0 ? { level: BRUTE_LEVEL, memLevel: 9 } : { level: BRUTE_LEVEL, memLevel: 9, dictionary: before }).length;
      if (cost < best) { best = cost; type = t; }
    }
    raw[at] = type;
    raw.set(trial[type].subarray(1), at + 1);
  }
  return raw;
}

// Candidate (form, filter) streams for one image, scored by zlib-6 file
// bytes; the winner is returned. Selection by compressed bytes, never by
// raw filtered size (raw size mis-ranks filters).
function selectWinner(rgba, width, height) {
  let best = null;
  for (const form of formsOf(rgba)) {
    const choices = form.colourType === 3 ? [0, 'brute'] : [0, 'pairs', 'brute'];
    for (const choice of choices) {
      const raw = filtered(form.samples, width, height, form.bpp, choice);
      const bytes = deflateSync(raw, { level: 6 }).length + chunkBytesOf(form) + PNG_OVERHEAD;
      if (best === null || bytes < best.bytes) best = { form, choice, raw, bytes };
    }
  }
  return best;
}

// ---------------------------------------------------------------------------
// DEFLATE tables, bit writer, Huffman codes
// ---------------------------------------------------------------------------

// Length codes 257..285 (index 0..28): base length, extra bits.
// Code 28 is exactly length 258 (0 extra bits); code 27 covers 227..257.
const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
// Distance codes 0..29: base distance, extra bits.
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];

// Highest length a length code covers: the next code's base minus one
// (code 27's high is 257, not 258 — 258 belongs to code 28 alone).
const lenHi = (c) => (c < 28 ? LEN_BASE[c + 1] - 1 : 258);
const distHi = (c) => (c < 29 ? DIST_BASE[c + 1] - 1 : 32768);

function lenCodeIndex(len) {
  let lo = 0, hi = 28;
  while (lo < hi) { const mid = (lo + hi + 1) >> 1; if (LEN_BASE[mid] <= len) lo = mid; else hi = mid - 1; }
  return lo;
}
function distCodeIndex(dist) {
  let lo = 0, hi = 29;
  while (lo < hi) { const mid = (lo + hi + 1) >> 1; if (DIST_BASE[mid] <= dist) lo = mid; else hi = mid - 1; }
  return lo;
}

// LSB-first bit packer. Huffman codes are written most-significant-bit
// first, so callers pass the bit-reversed code (see canonicalCodes).
class BitWriter {
  constructor() { this.bytes = []; this.acc = 0; this.nbits = 0; }
  writeBits(value, count) {
    this.acc |= (value << this.nbits) >>> 0;
    this.nbits += count;
    while (this.nbits >= 8) { this.bytes.push(this.acc & 0xff); this.acc >>>= 8; this.nbits -= 8; }
  }
  align() {
    if (this.nbits > 0) { this.bytes.push(this.acc & 0xff); this.acc = 0; this.nbits = 0; }
  }
  toBytes() {
    this.align();
    return Uint8Array.from(this.bytes);
  }
  get bitLength() { return this.bytes.length * 8 + this.nbits; }
}

// Length-limited Huffman code lengths from symbol frequencies.
// Builds a standard Huffman tree (heap, ties by smallest symbol, so the
// result is deterministic), then repairs any length over maxLen by clamping
// and lengthening the longest leaf first (tie-break smallest frequency)
// until the Kraft sum is exactly 1. Returns null when no complete
// length-limited code exists (caller falls back to fixed tables).
function huffmanLengths(freqs, maxLen) {
  const n = freqs.length;
  const used = [];
  for (let i = 0; i < n; i++) if (freqs[i] > 0) used.push(i);
  const L = new Array(n).fill(0);
  if (used.length === 0) return L;
  if (used.length === 1) { L[used[0]] = 1; return L; }
  // Min-heap of tree nodes { f, s, l, r }; s is the smallest symbol below.
  const heap = [];
  const less = (a, b) => a.f !== b.f ? a.f < b.f : a.s < b.s;
  const push = (node) => {
    heap.push(node);
    let i = heap.length - 1;
    while (i > 0) {
      const p = (i - 1) >> 1;
      if (!less(heap[i], heap[p])) break;
      [heap[i], heap[p]] = [heap[p], heap[i]];
      i = p;
    }
  };
  const pop = () => {
    const top = heap[0];
    const last = heap.pop();
    if (heap.length > 0) {
      heap[0] = last;
      let i = 0;
      for (;;) {
        const l = i * 2 + 1, r = l + 1;
        let m = i;
        if (l < heap.length && less(heap[l], heap[m])) m = l;
        if (r < heap.length && less(heap[r], heap[m])) m = r;
        if (m === i) break;
        [heap[i], heap[m]] = [heap[m], heap[i]];
        i = m;
      }
    }
    return top;
  };
  for (const s of used) push({ f: freqs[s], s, l: null, r: null });
  while (heap.length > 1) {
    const a = pop(), b = pop();
    push({ f: a.f + b.f, s: Math.min(a.s, b.s), l: a, r: b });
  }
  const walk = (node, depth) => {
    if (node.l === null) { L[node.s] = depth; return; }
    walk(node.l, depth + 1);
    walk(node.r, depth + 1);
  };
  walk(heap[0], 0);
  // A lone symbol at depth 0 cannot happen here (used.length >= 2), but
  // guard anyway: a depth-0 leaf would mean a single-symbol tree.
  for (const s of used) if (L[s] === 0) L[s] = 1;
  let maxL = 0;
  for (const s of used) if (L[s] > maxL) maxL = L[s];
  if (maxL <= maxLen) return L;
  for (const s of used) if (L[s] > maxLen) L[s] = maxLen;
  const T = 1 << maxLen;
  let S = 0;
  for (const s of used) S += 1 << (maxLen - L[s]);
  let guard = 0;
  while (S > T) {
    if (++guard > 100000) return null;
    let bi = -1, bLen = -1, bFreq = Infinity;
    for (const s of used) {
      if (L[s] >= maxLen) continue;
      if (L[s] > bLen || (L[s] === bLen && freqs[s] < bFreq)) { bi = s; bLen = L[s]; bFreq = freqs[s]; }
    }
    if (bi === -1) return null;
    const reduction = 1 << (maxLen - bLen - 1);
    if (S - reduction < T) return null; // lengthening would overshoot completeness
    L[bi]++;
    S -= reduction;
  }
  return S === T ? L : null;
}

// Canonical Huffman codes from lengths. Returns { rev } where rev[s] is the
// bit-reversed code value to feed to BitWriter.writeBits (DEFLATE writes
// Huffman codes most-significant-bit first into an LSB-first stream).
function canonicalRev(lengths) {
  let maxLen = 0;
  for (const l of lengths) if (l > maxLen) maxLen = l;
  const blCount = new Array(maxLen + 1).fill(0);
  for (const l of lengths) if (l) blCount[l]++;
  const nextCode = new Array(maxLen + 1).fill(0);
  let code = 0;
  for (let b = 1; b <= maxLen; b++) { code = (code + blCount[b - 1]) << 1; nextCode[b] = code; }
  const rev = new Array(lengths.length).fill(0);
  for (let s = 0; s < lengths.length; s++) {
    const l = lengths[s];
    if (!l) continue;
    const c = nextCode[l]++;
    let r = 0;
    for (let i = 0; i < l; i++) r = (r << 1) | ((c >> i) & 1);
    rev[s] = r;
  }
  return rev;
}

function fixedLitLengths() {
  const L = new Array(288).fill(0);
  for (let i = 0; i < 144; i++) L[i] = 8;
  for (let i = 144; i < 256; i++) L[i] = 9;
  for (let i = 256; i < 280; i++) L[i] = 7;
  for (let i = 280; i < 288; i++) L[i] = 8;
  return L;
}
function fixedDistLengths() { return new Array(30).fill(5); }

// ---------------------------------------------------------------------------
// Optimal-parsing deflate: pruned match finder, shortest-path parse
// ---------------------------------------------------------------------------

const INF = 1e9;
const MAX_MATCH = 258;
const WINDOW = 32768;
const HASH_BITS = 15;
const HASH_SIZE = 1 << HASH_BITS;
const NICE_LEN = 64;  // stop the chain walk once a match this long is found
const GOOD_LEN = 32;  // shrink the chain budget once a match this long is found

// 3-byte hash chains over the raw stream. Positions are global; the chains
// only ever hold positions already visited by the current parse, so a match
// can never reach into the future. Results are written into reusable fields
// (mLen/mDist/mCount) so the hot loop allocates nothing.
class Finder {
  constructor(data) {
    this.d = data;
    this.head = new Int32Array(HASH_SIZE);
    this.prev = new Int32Array(data.length);
    this.head.fill(-1);
    this.mLen = new Int32Array(2);
    this.mDist = new Int32Array(2);
    this.mCount = 0;
  }
  reset() { this.head.fill(-1); }
  hashAt(p) {
    const d = this.d;
    return ((d[p] << 10) ^ (d[p + 1] << 5) ^ d[p + 2]) & (HASH_SIZE - 1);
  }
  insert(p, h) {
    this.prev[p] = this.head[h];
    this.head[h] = p;
  }
  // Top-2 distinct-distance matches at position p (best first), written to
  // mLen/mDist, count in mCount. `seed` is the previous position's best
  // match [len, dist]: a match of length L at distance D at p-1 implies
  // length L-1 at D at p, for free. `h` is the precomputed hash at p.
  find(p, n, maxChain, seedLen, seedDist, h) {
    const d = this.d;
    this.mCount = 0;
    if (p + 3 > n) return 0;
    let bestLen = 0, bestDist = 0, secondLen = 0, secondDist = 0;
    if (seedLen >= 4) {
      bestLen = seedLen - 1;
      if (bestLen > MAX_MATCH) bestLen = MAX_MATCH;
      bestDist = seedDist;
    }
    if (bestLen >= n - p) {
      if (bestLen >= 3) { this.mLen[0] = bestLen; this.mDist[0] = bestDist; this.mCount = 1; }
      return this.mCount;
    }
    let chain = maxChain;
    let cand = this.head[h];
    let steps = 0;
    const maxLen = Math.min(MAX_MATCH, n - p);
    while (cand >= 0 && steps < chain) {
      steps++;
      const dist = p - cand;
      if (dist > WINDOW) break; // chains run newest-first; older is further
      if (bestLen > 0) {
        // Quick reject: only a candidate matching the bytes at bestLen and
        // bestLen-1 can beat the current best.
        if (d[cand + bestLen] !== d[p + bestLen] || d[cand + bestLen - 1] !== d[p + bestLen - 1]) {
          cand = this.prev[cand];
          continue;
        }
      }
      // True length. When this is the seed's own distance the bytes up to
      // bestLen already match, so extend from there.
      let len;
      if (dist === bestDist && bestLen > 0) {
        len = bestLen + 1;
        while (len < maxLen && d[cand + len] === d[p + len]) len++;
      } else {
        len = 0;
        while (len < maxLen && d[cand + len] === d[p + len]) len++;
      }
      if (len >= 3 && len > bestLen) {
        if (bestDist !== 0 && bestDist !== dist && bestLen > secondLen) { secondLen = bestLen; secondDist = bestDist; }
        bestLen = len; bestDist = dist;
        if (bestLen >= NICE_LEN) break;
        if (bestLen >= GOOD_LEN) chain = Math.min(chain, Math.max(32, maxChain >> 2));
      } else if (len >= 3 && dist !== bestDist && len > secondLen) {
        secondLen = len; secondDist = dist;
      }
      cand = this.prev[cand];
    }
    if (bestLen >= 3) { this.mLen[0] = bestLen; this.mDist[0] = bestDist; this.mCount = 1; }
    if (secondLen >= 3) { this.mLen[1] = secondLen; this.mDist[1] = secondDist; this.mCount = 2; }
    return this.mCount;
  }
}

// For a match of length L, the (emit length, length code) pairs the DP may
// end it at: the max length of each length code covering a length <= L,
// plus L itself. Table-independent, precomputed once; sorted ascending, so
// the last entries are the longest emits.
const EMIT = (() => {
  const table = [];
  for (let L = 0; L <= MAX_MATCH; L++) {
    const list = [];
    for (let c = 0; c < 29; c++) {
      if (LEN_BASE[c] > L) break;
      let emit = lenHi(c);
      if (emit > L) emit = L;
      if (emit < 3) continue;
      list.push([emit, c]);
    }
    table.push(list);
  }
  return table;
})();
// How many of the longest emit lengths to try per match. The full list
// (29) is REQUIRED for quality: capping at 4 cost ~4,000 B on the rich
// instance i002 (measured: 55,603 -> 51,593 B at p2/c64). The DP cost of
// the full list is managed by capping the chain and the pass count instead.
const MAX_EMITS = 29;

// Forward shortest-path parse of data[start..end) under the given Huffman
// tables (the cost model). litLen/distLen are code lengths (0 = no code,
// priced at infinity so the DP never emits that symbol). prevLen/prevDist
// are optional global arrays of the previous iteration's op starting at each
// absolute position (0 = none); that op is offered as an extra candidate so
// the previous parse always stays feasible. scratch holds reusable
// Int32Arrays of length >= end-start+1 (cost, opLen, opDist).
// Returns { reachable, cost } (cost includes the end-of-block symbol);
// opLen/opDist in scratch describe the op reaching each relative position
// (1 = literal, >= 3 = match of that length).
function optimalParse(data, start, end, litLen, distLen, finder, maxChain, prevLen, prevDist, scratch) {
  const m = end - start;
  const cost = scratch.cost, opLen = scratch.opLen, opDist = scratch.opDist;
  cost.fill(INF, 0, m + 1);
  cost[0] = 0;
  const lenBits = new Array(29);
  for (let c = 0; c < 29; c++) lenBits[c] = litLen[257 + c] === 0 ? INF : litLen[257 + c] + LEN_EXTRA[c];
  const distBits = new Array(30);
  for (let c = 0; c < 30; c++) distBits[c] = distLen[c] === 0 ? INF : distLen[c] + DIST_EXTRA[c];
  const litCost = new Array(288);
  for (let s = 0; s < 288; s++) litCost[s] = litLen[s] === 0 ? INF : litLen[s];
  // Relax one match (length L, distance D) from position i: try its longest
  // few emit lengths (the full length plus the largest code boundaries
  // below it) at their length-code costs.
  const relaxMatch = (i, base, L, D) => {
    const db = distBits[distCodeIndex(D)];
    if (db >= INF) return;
    const emits = EMIT[L];
    const from = emits.length > MAX_EMITS ? emits.length - MAX_EMITS : 0;
    for (let k = emits.length - 1; k >= from; k--) {
      const emit0 = emits[k][0];
      const lb = lenBits[emits[k][1]];
      if (lb >= INF) continue;
      let emit = emit0;
      if (i + emit > m) emit = m - i;
      if (emit < 3) continue;
      const nc = base + lb + db;
      if (nc < cost[i + emit]) { cost[i + emit] = nc; opLen[i + emit] = emit; opDist[i + emit] = D; }
    }
  };
  let seedLen = 0, seedDist = 0;
  for (let i = 0; i < m; i++) {
    const p = start + i;
    const h = p + 3 <= end ? finder.hashAt(p) : 0;
    const base = cost[i];
    if (base >= INF) { seedLen = 0; seedDist = 0; if (p + 3 <= end) finder.insert(p, h); continue; }
    const lc = litCost[data[p]];
    if (lc < INF) {
      const nc = base + lc;
      if (nc < cost[i + 1]) { cost[i + 1] = nc; opLen[i + 1] = 1; opDist[i + 1] = 0; }
    }
    const mc = p + 3 <= end ? finder.find(p, end, maxChain, seedLen, seedDist, h) : 0;
    let bestLen = 0, bestDist = 0;
    for (let k = 0; k < mc; k++) {
      const L = finder.mLen[k], D = finder.mDist[k];
      relaxMatch(i, base, L, D);
      if (L > bestLen) { bestLen = L; bestDist = D; }
    }
    if (prevLen !== null) {
      const pl = prevLen[p];
      if (pl >= 3) {
        let cl = pl;
        if (i + cl > m) cl = m - i;
        if (cl >= 3) {
          relaxMatch(i, base, cl, prevDist[p]);
          if (cl > bestLen) { bestLen = cl; bestDist = prevDist[p]; }
        }
      }
    }
    seedLen = bestLen; seedDist = bestDist;
    if (p + 3 <= end) finder.insert(p, h);
  }
  const total = cost[m] >= INF || litCost[256] >= INF ? INF : cost[m] + litCost[256];
  return { reachable: cost[m] < INF, cost: total };
}

// Reconstruct the op list from a parse: [{ start, len, dist }] with start
// relative to the parsed range, in order.
function reconstructOps(opLen, opDist, m) {
  const ops = [];
  let i = m;
  while (i > 0) {
    const len = opLen[i];
    if (len === 0) throw new Error('unreachable position in parse');
    ops.push({ start: i - len, len, dist: opDist[i] });
    i -= len;
  }
  ops.reverse();
  return ops;
}

// Start-indexed op arrays over a whole stream (for the next iteration's
// extra candidate): len[p] / dist[p] is the op starting at absolute p.
function opsToStartArrays(ops, n) {
  const len = new Int32Array(n);
  const dist = new Int32Array(n);
  for (const op of ops) { len[op.start] = op.len; dist[op.start] = op.dist; }
  return { len, dist };
}

// Split an op list at block boundaries so the pieces cover [0, n) exactly.
// An op straddling a boundary is split there; a piece shorter than 3 bytes
// becomes literals (one len-1 op per byte), since a match needs >= 3.
function splitOpsByBounds(ops, bounds) {
  const perBlock = [];
  for (let b = 0; b < bounds.length - 1; b++) perBlock.push([]);
  let b = 0;
  for (const op of ops) {
    while (b < bounds.length - 2 && op.start >= bounds[b + 1]) b++;
    let start = op.start, remaining = op.len, bb = b;
    while (remaining > 0 && bb < bounds.length - 1) {
      const e = bounds[bb + 1];
      const take = Math.min(remaining, e - start);
      if (take >= 3) perBlock[bb].push({ start, len: take, dist: op.dist });
      else for (let j = 0; j < take; j++) perBlock[bb].push({ start: start + j, len: 1, dist: 0 });
      remaining -= take;
      start = e;
      bb++;
    }
  }
  return perBlock;
}

// Ops of `ops` whose start lies in [s, e), lengths clamped to the range.
function sliceOps(ops, s, e) {
  const out = [];
  for (const op of ops) {
    if (op.start < s) continue;
    if (op.start >= e) break;
    let len = op.len;
    if (op.start + len > e) len = e - op.start;
    if (len < 1) continue;
    out.push({ start: op.start, len, dist: op.dist });
  }
  return out;
}

// Dynamic Huffman tables from an op list (frequencies of the literal /
// length-code and distance-code symbols, plus one end-of-block). Returns
// { litLen, distLen } or null when no length-limited code exists (caller
// falls back to fixed tables). A block needs at least two distance codes:
// with zero or one used, unused codes of length 1 are padded in.
function tablesFromOps(ops, data, start, lo, hi) {
  const freqLit = new Array(288).fill(0);
  const freqDist = new Array(30).fill(0);
  for (const op of ops) {
    if (op.len === 1) freqLit[data[start + op.start]]++;
    else { freqLit[257 + lenCodeIndex(op.len)]++; freqDist[distCodeIndex(op.dist)]++; }
  }
  freqLit[256]++;
  // When [lo, hi) is given, every distinct byte value in data[lo..hi) gets
  // a code (frequency 1 if the ops never emit it): a dynamic table built
  // only from the previous pass's ops can lack a code for a literal the new
  // parse needs (a byte the old parse always covered with matches), which
  // would make the parse unreachable. Giving every byte in the block a code
  // guarantees the DP can always fall back to literals.
  if (lo !== undefined && hi !== undefined) {
    for (let i = lo; i < hi; i++) if (freqLit[data[i]] === 0) freqLit[data[i]] = 1;
  }
  const litLen = huffmanLengths(freqLit, 15);
  if (litLen === null) return null;
  const distLen = huffmanLengths(freqDist, 15);
  if (distLen === null) return null;
  let usedDist = 0;
  for (let c = 0; c < 30; c++) if (freqDist[c] > 0) usedDist++;
  if (usedDist === 0) { distLen[0] = 1; distLen[1] = 1; }
  else if (usedDist === 1) {
    for (let c = 0; c < 30; c++) if (freqDist[c] === 0) { distLen[c] = 1; break; }
  }
  return { litLen, distLen };
}

// ---------------------------------------------------------------------------
// Block encoding, greedy block splitting, deflate driver
// ---------------------------------------------------------------------------

const FIX_LIT_LEN = fixedLitLengths();
const FIX_DIST_LEN = fixedDistLengths();
const FIX_LIT_REV = canonicalRev(FIX_LIT_LEN);
const FIX_DIST_REV = canonicalRev(FIX_DIST_LEN);
const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];

// RLE of a code-length sequence into code-length-code symbols:
// [symbol, extraValue, extraBits]. 16 repeats the previous length 3-6
// times, 17 repeats zero 3-10 times, 18 repeats zero 11-138 times.
function rleLengths(lens) {
  const out = [];
  let i = 0;
  const n = lens.length;
  while (i < n) {
    const v = lens[i];
    if (v === 0) {
      let run = 0;
      while (i + run < n && lens[i + run] === 0) run++;
      i += run;
      while (run >= 11) { const c = Math.min(run, 138); out.push([18, c - 11, 7]); run -= c; }
      if (run >= 3) { out.push([17, run - 3, 3]); run = 0; }
      while (run > 0) { out.push([0, 0, 0]); run--; }
    } else {
      out.push([v, 0, 0]);
      i++;
      let rep = 0;
      while (i + rep < n && lens[i + rep] === v) rep++;
      i += rep;
      while (rep >= 3) { const c = Math.min(rep, 6); out.push([16, c - 3, 2]); rep -= c; }
      while (rep > 0) { out.push([v, 0, 0]); rep--; }
    }
  }
  return out;
}

// The dynamic-block header for litLen/distLen, or null when no complete
// code-length code exists (caller falls back to a fixed block).
function buildDynamicHeader(litLen, distLen) {
  let maxLit = 256;
  for (let s = 287; s >= 257; s--) if (litLen[s] > 0) { maxLit = s; break; }
  const hlit = Math.max(257, maxLit + 1);
  let maxDist = 0;
  for (let s = 29; s >= 0; s--) if (distLen[s] > 0) { maxDist = s; break; }
  const hdist = Math.max(2, maxDist + 1);
  const lens = [];
  for (let s = 0; s < hlit; s++) lens.push(litLen[s]);
  for (let s = 0; s < hdist; s++) lens.push(distLen[s]);
  const rle = rleLengths(lens);
  const clFreq = new Array(19).fill(0);
  for (const [sym] of rle) clFreq[sym]++;
  const clLen = huffmanLengths(clFreq, 7);
  if (clLen === null) return null;
  let usedCl = 0;
  for (let s = 0; s < 19; s++) if (clFreq[s] > 0) usedCl++;
  if (usedCl < 2) return null;
  let hclen = 4;
  for (let k = 18; k >= 4; k--) if (clLen[CL_ORDER[k]] > 0) { hclen = k + 1; break; }
  return { hlit, hdist, hclen, clLen, rle };
}

function writeOps(writer, ops, data, litRev, litLen, distRev, distLen) {
  for (const op of ops) {
    if (op.len === 1) {
      const s = data[op.start];
      writer.writeBits(litRev[s], litLen[s]);
    } else {
      const lc = lenCodeIndex(op.len);
      writer.writeBits(litRev[257 + lc], litLen[257 + lc]);
      if (LEN_EXTRA[lc]) writer.writeBits(op.len - LEN_BASE[lc], LEN_EXTRA[lc]);
      const dc = distCodeIndex(op.dist);
      writer.writeBits(distRev[dc], distLen[dc]);
      if (DIST_EXTRA[dc]) writer.writeBits(op.dist - DIST_BASE[dc], DIST_EXTRA[dc]);
    }
  }
  writer.writeBits(litRev[256], litLen[256]);
}

// Encode one block with dynamic tables. Returns false when the dynamic
// header cannot be built (caller retries the block as fixed).
function encodeBlockDynamic(writer, ops, data, litLen, distLen, isLast) {
  const hdr = buildDynamicHeader(litLen, distLen);
  if (hdr === null) return false;
  writer.writeBits(isLast ? 1 : 0, 1);
  writer.writeBits(2, 2);
  writer.writeBits(hdr.hlit - 257, 5);
  writer.writeBits(hdr.hdist - 1, 5);
  writer.writeBits(hdr.hclen - 4, 4);
  for (let k = 0; k < hdr.hclen; k++) writer.writeBits(hdr.clLen[CL_ORDER[k]], 3);
  const clRev = canonicalRev(hdr.clLen);
  for (const [sym, extra, ebits] of hdr.rle) {
    writer.writeBits(clRev[sym], hdr.clLen[sym]);
    if (ebits > 0) writer.writeBits(extra, ebits);
  }
  writeOps(writer, ops, data, canonicalRev(litLen), litLen, canonicalRev(distLen), distLen);
  return true;
}

function encodeBlockFixed(writer, ops, data, isLast) {
  writer.writeBits(isLast ? 1 : 0, 1);
  writer.writeBits(1, 2);
  writeOps(writer, ops, data, FIX_LIT_REV, FIX_LIT_LEN, FIX_DIST_REV, FIX_DIST_LEN);
}

// Greedy block splitting on a parse's ops, by entropy: a split is taken
// when the two halves' estimated entropy plus one extra header beats the
// whole by more than a 64-bit margin. Split points lie on a 4 KiB grid and
// both sides stay at least 64 KiB. Returns the block boundaries.
function greedySplit(ops, data, start, end) {
  const GRID = 4096, MIN_BLOCK = 65536, MARGIN = 64, HEADER = 400;
  const points = [];
  for (let p = start; p < end; p += GRID) points.push(p);
  points.push(end);
  const G = points.length, W = 316;
  const pref = new Int32Array(G * W);
  const totLit = new Int32Array(G), totDist = new Int32Array(G);
  let oi = 0;
  for (let j = 1; j < G; j++) {
    pref.set(pref.subarray((j - 1) * W, j * W), j * W);
    totLit[j] = totLit[j - 1];
    totDist[j] = totDist[j - 1];
    while (oi < ops.length && ops[oi].start < points[j]) {
      const op = ops[oi];
      if (op.start >= points[j - 1]) {
        if (op.len === 1) { pref[j * W + data[op.start]]++; totLit[j]++; }
        else {
          pref[j * W + 257 + lenCodeIndex(op.len)]++; totLit[j]++;
          pref[j * W + 286 + distCodeIndex(op.dist)]++; totDist[j]++;
        }
      }
      oi++;
    }
  }
  const rangeBits = (a, b) => {
    const tl = totLit[b] - totLit[a], td = totDist[b] - totDist[a];
    let bits = 0;
    if (tl > 0) {
      for (let s = 0; s < 286; s++) {
        const c = pref[b * W + s] - pref[a * W + s];
        if (c > 0) bits += c * Math.log2(tl / c);
      }
    }
    if (td > 0) {
      for (let s = 0; s < 30; s++) {
        const c = pref[b * W + 286 + s] - pref[a * W + 286 + s];
        if (c > 0) bits += c * Math.log2(td / c);
      }
    }
    return bits;
  };
  const leaves = [];
  const stack = [[0, G - 1]];
  while (stack.length > 0) {
    const [a, b] = stack.pop();
    let bestK = -1, bestSaving = MARGIN;
    const whole = rangeBits(a, b);
    for (let k = a + 1; k < b; k++) {
      if (points[k] - points[a] < MIN_BLOCK) continue;
      if (points[b] - points[k] < MIN_BLOCK) continue;
      const saving = whole - rangeBits(a, k) - rangeBits(k, b) - HEADER;
      if (saving > bestSaving) { bestSaving = saving; bestK = k; }
    }
    if (bestK === -1) leaves.push([points[a], points[b]]);
    else { stack.push([bestK, b]); stack.push([a, bestK]); }
  }
  leaves.sort((x, y) => x[0] - y[0]);
  const bounds = [start];
  for (const [, e] of leaves) bounds.push(e);
  return bounds;
}

// Compress one filtered raw stream with the optimal deflate.
// cfg: { passes, maxChain }. Returns the raw deflate byte stream, or null
// when the parse or the self-check fails (caller falls back to zlib-9).
function compressRaw(raw, cfg) {
  const n = raw.length;
  const finder = new Finder(raw);
  const scratch = { cost: new Int32Array(n + 1), opLen: new Int32Array(n + 1), opDist: new Int32Array(n + 1) };
  finder.reset();
  const p1 = optimalParse(raw, 0, n, FIX_LIT_LEN, FIX_DIST_LEN, finder, cfg.maxChain, null, null, scratch);
  if (!p1.reachable) return null;
  const ops1 = reconstructOps(scratch.opLen, scratch.opDist, n);
  const bounds = greedySplit(ops1, raw, 0, n);
  let prevOps = ops1;
  let prevArrays = opsToStartArrays(ops1, n);
  // Per-block op lists from the first parse (split at the boundaries so
  // they cover [0, n) exactly); later passes overwrite them with re-parsed
  // ops.
  let blockOps = splitOpsByBounds(ops1, bounds);
  for (let pass = 2; pass <= cfg.passes; pass++) {
    blockOps = [];
    finder.reset();
    for (let b = 0; b < bounds.length - 1; b++) {
      const s = bounds[b], e = bounds[b + 1];
      const slice = sliceOps(prevOps, s, e);
      const t = tablesFromOps(slice, raw, 0, s, e);
      const litLen = t === null ? FIX_LIT_LEN : t.litLen;
      const distLen = t === null ? FIX_DIST_LEN : t.distLen;
      const pr = optimalParse(raw, s, e, litLen, distLen, finder, cfg.maxChain, prevArrays.len, prevArrays.dist, scratch);
      if (!pr.reachable) return null;
      const ops = reconstructOps(scratch.opLen, scratch.opDist, e - s);
      for (const op of ops) op.start += s;
      blockOps.push(ops);
    }
    prevOps = [];
    for (const ops of blockOps) for (const op of ops) prevOps.push(op);
    prevArrays = opsToStartArrays(prevOps, n);
  }
  const writer = new BitWriter();
  for (let b = 0; b < bounds.length - 1; b++) {
    const ops = blockOps[b];
    const isLast = b === bounds.length - 2;
    const t = tablesFromOps(ops, raw, 0, bounds[b], bounds[b + 1]);
    let ok = false;
    if (t !== null) ok = encodeBlockDynamic(writer, ops, raw, t.litLen, t.distLen, isLast);
    if (!ok) encodeBlockFixed(writer, ops, raw, isLast);
  }
  const out = writer.toBytes();
  try {
    const back = inflateRawSync(out);
    if (back.length !== n) return null;
    for (let i = 0; i < n; i++) if (back[i] !== raw[i]) return null;
  } catch (e) {
    return null;
  }
  return out;
}

// Wrap a raw deflate stream in a zlib stream (header 0x78da + adler32).
function zlibWrap(rawDeflate, raw) {
  const out = new Uint8Array(rawDeflate.length + 6);
  out[0] = 0x78; out[1] = 0xda;
  out.set(rawDeflate, 2);
  new DataView(out.buffer).setUint32(rawDeflate.length + 2, adler32(raw));
  return out;
}

// Deflate configuration by raw stream size (fixed work budgets, never the
// clock). Small streams are worth the most per byte saved (1 point on the
// smallest instance costs ~20 bytes, on the largest ~278), so they get a
// solid chain; medium streams gain the most from a long chain (i002:
// c128 51,693 B -> c256 49,965 B); big streams are low value per byte and
// get a short chain. p2 is the sweet spot everywhere (p3 gains <0.5% for
// ~1.5x the CPU). Calibrated to ~40 s CPU for the full 8-instance set
// against the 60 s grader budget (see hidden_files/sweep-v1).
function deflateConfig(rawLen) {
  if (rawLen <= 1100000) return { passes: 2, maxChain: 128 };
  if (rawLen <= 3000000) return { passes: 2, maxChain: 256 };
  return { passes: 2, maxChain: 32 };
}

// ---------------------------------------------------------------------------
// Per-instance pipeline and driver
// ---------------------------------------------------------------------------

function compressInstance(rgba, width, height) {
  const winner = selectWinner(rgba, width, height);
  const { form, raw } = winner;
  const chunks = chunkBytesOf(form);
  const z9 = deflateSync(raw, { level: 9 });
  let bestIdat = z9, bestMethod = 'zlib-9';
  const opt = compressRaw(raw, deflateConfig(raw.length));
  if (opt !== null) {
    const optIdat = zlibWrap(opt, raw);
    if (optIdat.length < z9.length) { bestIdat = optIdat; bestMethod = 'optimal'; }
  }
  const out = [['IHDR', ihdrOf(width, height, form.colourType)]];
  if (form.plte !== null) out.push(['PLTE', form.plte]);
  if (form.trns !== null) out.push(['tRNS', form.trns]);
  out.push(['IDAT', bestIdat]);
  out.push(['IEND', new Uint8Array(0)]);
  return {
    png: pngOf(out),
    bytes: bestIdat.length + chunks + PNG_OVERHEAD,
    method: bestMethod,
    colourType: form.colourType,
    choice: winner.choice,
  };
}

function main() {
  const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  for (const id of readdirSync(I).sort()) {
    const image = decodePng(new Uint8Array(readFileSync(join(I, id, 'image.png'))));
    if (!image.ok) throw new Error(`${id}/image.png: ${image.why}`);
    const { png } = compressInstance(image.rgba, image.width, image.height);
    mkdirSync(join(O, id), { recursive: true });
    writeFileSync(join(O, id, 'image.png'), png);
  }
}

const isMain = process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href;
if (isMain) main();

export { decodePng, pngOf, selectWinner, compressRaw, deflateConfig, compressInstance, greedySplit, optimalParse, reconstructOps, tablesFromOps, huffmanLengths, canonicalRev, zlibWrap, Finder, FIX_LIT_LEN, FIX_DIST_LEN, encodeBlockFixed, encodeBlockDynamic, BitWriter };
