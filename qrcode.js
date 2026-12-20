// ============================================================================
// Pure-JS ISO/IEC 18004 QR-Code Generator (Version 1-9, Error Correction M)
// Zero dependencies - rendert direkt auf HTML5 Canvas oder als SVG!
// ============================================================================
(function (root) {
  'use strict';

  // GF(256) mit Primitivpolynom x^8 + x^4 + x^3 + x^2 + 1 (0x11d)
  const EXP = new Uint8Array(512);
  const LOG = new Uint8Array(256);
  for (let i = 0, x = 1; i < 255; i++) {
    EXP[i] = x;
    LOG[x] = i;
    x <<= 1;
    if (x & 0x100) x ^= 0x11d;
  }
  for (let i = 255; i < 512; i++) EXP[i] = EXP[i - 255];

  function gfMul(a, b) {
    return (a === 0 || b === 0) ? 0 : EXP[LOG[a] + LOG[b]];
  }

  function rsGenerator(degree) {
    let poly = [1];
    for (let i = 0; i < degree; i++) {
      const next = new Array(poly.length + 1).fill(0);
      const factor = EXP[i];
      for (let j = 0; j < poly.length; j++) {
        next[j] ^= poly[j];
        next[j + 1] ^= gfMul(poly[j], factor);
      }
      poly = next;
    }
    return poly;
  }

  function rsRemainder(data, ecLen) {
    const gen = rsGenerator(ecLen);
    const rem = new Uint8Array(ecLen);
    for (let i = 0; i < data.length; i++) {
      const factor = data[i] ^ rem[0];
      for (let j = 0; j < ecLen - 1; j++) rem[j] = rem[j + 1];
      rem[ecLen - 1] = 0;
      if (factor !== 0) {
        for (let j = 0; j < ecLen; j++) rem[j] ^= gfMul(gen[j + 1], factor);
      }
    }
    return rem;
  }

  // ISO/IEC 18004 Version 1..9, EC Level M (00)
  // [ver, totalCw, ecPerBlock, g1Blocks, g1Data, g2Blocks, g2Data, alignCoords, verBits]
  const VERSIONS = [
    null,
    [1,  26, 10, 1, 16, 0,  0, [],            0],
    [2,  44, 16, 1, 28, 0,  0, [6, 18],       0],
    [3,  70, 26, 1, 44, 0,  0, [6, 22],       0],
    [4, 100, 18, 2, 32, 0,  0, [6, 26],       0],
    [5, 134, 24, 2, 43, 0,  0, [6, 30],       0],
    [6, 172, 16, 4, 27, 0,  0, [6, 34],       0],
    [7, 196, 18, 4, 31, 0,  0, [6, 22, 38],   0x07c94],
    [8, 242, 22, 2, 38, 2, 39, [6, 24, 42],   0x085bc],
    [9, 292, 22, 3, 36, 2, 37, [6, 26, 46],   0x09a99]
  ];

  // Format-Info-Bits für EC Level M (00) und Maske 0..7 (bereits XOR 0x5412)
  const FORMAT_M = [0x5412, 0x5125, 0x5e7c, 0x5b4b, 0x45f9, 0x40ce, 0x4f97, 0x4aa0];

  const MASKS = [
    (r, c) => (r + c) % 2 === 0,
    (r, c) => r % 2 === 0,
    (r, c) => c % 3 === 0,
    (r, c) => (r + c) % 3 === 0,
    (r, c) => (Math.floor(r / 2) + Math.floor(c / 3)) % 2 === 0,
    (r, c) => ((r * c) % 2 + (r * c) % 3) === 0,
    (r, c) => (((r * c) % 2 + (r * c) % 3) % 2) === 0,
    (r, c) => (((r + c) % 2 + (r * c) % 3) % 2) === 0
  ];

  function toUtf8Bytes(str) {
    if (typeof TextEncoder !== 'undefined') {
      return Array.from(new TextEncoder().encode(str));
    }
    const out = [];
    for (let i = 0; i < str.length; i++) {
      let ch = str.charCodeAt(i);
      if (ch < 0x80) out.push(ch);
      else if (ch < 0x800) out.push(0xc0 | (ch >> 6), 0x80 | (ch & 0x3f));
      else out.push(0xe0 | (ch >> 12), 0x80 | ((ch >> 6) & 0x3f), 0x80 | (ch & 0x3f));
    }
    return out;
  }

  function encodeMatrix(text) {
    const bytes = toUtf8Bytes(String(text));
    // Passende Version wählen (Byte-Mode-Header = 4 + 8 = 12 Bits = 1.5 Bytes, +4 Terminator)
    let cfg = null;
    for (let v = 1; v <= 9; v++) {
      const cap = VERSIONS[v][3] * VERSIONS[v][4] + VERSIONS[v][5] * VERSIONS[v][6];
      if (bytes.length + 2 <= cap) { cfg = VERSIONS[v]; break; }
    }
    if (!cfg) throw new Error('QR-Text zu lang (max. 178 Bytes)');

    const [ver, totalCw, ecLen, g1B, g1D, g2B, g2D, alignCoords, verBits] = cfg;
    const dataCap = g1B * g1D + g2B * g2D;

    // 1. Bitstream bauen (Byte-Modus 0100 + 8-Bit Länge + Daten + Terminator + Padding)
    const bits = [];
    const pushBits = (val, len) => {
      for (let i = len - 1; i >= 0; i--) bits.push((val >> i) & 1);
    };
    pushBits(0b0100, 4);
    pushBits(bytes.length, 8);
    for (let i = 0; i < bytes.length; i++) pushBits(bytes[i], 8);
    const maxBits = dataCap * 8;
    pushBits(0, Math.min(4, maxBits - bits.length));
    while (bits.length % 8 !== 0) bits.push(0);

    const dataCw = [];
    for (let i = 0; i < bits.length; i += 8) {
      let b = 0;
      for (let j = 0; j < 8; j++) b = (b << 1) | bits[i + j];
      dataCw.push(b);
    }
    const padBytes = [0xec, 0x11];
    let pIdx = 0;
    while (dataCw.length < dataCap) {
      dataCw.push(padBytes[pIdx]);
      pIdx ^= 1;
    }

    // 2. Blöcke aufteilen + Reed-Solomon EC berechnen + Interleaving
    const dataBlocks = [];
    const ecBlocks = [];
    let offset = 0;
    for (let b = 0; b < g1B; b++) {
      const blk = dataCw.slice(offset, offset + g1D);
      offset += g1D;
      dataBlocks.push(blk);
      ecBlocks.push(rsRemainder(blk, ecLen));
    }
    for (let b = 0; b < g2B; b++) {
      const blk = dataCw.slice(offset, offset + g2D);
      offset += g2D;
      dataBlocks.push(blk);
      ecBlocks.push(rsRemainder(blk, ecLen));
    }

    const codewords = [];
    const maxDataLen = Math.max(g1D, g2D);
    for (let i = 0; i < maxDataLen; i++) {
      for (let b = 0; b < dataBlocks.length; b++) {
        if (i < dataBlocks[b].length) codewords.push(dataBlocks[b][i]);
      }
    }
    for (let i = 0; i < ecLen; i++) {
      for (let b = 0; b < ecBlocks.length; b++) {
        codewords.push(ecBlocks[b][i]);
      }
    }

    // 3. Funktionsmuster auf N x N Matrix setzen
    const N = ver * 4 + 17;
    const base = Array.from({ length: N }, () => new Int8Array(N));     // 0=leer, 1=schwarz, -1=weiß
    const isFunc = Array.from({ length: N }, () => new Uint8Array(N));

    const setMod = (r, c, dark) => {
      if (r < 0 || c < 0 || r >= N || c >= N) return;
      base[r][c] = dark ? 1 : -1;
      isFunc[r][c] = 1;
    };

    // Finder-Muster (7x7 + 1 Modul weißer Rand)
    const drawFinder = (tr, tc) => {
      for (let dr = -1; dr <= 7; dr++) {
        for (let dc = -1; dc <= 7; dc++) {
          const r = tr + dr, c = tc + dc;
          if (r < 0 || c < 0 || r >= N || c >= N) continue;
          const inBox = dr >= 0 && dr <= 6 && dc >= 0 && dc <= 6;
          const dark = inBox && (
            dr === 0 || dr === 6 || dc === 0 || dc === 6 ||
            (dr >= 2 && dr <= 4 && dc >= 2 && dc <= 4)
          );
          setMod(r, c, dark);
        }
      }
    };
    drawFinder(0, 0);
    drawFinder(0, N - 7);
    drawFinder(N - 7, 0);

    // Alignment-Muster
    for (let i = 0; i < alignCoords.length; i++) {
      for (let j = 0; j < alignCoords.length; j++) {
        const ar = alignCoords[i], ac = alignCoords[j];
        if (isFunc[ar][ac]) continue; // Finder-Ecken überspringen
        for (let dr = -2; dr <= 2; dr++) {
          for (let dc = -2; dc <= 2; dc++) {
            const dark = Math.max(Math.abs(dr), Math.abs(dc)) !== 1;
            setMod(ar + dr, ac + dc, dark);
          }
        }
      }
    }

    // Timing-Muster (Zeile 6 & Spalte 6)
    for (let i = 8; i < N - 8; i++) {
      if (!isFunc[6][i]) setMod(6, i, i % 2 === 0);
      if (!isFunc[i][6]) setMod(i, 6, i % 2 === 0);
    }

    // Format-Bereiche reservieren + fixes dunkles Modul
    for (let i = 0; i <= 8; i++) {
      if (!isFunc[8][i]) setMod(8, i, false);
      if (!isFunc[i][8]) setMod(i, 8, false);
    }
    for (let i = 1; i <= 8; i++) {
      setMod(8, N - i, false);
      if (i <= 7) setMod(N - i, 8, false);
    }
    setMod(N - 8, 8, true);

    // Version-Info-Bits für V7..V9
    if (ver >= 7 && verBits) {
      for (let i = 0; i < 18; i++) {
        const dark = ((verBits >> i) & 1) === 1;
        const r = Math.floor(i / 3);
        const c = N - 11 + (i % 3);
        setMod(r, c, dark);
        setMod(c, r, dark);
      }
    }

    // 4. Daten-Codewörter im Zickzack einfüllen
    let bitIdx = 0;
    const totalBits = codewords.length * 8;
    let dir = -1;
    for (let col = N - 1; col > 0; col -= 2) {
      if (col === 6) col--;
      for (let step = 0; step < N; step++) {
        const r = dir === -1 ? (N - 1 - step) : step;
        for (let dx = 0; dx < 2; dx++) {
          const c = col - dx;
          if (isFunc[r][c]) continue;
          let dark = false;
          if (bitIdx < totalBits) {
            dark = ((codewords[bitIdx >> 3] >> (7 - (bitIdx & 7))) & 1) === 1;
            bitIdx++;
          }
          base[r][c] = dark ? 1 : -1;
        }
      }
      dir = -dir;
    }

    // 5. Alle 8 Masken testen & nach Penalty-Score beste auswählen
    function applyFormat(mat, maskIdx) {
      const f = FORMAT_M[maskIdx];
      const bit = (i) => ((f >> i) & 1) === 1 ? 1 : -1;
      // Kopie 1 (oben links): Bits 14..0
      const r8Cols = [0, 1, 2, 3, 4, 5, 7, 8];
      for (let i = 0; i < 8; i++) mat[8][r8Cols[i]] = bit(14 - i);
      const c8Rows = [7, 5, 4, 3, 2, 1, 0];
      for (let i = 0; i < 7; i++) mat[c8Rows[i]][8] = bit(6 - i);
      // Kopie 2 (unten links & oben rechts)
      for (let i = 0; i < 7; i++) mat[N - 1 - i][8] = bit(14 - i);
      for (let i = 0; i < 8; i++) mat[8][N - 8 + i] = bit(7 - i);
    }

    function scorePenalty(mat) {
      let pen = 0;
      // Regel 1: >= 5 gleiche Module in Folge
      for (let r = 0; r < N; r++) {
        let run = 1;
        for (let c = 1; c < N; c++) {
          if (mat[r][c] === mat[r][c - 1]) run++;
          else { if (run >= 5) pen += 3 + (run - 5); run = 1; }
        }
        if (run >= 5) pen += 3 + (run - 5);
      }
      for (let c = 0; c < N; c++) {
        let run = 1;
        for (let r = 1; r < N; r++) {
          if (mat[r][c] === mat[r - 1][c]) run++;
          else { if (run >= 5) pen += 3 + (run - 5); run = 1; }
        }
        if (run >= 5) pen += 3 + (run - 5);
      }
      // Regel 2: 2x2 Blöcke gleicher Farbe
      for (let r = 0; r < N - 1; r++) {
        for (let c = 0; c < N - 1; c++) {
          const v = mat[r][c];
          if (v === mat[r][c + 1] && v === mat[r + 1][c] && v === mat[r + 1][c + 1]) pen += 3;
        }
      }
      // Regel 4: Verhältnis schwarz/weiß
      let dark = 0;
      for (let r = 0; r < N; r++) for (let c = 0; c < N; c++) if (mat[r][c] === 1) dark++;
      const pct = (dark * 100) / (N * N);
      pen += Math.floor(Math.abs(pct - 50) / 5) * 10;
      return pen;
    }

    let bestMat = null, bestPen = Infinity;
    for (let m = 0; m < 8; m++) {
      const mat = base.map(row => new Int8Array(row));
      const fn = MASKS[m];
      for (let r = 0; r < N; r++) {
        for (let c = 0; c < N; c++) {
          if (!isFunc[r][c] && fn(r, c)) mat[r][c] = -mat[r][c];
        }
      }
      applyFormat(mat, m);
      const pen = scorePenalty(mat);
      if (pen < bestPen) { bestPen = pen; bestMat = mat; }
    }

    return { size: N, version: ver, modules: bestMat };
  }

  function renderToCanvas(canvas, text, opts) {
    const o = opts || {};
    const quiet = o.quiet !== undefined ? o.quiet : 4;
    const qr = encodeMatrix(text);
    const total = qr.size + quiet * 2;
    const pxSize = o.size || 220;
    const scale = Math.max(2, Math.floor(pxSize / total));
    const finalPx = total * scale;
    canvas.width = finalPx;
    canvas.height = finalPx;
    const ctx = canvas.getContext('2d');
    ctx.fillStyle = o.bg || '#ffffff';
    ctx.fillRect(0, 0, finalPx, finalPx);
    ctx.fillStyle = o.fg || '#111111';
    for (let r = 0; r < qr.size; r++) {
      for (let c = 0; c < qr.size; c++) {
        if (qr.modules[r][c] === 1) {
          ctx.fillRect((c + quiet) * scale, (r + quiet) * scale, scale, scale);
        }
      }
    }
    return qr;
  }

  const api = { encodeMatrix, renderToCanvas };
  if (typeof module !== 'undefined' && module.exports) module.exports = api;
  else root.SimpleQR = api;
})(typeof window !== 'undefined' ? window : globalThis);
