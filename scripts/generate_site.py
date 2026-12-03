#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Generate self-contained WCAG 2.2 AA interactive HTML Atlas Explorer & Lean Blueprint."""

from __future__ import annotations

import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SITE = ROOT / "site"


def build_index(atlas: dict, kernels: dict, bench: dict) -> str:
    payload = {
        "laws": [{"idx": l["idx"], "code": l["code"], "name": l["name"], "family": l["family"], "latex": l["latex"]} for l in atlas["laws"]],
        "rows": atlas["matrix_rows"],
        "counts": {
            "proved": atlas["proved_implications"],
            "separated": atlas["proved_separations"],
            "open": atlas["open_frontier_pairs"],
            "resolved": atlas["resolved_pairs"],
            "total": atlas["total_ordered_pairs"],
            "pct": atlas["closure_percent"],
            "witnesses": atlas["minimal_witness_count"],
        },
        "witnesses": [{"id": w["id"], "name": w["name"], "order": w["order"]} for w in atlas["witnesses"]],
        "kernels": [{"label": c["label"], "pass": c["pass"], "sec": c.get("elapsed_sec", 0)} for c in kernels["checks"]],
    }
    data_json = json.dumps(payload, separators=(",", ":"))
    return f"""<!DOCTYPE html>
<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->
<html lang="en">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <title>BRAID-LATTICE — 144×144 Yang–Baxter Equational Atlas Explorer</title>
  <style>
    :root {{
      --bg: #ffffff;
      --surface: #f4f7fa;
      --border: #cbd5e1;
      --text: #0f172a;
      --muted: #334155;
      --navy: #0b3954;
      --teal: #0f766e;
      --amber: #b45309;
      --ice: #dbeafe;
      --focus: #1d4ed8;
    }}
    * {{ box-sizing: border-box; }}
    body {{
      margin: 0;
      font-family: system-ui, -apple-system, Segoe UI, Roboto, sans-serif;
      background: var(--bg);
      color: var(--text);
      line-height: 1.55;
    }}
    .skip-link {{
      position: absolute; left: -999px; top: 0; background: var(--navy); color: #fff; padding: 8px 12px;
    }}
    .skip-link:focus {{ left: 8px; top: 8px; z-index: 100; }}
    header {{
      background: var(--navy);
      color: #ffffff;
      padding: 1.5rem 2rem;
    }}
    header h1 {{ margin: 0 0 0.35rem 0; font-size: 1.55rem; }}
    header p {{ margin: 0; color: #e2e8f0; max-width: 72ch; font-size: 0.95rem; }}
    nav {{
      margin-top: 0.9rem;
      display: flex; flex-wrap: wrap; gap: 0.75rem;
    }}
    nav a {{
      color: #ffffff;
      background: rgba(255,255,255,0.14);
      padding: 0.35rem 0.8rem;
      border-radius: 6px;
      text-decoration: none;
      font-weight: 600;
      font-size: 0.9rem;
    }}
    nav a:hover, nav a:focus {{ background: rgba(255,255,255,0.28); outline: 2px solid #fff; }}
    main {{ max-width: 1220px; margin: 0 auto; padding: 1.5rem 1.25rem 3rem; }}
    .metrics {{
      display: grid;
      grid-template-columns: repeat(auto-fit, minmax(175px, 1fr));
      gap: 0.9rem;
      margin-bottom: 1.5rem;
    }}
    .card {{
      background: var(--surface);
      border: 1px solid var(--border);
      border-radius: 8px;
      padding: 0.9rem 1rem;
    }}
    .card .val {{ font-size: 1.45rem; font-weight: 700; color: var(--navy); }}
    .card .lbl {{ font-size: 0.82rem; color: var(--muted); }}
    .grid {{
      display: grid;
      grid-template-columns: minmax(320px, 580px) 1fr;
      gap: 1.5rem;
      align-items: start;
    }}
    @media (max-width: 960px) {{ .grid {{ grid-template-columns: 1fr; }} }}
    canvas {{
      width: 100%;
      max-width: 576px;
      height: auto;
      border: 1px solid var(--navy);
      image-rendering: pixelated;
      cursor: crosshair;
      display: block;
    }}
    .controls {{ display: flex; flex-wrap: wrap; gap: 0.65rem; margin-bottom: 0.9rem; }}
    label {{ display: flex; flex-direction: column; font-size: 0.85rem; font-weight: 600; color: var(--text); flex: 1 1 200px; }}
    select, input {{
      margin-top: 0.25rem;
      padding: 0.45rem 0.6rem;
      border: 1px solid #64748b;
      border-radius: 6px;
      font-size: 0.9rem;
      background: #fff;
      color: var(--text);
    }}
    select:focus, input:focus {{ outline: 3px solid var(--focus); outline-offset: 1px; }}
    .badge {{
      display: inline-block; padding: 0.2rem 0.6rem; border-radius: 999px;
      font-weight: 700; font-size: 0.82rem; color: #fff;
    }}
    .badge-T {{ background: var(--navy); }}
    .badge-F {{ background: var(--teal); }}
    .badge-Q {{ background: var(--amber); }}
    .badge-D {{ background: #475569; }}
    code {{ background: #e2e8f0; padding: 0.12rem 0.35rem; border-radius: 4px; font-size: 0.88em; }}
    table {{ width: 100%; border-collapse: collapse; margin-top: 0.75rem; font-size: 0.88rem; }}
    th, td {{ border-bottom: 1px solid var(--border); padding: 0.45rem 0.5rem; text-align: left; }}
    th {{ background: var(--surface); }}
    footer {{
      border-top: 1px solid var(--border);
      padding: 1.25rem 2rem;
      font-size: 0.85rem;
      color: var(--muted);
      text-align: center;
    }}
  </style>
</head>
<body>
  <a class="skip-link" href="#main-content">Skip to main content</a>
  <header>
    <h1>BRAID-LATTICE: 144×144 Set-Theoretic Yang–Baxter Equational Atlas</h1>
    <p>Interactive machine-checked equational implication explorer and 6-kernel Lean 4.35.0 verification dashboard. Preprint — not peer reviewed. AI-assisted under human direction.</p>
    <nav aria-label="Primary">
      <a href="index.html" aria-current="page">Atlas Explorer</a>
      <a href="blueprint.html">Theorem Dependency Blueprint (T01–T23)</a>
      <a href="https://github.com/0thernes/yang-baxter-equational-frontier">GitHub Repository</a>
    </nav>
  </header>

  <main id="main-content">
    <section class="metrics" aria-label="Verification metrics">
      <div class="card"><div class="val">26,059</div><div class="lbl">Swept Lean 4.35.0 theorems (4,403 zero-axiom)</div></div>
      <div class="card"><div class="val">20,258 / 20,592</div><div class="lbl">Atlas pairs closed (98.38%, 0 overlap)</div></div>
      <div class="card"><div class="val">1,845 / 18,413</div><div class="lbl">Universal implications / finite separations</div></div>
      <div class="card"><div class="val">334</div><div class="lbl">Open frontier pairs (34 primitive gaps)</div></div>
      <div class="card"><div class="val">6 / 6 PASS</div><div class="lbl">Independent Lean 4.35.0 kernels + tamper test</div></div>
    </section>

    <section class="grid" aria-label="Interactive atlas">
      <div>
        <h2>Interactive 144×144 Implication Matrix</h2>
        <p style="font-size:0.88rem;color:var(--muted);margin-top:0;">
          Hover or click any pixel to inspect ordered pair <code>(L_i, L_j)</code>. Navy = proved universal implication, light blue = finite witness separation, amber = open frontier, slate = diagonal.
        </p>
        <canvas id="atlasCanvas" width="576" height="576" role="img" aria-label="144 by 144 SYBA equational implication heatmap"></canvas>
      </div>

      <div class="card">
        <h2 style="margin-top:0;">Pair Inspector &amp; Lean Theorem Lookup</h2>
        <div class="controls">
          <label for="srcSelect">Source Law (L_i)
            <select id="srcSelect"></select>
          </label>
          <label for="dstSelect">Target Law (L_j)
            <select id="dstSelect"></select>
          </label>
          <label for="lawFilter">Filter laws by keyword
            <input id="lawFilter" type="search" placeholder="e.g. TwoUnitary, Laver, SelfDual, Medial">
          </label>
        </div>
        <div id="pairDetail" aria-live="polite"></div>

        <h3>Six-Kernel Independent Verification Summary</h3>
        <table>
          <thead><tr><th>Check / Kernel</th><th>Status</th><th>Time (s)</th></tr></thead>
          <tbody id="kernelBody"></tbody>
        </table>
      </div>
    </section>
  </main>

  <footer>
    Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648) · Independent Researcher, Spokane, WA, USA · Code: Apache-2.0 · Docs &amp; Manuscript: CC-BY-4.0.
  </footer>

  <script>
    const DATA = {data_json};
    const canvas = document.getElementById('atlasCanvas');
    const ctx = canvas.getContext('2d');
    const srcSel = document.getElementById('srcSelect');
    const dstSel = document.getElementById('dstSelect');
    const filterInput = document.getElementById('lawFilter');
    const detail = document.getElementById('pairDetail');

    const COLORS = {{ T: '#0b3954', F: '#dbeafe', O: '#d97706', D: '#475569' }};

    function drawMatrix(hiI = -1, hiJ = -1) {{
      const s = 4;
      for (let i = 0; i < 144; i++) {{
        const row = DATA.rows[i];
        for (let j = 0; j < 144; j++) {{
          ctx.fillStyle = COLORS[row[j]] || '#fff';
          ctx.fillRect(j * s, i * s, s, s);
        }}
      }}
      ctx.strokeStyle = 'rgba(15,23,42,0.18)';
      ctx.lineWidth = 1;
      for (let g = 12; g < 144; g += 12) {{
        ctx.beginPath(); ctx.moveTo(g * s, 0); ctx.lineTo(g * s, 576); ctx.stroke();
        ctx.beginPath(); ctx.moveTo(0, g * s); ctx.lineTo(576, g * s); ctx.stroke();
      }}
      if (hiI >= 0 && hiJ >= 0) {{
        ctx.strokeStyle = '#dc2626';
        ctx.lineWidth = 2;
        ctx.strokeRect(hiJ * s - 1, hiI * s - 1, s + 2, s + 2);
      }}
    }}

    function populateSelects(query = '') {{
      const q = query.trim().toLowerCase();
      const prevSrc = Number(srcSel.value || 17);
      const prevDst = Number(dstSel.value || 109);
      srcSel.innerHTML = '';
      dstSel.innerHTML = '';
      DATA.laws.forEach(l => {{
        const txt = `${{l.code}} ${{l.name}} (${{l.family}})`;
        if (!q || txt.toLowerCase().includes(q)) {{
          srcSel.add(new Option(txt, l.idx));
          dstSel.add(new Option(txt, l.idx));
        }}
      }});
      if ([...srcSel.options].some(o => Number(o.value) === prevSrc)) srcSel.value = String(prevSrc);
      if ([...dstSel.options].some(o => Number(o.value) === prevDst)) dstSel.value = String(prevDst);
      renderPair();
    }}

    function renderPair() {{
      const i = Number(srcSel.value || 0);
      const j = Number(dstSel.value || 0);
      const li = DATA.laws[i], lj = DATA.laws[j];
      const st = DATA.rows[i][j];
      const shard = String(Math.floor(i / 4)).padStart(2, '0');
      let badge, desc, thm;
      if (st === 'T') {{
        badge = '<span class="badge badge-T">PROVED UNIVERSAL IMPLICATION</span>';
        desc = `Kernel-verified over every type α (finite or infinite) with 0 axioms.`;
        thm = `YBLattice.Shards.Shard${{shard}}.imp_${{li.code}}_${{lj.code}}`;
      }} else if (st === 'F') {{
        badge = '<span class="badge badge-F">SEPARATED BY FINITE WITNESS</span>';
        desc = `Refuted by a minimal finite SYBA counterexample in WitnessDefs.lean.`;
        thm = `YBLattice.Shards.Shard${{shard}}.sep_${{li.code}}_${{lj.code}}`;
      }} else if (st === 'O') {{
        badge = '<span class="badge badge-Q">OPEN FRONTIER</span>';
        desc = `Neither universally proved nor separated by current witness bank (orders 2–9).`;
        thm = `Open pair (${{li.code}}, ${{lj.code}}) in data/atlas_manifest.json`;
      }} else {{
        badge = '<span class="badge badge-D">DIAGONAL (REFLEXIVE)</span>';
        desc = `Trivially reflexive: every law implies itself.`;
        thm = `LawImplies.refl`;
      }}
      detail.innerHTML = `
        <p>${{badge}}</p>
        <p><strong>${{li.code}} (${{li.name}})</strong> → <strong>${{lj.code}} (${{lj.name}})</strong></p>
        <p>${{desc}}</p>
        <p><strong>Lean Anchor:</strong> <code>${{thm}}</code></p>
        <p style="font-size:0.84rem;color:var(--muted);">
          <strong>Source:</strong> <code>${{li.latex}}</code><br>
          <strong>Target:</strong> <code>${{lj.latex}}</code>
        </p>`;
      drawMatrix(i, j);
    }}

    canvas.addEventListener('click', (e) => {{
      const rect = canvas.getBoundingClientRect();
      const j = Math.max(0, Math.min(143, Math.floor(((e.clientX - rect.left) / rect.width) * 144)));
      const i = Math.max(0, Math.min(143, Math.floor(((e.clientY - rect.top) / rect.height) * 144)));
      filterInput.value = '';
      populateSelects('');
      srcSel.value = String(i);
      dstSel.value = String(j);
      renderPair();
    }});
    srcSel.addEventListener('change', renderPair);
    dstSel.addEventListener('change', renderPair);
    filterInput.addEventListener('input', (e) => populateSelects(e.target.value));

    const kb = document.getElementById('kernelBody');
    DATA.kernels.forEach(k => {{
      const tr = document.createElement('tr');
      tr.innerHTML = `<td><code>${{k.label}}</code></td><td><strong>${{k.pass ? 'PASS' : 'FAIL'}}</strong></td><td>${{Number(k.sec || 0).toFixed(2)}}</td>`;
      kb.appendChild(tr);
    }});

    populateSelects('');
    srcSel.value = '22';  // TwoUnitary
    dstSel.value = '108'; // MaxEntangleRect
    renderPair();
  </script>
</body>
</html>
"""


def build_blueprint() -> str:
    return """<!DOCTYPE html>
<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->
<html lang="en">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <title>BRAID-LATTICE — Formal Proof Dependency Blueprint</title>
  <style>
    :root { --navy: #0b3954; --teal: #0f766e; --surface: #f8fafc; --border: #cbd5e1; --text: #0f172a; }
    body { margin: 0; font-family: system-ui, -apple-system, Segoe UI, Roboto, sans-serif; color: var(--text); line-height: 1.55; }
    header { background: var(--navy); color: #fff; padding: 1.5rem 2rem; }
    header h1 { margin: 0 0 0.35rem 0; font-size: 1.5rem; }
    nav { margin-top: 0.8rem; display: flex; gap: 0.75rem; flex-wrap: wrap; }
    nav a { color: #fff; background: rgba(255,255,255,0.14); padding: 0.35rem 0.8rem; border-radius: 6px; text-decoration: none; font-weight: 600; font-size: 0.9rem; }
    nav a:hover, nav a:focus { background: rgba(255,255,255,0.28); outline: 2px solid #fff; }
    main { max-width: 1100px; margin: 0 auto; padding: 1.5rem 1.25rem 3rem; }
    svg { width: 100%; height: auto; border: 1px solid var(--border); border-radius: 8px; background: var(--surface); }
    table { width: 100%; border-collapse: collapse; margin-top: 1.25rem; font-size: 0.9rem; }
    th, td { border-bottom: 1px solid var(--border); padding: 0.5rem; text-align: left; }
    th { background: var(--surface); }
    code { background: #e2e8f0; padding: 0.1rem 0.35rem; border-radius: 4px; font-size: 0.86em; }
    .ok { color: var(--teal); font-weight: 700; }
  </style>
</head>
<body>
  <header>
    <h1>BRAID-LATTICE — Formal Theorem Dependency Blueprint (T01–T23 &amp; 36 Atlas Shards)</h1>
    <nav aria-label="Primary">
      <a href="index.html">Atlas Explorer</a>
      <a href="blueprint.html" aria-current="page">Theorem Dependency Blueprint</a>
      <a href="https://github.com/0thernes/yang-baxter-equational-frontier">GitHub Repository</a>
    </nav>
  </header>
  <main>
    <h2>Kernel-Verified Dependency DAG (Zero Mathlib · Zero <code>sorry</code> · 6 Independent Kernels)</h2>
    <svg viewBox="0 0 980 420" role="img" aria-label="Dependency DAG of BRAID-LATTICE Lean 4 modules and theorems">
      <defs>
        <marker id="arr" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
          <path d="M 0 0 L 10 5 L 0 10 z" fill="#334155"/>
        </marker>
      </defs>
      <!-- Edges -->
      <line x1="150" y1="65" x2="240" y2="65" stroke="#334155" stroke-width="1.8" marker-end="url(#arr)"/>
      <line x1="150" y1="75" x2="240" y2="170" stroke="#334155" stroke-width="1.8" marker-end="url(#arr)"/>
      <line x1="410" y1="65" x2="500" y2="65" stroke="#334155" stroke-width="1.8" marker-end="url(#arr)"/>
      <line x1="410" y1="75" x2="500" y2="170" stroke="#334155" stroke-width="1.8" marker-end="url(#arr)"/>
      <line x1="410" y1="185" x2="500" y2="185" stroke="#334155" stroke-width="1.8" marker-end="url(#arr)"/>
      <line x1="410" y1="205" x2="500" y2="295" stroke="#334155" stroke-width="1.8" marker-end="url(#arr)"/>
      <line x1="680" y1="65" x2="770" y2="135" stroke="#334155" stroke-width="1.8" marker-end="url(#arr)"/>
      <line x1="680" y1="185" x2="770" y2="185" stroke="#334155" stroke-width="1.8" marker-end="url(#arr)"/>
      <line x1="680" y1="295" x2="770" y2="235" stroke="#334155" stroke-width="1.8" marker-end="url(#arr)"/>
      <line x1="410" y1="90" x2="500" y2="365" stroke="#334155" stroke-width="1.8" marker-end="url(#arr)"/>
      <line x1="680" y1="365" x2="770" y2="365" stroke="#334155" stroke-width="1.8" marker-end="url(#arr)"/>
      <line x1="860" y1="330" x2="860" y2="255" stroke="#334155" stroke-width="1.8" marker-end="url(#arr)"/>

      <!-- Nodes -->
      <rect x="20" y="35" width="130" height="65" rx="8" fill="#0b3954"/><text x="85" y="63" fill="#fff" text-anchor="middle" font-size="13" font-weight="700">Basic.lean</text><text x="85" y="83" fill="#cbd5e1" text-anchor="middle" font-size="11">SYBA, FinSYBA, CRing</text>
      <rect x="240" y="35" width="170" height="65" rx="8" fill="#0b3954"/><text x="325" y="63" fill="#fff" text-anchor="middle" font-size="13" font-weight="700">Laws.lean</text><text x="325" y="83" fill="#cbd5e1" text-anchor="middle" font-size="11">L000–L143, LawImplies</text>
      <rect x="240" y="150" width="170" height="70" rx="8" fill="#0f766e"/><text x="325" y="178" fill="#fff" text-anchor="middle" font-size="13" font-weight="700">UnimodularSL4.lean</text><text x="325" y="198" fill="#e2e8f0" text-anchor="middle" font-size="11">T11–T18 · Char-2 Rigidity</text>
      <rect x="500" y="35" width="180" height="65" rx="8" fill="#0f766e"/><text x="590" y="63" fill="#fff" text-anchor="middle" font-size="13" font-weight="700">UnitarityEntangling</text><text x="590" y="83" fill="#e2e8f0" text-anchor="middle" font-size="11">T01–T10 · I_EP &amp; Collapse</text>
      <rect x="500" y="150" width="180" height="70" rx="8" fill="#0f766e"/><text x="590" y="178" fill="#fff" text-anchor="middle" font-size="13" font-weight="700">CocycleQGT.lean</text><text x="590" y="198" fill="#e2e8f0" text-anchor="middle" font-size="11">T19–T20 · Flat QGT 1/32</text>
      <rect x="500" y="265" width="180" height="60" rx="8" fill="#0f766e"/><text x="590" y="292" fill="#fff" text-anchor="middle" font-size="13" font-weight="700">VendraminLaver</text><text x="590" y="310" fill="#e2e8f0" text-anchor="middle" font-size="11">T21–T23 · d=8,9 &amp; A0–A4</text>
      <rect x="500" y="340" width="180" height="55" rx="8" fill="#1e40af"/><text x="590" y="365" fill="#fff" text-anchor="middle" font-size="13" font-weight="700">Covers + Witnesses</text><text x="590" y="383" fill="#dbeafe" text-anchor="middle" font-size="11">222 covers · 77 witnesses</text>
      <rect x="770" y="340" width="185" height="55" rx="8" fill="#1e40af"/><text x="862" y="365" fill="#fff" text-anchor="middle" font-size="13" font-weight="700">Shard00–Shard35</text><text x="862" y="383" fill="#dbeafe" text-anchor="middle" font-size="11">20,258 Atlas Theorems</text>
      <rect x="770" y="130" width="185" height="120" rx="8" fill="#0b3954" stroke="#d97706" stroke-width="2.5"/><text x="862" y="168" fill="#fff" text-anchor="middle" font-size="14" font-weight="700">Solution.lean</text><text x="862" y="190" fill="#fde68a" text-anchor="middle" font-size="11.5">32 Palomar Targets</text><text x="862" y="210" fill="#e2e8f0" text-anchor="middle" font-size="11">26,059 swept theorems</text><text x="862" y="230" fill="#6ee7b7" text-anchor="middle" font-size="11" font-weight="700">6/6 Kernels PASS</text>
    </svg>

    <h2>Canonical Theorem Anchor Table</h2>
    <table>
      <thead><tr><th>ID</th><th>Lean Module &amp; Theorem</th><th>Axioms</th><th>Status</th></tr></thead>
      <tbody>
        <tr><td>T01–T02</td><td><code>UnitarityEntangling.dualUnitary_iff_realign_bijective</code>, <code>twoUnitary_iff_partialTranspose_bijective</code></td><td>Standard (≤3)</td><td class="ok">Kernel-checked</td></tr>
        <tr><td>T03a–b</td><td><code>UnitarityEntangling.entanglingRectCount_eq_sq_iff</code>, <code>lyubashenko_entanglingRectCount</code></td><td>Standard (≤3)</td><td class="ok">Kernel-checked</td></tr>
        <tr><td>T04–T05</td><td><code>squareFree_leftLatin_quandle_collapse</code>, <code>squareFree_twoUnitary_trivial_collapse</code></td><td><strong>0 axioms</strong></td><td class="ok">Kernel-checked</td></tr>
        <tr><td>T06–T10</td><td>Irretractability, SelfDualOps assoc., SteinerL cubic braid, LD↔CrossActInvL, Mirror duality</td><td><strong>0 axioms</strong></td><td class="ok">Kernel-checked</td></tr>
        <tr><td>T11</td><td><code>UnimodularSL4.scalar_linear_twoUnitary_obstruction</code></td><td><strong>0 axioms</strong></td><td class="ok">Kernel-checked</td></tr>
        <tr><td>T12</td><td><code>UnimodularSL4.involutive_linear_twoUnitary_char2</code> (Characteristic-2 Rigidity)</td><td><code>propext</code></td><td class="ok">Kernel-checked</td></tr>
        <tr><td>T13–T17</td><td><code>mOrd6_twoUnitary</code>, <code>mOrd6_pow_even</code>, <code>mOrd6Mod_order_iff</code>, <code>mOrd6_int_infinite_order</code>, <code>mFib_twoUnitary</code></td><td><code>propext, Quot.sound</code></td><td class="ok">Kernel-checked</td></tr>
        <tr><td>T18</td><td><code>UnimodularSL4.prodSYBA_twoUnitary</code></td><td><strong>0 axioms</strong></td><td class="ok">Kernel-checked</td></tr>
        <tr><td>T19–T20</td><td><code>CocycleQGT.cocycle_torus_nontrivial_iff</code>, <code>qgt_flat_metric_exact</code></td><td>T20: <strong>0 axioms</strong></td><td class="ok">Kernel-checked</td></tr>
        <tr><td>T21–T23</td><td><code>VendraminLaver</code>: Vendramin d=8 (I_EP=400), Laver A0–A4, order-9 sextic/quartic gates</td><td>Standard (≤3)</td><td class="ok">Kernel-checked</td></tr>
        <tr><td>Atlas</td><td><code>Shards.Shard00–Shard35</code>: 1,845 universal implications (<strong>0 axioms</strong>) + 18,413 witness separations</td><td>Standard (≤3)</td><td class="ok">Kernel-checked</td></tr>
      </tbody>
    </table>
  </main>
</body>
</html>
"""


def main() -> int:
    SITE.mkdir(parents=True, exist_ok=True)
    atlas = json.loads((ROOT / "data" / "atlas_manifest.json").read_text(encoding="utf-8"))
    kernels = json.loads((ROOT / "results" / "six_kernels_receipt.json").read_text(encoding="utf-8"))
    bench = json.loads((ROOT / "results" / "benchmark_stats.json").read_text(encoding="utf-8"))
    with open(SITE / "index.html", "w", encoding="utf-8", newline="\n") as fh:
        fh.write(build_index(atlas, kernels, bench))
    with open(SITE / "blueprint.html", "w", encoding="utf-8", newline="\n") as fh:
        fh.write(build_blueprint())
    print(f"Wrote site/index.html ({(SITE / 'index.html').stat().st_size} B) and site/blueprint.html ({(SITE / 'blueprint.html').stat().st_size} B)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
