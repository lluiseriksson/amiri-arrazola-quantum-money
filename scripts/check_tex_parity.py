#!/usr/bin/env python3
r"""
Manuscript parity verifier for paper/main.tex.

Checks:
1. Parses EVERY data row and cell of Table 2 (tab:numerics) in paper/main.tex
   and checks exact rounded parity against 50-digit values in verify/hp_values.json.
2. Checks inline Pareto and protocol constants in paper/main.tex against hp_values.json.
3. Checks that all 21 Lean theorems listed in lean/AuditAxioms.lean are documented in
   Table 4 (tab:lean) of paper/main.tex.
4. Enforces branding & typography gates:
   - Author is strictly ASCII "Lluis Eriksson" (no tilde).
   - Zero em/en-dashes (--, ---, U+2013, U+2014) anywhere in paper/main.tex.
   - Zero internal infrastructure paths (/srv/, ovh-compute, lenovo-ym).
   - Zero speculative "remains open" phrases.
   - Exactly one \documentclass declaration.
"""
from __future__ import annotations

import json
import re
from decimal import Decimal, ROUND_HALF_UP
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TEX_PATH = ROOT / "paper" / "main.tex"
HP_PATH = ROOT / "verify" / "hp_values.json"
CERT_PATH = ROOT / "verify" / "certificates.json"
AUDIT_PATH = ROOT / "lean" / "AuditAxioms.lean"


def fmt_dec(val_str: str, places: int) -> str:
    q = Decimal("10") ** (-places)
    return str(Decimal(val_str).quantize(q, rounding=ROUND_HALF_UP))


def main() -> None:
    tex = TEX_PATH.read_text(encoding="utf-8")
    hp = json.loads(HP_PATH.read_text(encoding="utf-8"))
    certs = json.loads(CERT_PATH.read_text(encoding="utf-8"))

    # 1. Basic structural & branding gates
    assert tex.count(r"\documentclass") == 1, "Expected exactly 1 \\documentclass"
    assert r"\author{Lluis Eriksson}" in tex, "Missing canonical ASCII author"
    assert "Lluís" not in tex and r"Llu\'is" not in tex and r"Llu\'{\i}s" not in tex, "Prohibited accented author"
    for bad in ["--", "\u2013", "\u2014", "/srv/", "ovh-compute", "lenovo-ym", "remains open", "axiom-free", "no axioms"]:
        assert bad not in tex, f"Prohibited token found in paper/main.tex: {bad!r}"

    # 2. Parse Table 2 (tab:numerics) actual cells
    m_tab = re.search(r"\\label\{tab:numerics\}.*?\\begin\{tabular\}.*?\\midrule(.*?)\\bottomrule", tex, re.S)
    assert m_tab is not None, "Could not locate tab:numerics"
    body = m_tab.group(1)
    rows_checked = 0
    for raw_line in body.splitlines():
        line = raw_line.strip()
        if not line or line.startswith(r"\midrule"):
            continue
        assert line.endswith(r"\\"), f"Unexpected table row: {line}"
        cells = [c.strip() for c in line[:-2].split("&")]
        assert len(cells) == 8, f"Expected 8 columns, got {len(cells)} in {line}"
        n_key = cells[0]
        if n_key == r"$\infty$":
            expected = [
                "0.50000",
                "0.50000",
                "0.33333",
                "0.00000",
                fmt_dec(hp["protocol_limits"]["asymptotic_single_game_pct"], 3),
                fmt_dec(hp["protocol_limits"]["asymptotic_fixed_997_999_pct"], 3),
                fmt_dec(hp["protocol_limits"]["asymptotic_M3_single_game_pct"], 3),
            ]
        else:
            assert n_key in hp["table_even_n"], f"Dimension {n_key} missing from hp_values.json"
            rec = hp["table_even_n"][n_key]
            expected = [
                fmt_dec(rec["F12_q2"], 5),
                fmt_dec(rec["F12_q3"], 5),
                fmt_dec(rec["F13_q2"], 5),
                fmt_dec(rec["F_MP_q2"], 5),
                fmt_dec(rec["e_hm_exact_pct"], 3),
                fmt_dec(rec["e_hm_997_pct"], 3),
                fmt_dec(rec["e_m3_exact_pct"], 3),
            ]
        actual = cells[1:]
        assert actual == expected, f"Row n={n_key} mismatch: actual={actual} vs expected={expected}"
        rows_checked += 1
    assert rows_checked == 11, f"Expected 11 rows in tab:numerics (10 dims + inf), checked {rows_checked}"

    # 3. Check inline numeric constants cited in prose against hp_values.json
    p14 = hp["pareto_samples"]["14"]["0.6"]
    assert fmt_dec(p14["F"], 5) in tex, "Missing inline F(n=14, lam=0.6)"
    assert fmt_dec(p14["G"], 5) in tex, "Missing inline G(n=14, lam=0.6)"
    p1_pct = fmt_dec(str(Decimal(p14["p1"]) * 100), 3)
    p2_pct = fmt_dec(str(Decimal(p14["p2"]) * 100), 3)
    assert f"{p1_pct}\\%" in tex, f"Missing inline p1={p1_pct}%"
    assert f"{p2_pct}\\%" in tex, f"Missing inline p2={p2_pct}%"
    e14_997_4 = fmt_dec(hp["table_even_n"]["14"]["e_hm_997_pct"], 4)
    assert f"{e14_997_4}\\%" in tex, f"Missing inline n=14 997/999 threshold {e14_997_4}%"
    einf_997_5 = fmt_dec(hp["protocol_limits"]["asymptotic_fixed_997_999_pct"], 5)
    assert f"{einf_997_5}\\%" in tex, f"Missing inline inf 997/999 threshold {einf_997_5}%"

    # 4. Check Lean audit coverage matches Table 4
    audit_txt = AUDIT_PATH.read_text(encoding="utf-8")
    audited = re.findall(r"#print axioms AmiriArrazola\.([A-Za-z0-9_]+)", audit_txt)
    assert len(audited) == 21, f"Expected 21 audited Lean theorems, found {len(audited)}"
    for name in audited:
        if name.startswith("eigenvector_M4_top_row"):
            assert r"eigenvector\_M4\_top\_row1..4" in tex
        else:
            esc = name.replace("_", r"\_")
            assert esc in tex, f"Lean theorem {name} missing from paper/main.tex Table 4"

    # 5. Verify certificates manifest integrity
    assert len(certs) == 8, f"Expected 8 certificates, found {len(certs)}"
    expected_keys = [
        "C01_moment_operator",
        "C02_full_spectrum_q2",
        "C03_optimal_1to2_cloner",
        "C04_hidden_matching_thresholds",
        "C05_asymmetric_cubic",
        "C06_1to3_sylvester_and_mp",
        "C07_qary_dichotomy",
        "C08_gram_matrix_1toM",
    ]
    assert sorted(certs.keys()) == expected_keys

    # 6. Verify corrected Table 2 heading, Fig 3(b) spectral-gap shading formula, and hp_check n=2..14 range
    assert r"e_{\min}(n,\tfrac{2}{999})" in tex, "Missing corrected Table 2 heading e_min(n, 2/999)"
    assert r"e_{\min}(\frac{997}{999})" not in tex, "Old incorrect Table 2 heading still present"
    fig_src = (ROOT / "scripts" / "make_figures.py").read_text(encoding="utf-8")
    assert "top2 = [max(0.5, 2.0 / n) for n in ns_spec]" in fig_src, "Fig 3(b) top2 shading not fixed"
    for n_req in range(2, 15):
        assert str(n_req) in hp["table_all_n"], f"hp_values.json missing n={n_req} in table_all_n"

    print(
        f"TEX_PARITY_ALL_PASS rows_checked={rows_checked} "
        f"lean_theorems_checked={len(audited)} certs={len(certs)}/8"
    )


if __name__ == "__main__":
    main()
