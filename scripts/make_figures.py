#!/usr/bin/env python3
"""
Generate 3 publication-grade 300-DPI figures (PDF + PNG) for:
  "Exact B_n-Spectral Resolution of the Amiri-Arrazola Quantum Money Conjectures,
   Asymmetric Pareto Frontier, Isometric 1->3 Cloning, and Phase-Alphabet Dichotomy"

All mathematical quantities are computed at 50 decimal digits via mpmath and converted
to float only at the final matplotlib plotting layer.
"""
from __future__ import annotations

import json
from pathlib import Path
import mpmath as mp
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

mp.mp.dps = 50

ROOT = Path(__file__).resolve().parent.parent
PAPER_DIR = ROOT / "paper"
PAPER_DIR.mkdir(parents=True, exist_ok=True)
HP_JSON = ROOT / "verify" / "hp_values.json"

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.labelsize": 10.5,
    "axes.titlesize": 10.5,
    "legend.fontsize": 8.4,
    "xtick.labelsize": 9.0,
    "ytick.labelsize": 9.0,
    "axes.linewidth": 0.9,
    "lines.linewidth": 1.8,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})


def solve_pareto_cubic(n: int, lam: mp.mpf) -> tuple[mp.mpf, mp.mpf, mp.mpf, mp.mpf, mp.mpf]:
    """Return (t, F, G, p1, p2) for asymmetric objective lam*F + (1-lam)*G."""
    nf = mp.mpf(n)
    if lam == 0:
        return nf, mp.mpf(1) / nf, mp.mpf(1), mp.mpf("0.5"), mp.mpf(0)
    if lam == 1:
        return nf, mp.mpf(1), mp.mpf(1) / nf, mp.mpf(0), mp.mpf("0.5")
    if lam == mp.mpf("0.5"):
        t = (nf + 2) / 2
        F = t / nf
        p = nf / (2 * (nf - 1)) * (1 - F)
        return t, F, F, p, p
    u = lam * (1 - lam)
    # P_n(t, lam) = t^3 - (n+2)t^2 + (2n + u*(n^2 - 2n + 4))t - u*n*(n+2) = 0
    c3 = mp.mpf(1)
    c2 = -(nf + 2)
    c1 = 2 * nf + u * (nf * nf - 2 * nf + 4)
    c0 = -u * nf * (nf + 2)
    roots = mp.polyroots([c3, c2, c1, c0], maxsteps=200, extraprec=30)
    real_roots = [r.real for r in roots if abs(r.imag) < mp.mpf("1e-35")]
    t = max(real_roots)
    # Implicit derivative dt/dlam via P_n(t, lam) = 0:
    # dP/dt = 3t^2 - 2(n+2)t + 2n + u*(n^2 - 2n + 4)
    # dP/dlam = (1 - 2*lam) * ((n^2 - 2n + 4)*t - n*(n+2))
    dP_dt = 3 * t * t - 2 * (nf + 2) * t + 2 * nf + u * (nf * nf - 2 * nf + 4)
    dP_dlam = (1 - 2 * lam) * ((nf * nf - 2 * nf + 4) * t - nf * (nf + 2))
    dt_dlam = -dP_dlam / dP_dt
    # By envelope theorem: d(t/n)/dlam = F - G, and lam*F + (1-lam)*G = t/n
    val = t / nf
    diff = dt_dlam / nf
    F = val + (1 - lam) * diff
    G = val - lam * diff
    p1 = nf / (2 * (nf - 1)) * (1 - F)
    p2 = nf / (2 * (nf - 1)) * (1 - G)
    return t, F, G, p1, p2


def make_fig1(hp_data: dict) -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.0), dpi=300)

    ns_even = list(range(4, 102, 2))
    e_exact = [float(100 * (mp.mpf(1) / 4 - mp.mpf(1) / (4 * (n - 1)))) for n in ns_even]
    e_997 = [float(100 * mp.mpf(997) / mp.mpf(999) * (mp.mpf(1) / 4 - mp.mpf(1) / (4 * (n - 1)))) for n in ns_even]
    e_univ = [float(100 * (mp.mpf(1) / 4 - mp.mpf(1) / (4 * (n + 1)))) for n in ns_even]
    e_m3 = [
        float(100 * (mp.mpf(n) / (2 * (n - 1))) * (1 - (n + 6 + mp.sqrt(n * n + 12 * n - 12)) / (6 * n)))
        for n in ns_even
    ]

    # Verify against hp_values.json at n=14
    hp14 = hp_data["table_even_n"]["14"]
    idx14 = ns_even.index(14)
    assert abs(e_exact[idx14] - float(hp14["e_hm_exact_pct"])) < 1e-9
    assert abs(e_997[idx14] - float(hp14["e_hm_997_pct"])) < 1e-9
    assert abs(e_univ[idx14] - float(hp14["e_hm_univ_pct"])) < 1e-9
    assert abs(e_m3[idx14] - float(hp14["e_m3_exact_pct"])) < 1e-9

    # Panel (a): M=2 hidden-matching thresholds vs universal bound
    ax1.axhline(25.0, color="#333333", linestyle=":", linewidth=1.2, label=r"Asymptotic limit $25\%$ ($\epsilon_r\to 0$)")
    ax1.plot(ns_even, e_univ, color="#7f7f7f", linestyle="--", label=r"Universal-cloning bound $\frac{1}{4}-\frac{1}{4(n+1)}$")
    ax1.plot(ns_even, e_exact, color="#1b5e91", linestyle="-", label=r"Exact single-game $\frac{1}{4}-\frac{1}{4(n-1)}$ (Thm. 3.2)")
    ax1.plot(ns_even, e_997, color="#c94a38", linestyle="-.", linewidth=1.5, label=r"Fixed $\frac{997}{999}$ protocol ($\to 24.950\%$)")

    ax1.scatter([14], [e_exact[idx14]], color="#1b5e91", s=34, zorder=5)
    ax1.scatter([14], [e_univ[idx14]], color="#7f7f7f", s=28, zorder=5)
    ax1.axvline(14, color="#1b5e91", linestyle=":", linewidth=0.9, alpha=0.55)
    ax1.annotate(
        r"$n=14$: exact $23.08\%$" + "\n" + r"(fixed $\frac{997}{999}$: $23.03\%$; Lemma 1: $23.33\%$)",
        xy=(14, e_exact[idx14]),
        xytext=(24, 20.7),
        fontsize=8.2,
        arrowprops=dict(arrowstyle="->", color="#1b5e91", lw=0.9),
        bbox=dict(boxstyle="round,pad=0.3", fc="white", ec="#cccccc", alpha=0.95),
    )

    ax1.set_title(r"(a) Two-verifier ($M=2$) error-tolerance thresholds")
    ax1.set_xlabel(r"Even state dimension $n$")
    ax1.set_ylabel(r"Error-tolerance threshold (%)")
    ax1.set_xlim(2, 102)
    ax1.set_ylim(15.5, 26.2)
    ax1.grid(True, linestyle=":", alpha=0.45)
    ax1.legend(loc="lower right", frameon=True, framealpha=0.95)

    # Panel (b): M=2 vs M=3 exact single-game thresholds + asymptotic scaling
    ax2.axhline(100.0 / 3.0, color="#2a7f62", linestyle=":", linewidth=1.2, label=r"$M=3$ asymptote $33.\overline{3}\%$")
    ax2.plot(ns_even, e_m3, color="#2a7f62", linestyle="-", label=r"Exact $M=3$ threshold (Thm. 5.1)")
    ax2.axhline(25.0, color="#1b5e91", linestyle=":", linewidth=1.2, label=r"$M=2$ asymptote $25\%$")
    ax2.plot(ns_even, e_exact, color="#1b5e91", linestyle="-", label=r"Exact $M=2$ threshold (Thm. 3.2)")
    ax2.fill_between(ns_even, e_exact, e_m3, color="#2a7f62", alpha=0.09)

    ax2.scatter([14], [e_m3[idx14]], color="#2a7f62", s=34, zorder=5)
    ax2.annotate(
        r"$n=14$: $29.00\%$",
        xy=(14, e_m3[idx14]),
        xytext=(24, 29.8),
        fontsize=8.3,
        arrowprops=dict(arrowstyle="->", color="#2a7f62", lw=0.9),
        bbox=dict(boxstyle="round,pad=0.25", fc="white", ec="#cccccc", alpha=0.95),
    )

    ax2.set_title(r"(b) Multi-verifier gain: $M=2$ vs. isometric $M=3$")
    ax2.set_xlabel(r"Even state dimension $n$")
    ax2.set_ylabel(r"Single-game threshold $e_{\mathrm{opt}}^{\mathrm{HM},(M)}(n)$ (%)")
    ax2.set_xlim(2, 102)
    ax2.set_ylim(15.5, 35.0)
    ax2.grid(True, linestyle=":", alpha=0.45)
    ax2.legend(loc="lower right", frameon=True, framealpha=0.95)

    fig.tight_layout(w_pad=2.0)
    fig.savefig(PAPER_DIR / "fig1_error_thresholds.pdf")
    fig.savefig(PAPER_DIR / "fig1_error_thresholds.png", dpi=300)
    plt.close(fig)


def make_fig2(hp_data: dict) -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.1), dpi=300)

    # Dense lambda grid concentrated near 0.5 for smooth high-curvature turns
    u_grid = np.linspace(-1.0, 1.0, 241)
    lams = [mp.mpf("0.5") + mp.mpf("0.5") * mp.mpf(str(u)) ** 3 for u in u_grid]
    # Add exact endpoints & 0.5
    lams[0] = mp.mpf(0)
    lams[len(lams) // 2] = mp.mpf("0.5")
    lams[-1] = mp.mpf(1)

    dims = [
        (3, "#8c564b", "-.", r"$n=3$"),
        (4, "#c94a38", "--", r"$n=4$"),
        (6, "#d9822b", "-", r"$n=6$"),
        (14, "#1b5e91", "-", r"$n=14$"),
    ]

    for n, col, ls, lbl in dims:
        Fs, Gs, p1s, p2s = [], [], [], []
        for lam in lams:
            _, F, G, p1, p2 = solve_pareto_cubic(n, lam)
            Fs.append(float(F))
            Gs.append(float(G))
            p1s.append(float(100 * p1))
            p2s.append(float(100 * p2))
        ax1.plot(Fs, Gs, color=col, linestyle=ls, label=lbl)
        f_sym = 0.5 + 1.0 / n
        ax1.scatter([f_sym], [f_sym], color=col, s=26, zorder=5)
        if n % 2 == 0:
            ax2.plot(p1s, p2s, color=col, linestyle=ls, label=lbl)
            p_sym = 100.0 * (0.25 - 1.0 / (4.0 * (n - 1)))
            ax2.scatter([p_sym], [p_sym], color=col, s=26, zorder=5)

    # n -> infinity asymptotic fidelity frontier: piecewise boundary F=1 or G=1?
    # Wait: check exact n->inf limit of P_n(t, lam) = 0!
    # Divide by n^2: (t/n)^3 - (t/n)^2 + u*(t/n) - u = 0 => (t/n - 1)((t/n)^2 + u) = 0? No:
    # P_n(t, lam) / n^3 = (t/n)^3 - (t/n)^2 + u*(t/n) - u*(1/n) -> (t/n)^2*(t/n - 1) + u*(t/n)
    # Actually at lam > 1/2, t/n -> lam! Let's plot n=200 dashed as large-n reference.
    Fs_big, Gs_big, p1s_big, p2s_big = [], [], [], []
    for lam in lams:
        _, F, G, p1, p2 = solve_pareto_cubic(200, lam)
        Fs_big.append(float(F))
        Gs_big.append(float(G))
        p1s_big.append(float(100 * p1))
        p2s_big.append(float(100 * p2))
    ax1.plot(Fs_big, Gs_big, color="#333333", linestyle=":", linewidth=1.4, label=r"$n=200$ (near $n\to\infty$)")
    ax2.plot(p1s_big, p2s_big, color="#333333", linestyle=":", linewidth=1.4, label=r"$n=200$ (near $n\to\infty$)")

    # Diagonal F=G and p1=p2
    ax1.plot([0, 1], [0, 1], color="#bbbbbb", linestyle=":", linewidth=0.9)
    ax1.annotate(
        r"Symmetric optima" + "\n" + r"$(\frac{1}{2}+\frac{1}{n}, \frac{1}{2}+\frac{1}{n})$",
        xy=(0.5 + 1.0 / 14.0, 0.5 + 1.0 / 14.0),
        xytext=(0.04, 0.49),
        fontsize=8.3,
        arrowprops=dict(arrowstyle="->", color="#444444", lw=0.85),
        bbox=dict(boxstyle="round,pad=0.25", fc="white", ec="#cccccc", alpha=0.95),
    )

    ax2.plot([0, 50], [0, 50], color="#bbbbbb", linestyle=":", linewidth=0.9)
    # Add linear lower bound p1 + p2 = 2*(1/4 - 1/52) for n=14
    x_line = np.linspace(0, 46.1538, 100)
    ax2.plot(x_line, 46.153846 - x_line, color="#1b5e91", linestyle=":", linewidth=1.0, alpha=0.65)
    ax2.annotate(
        r"Tangent ($n=14$):" + "\n" + r"$p_{\mathrm{Ver}_1}+p_{\mathrm{Ver}_2}=\frac{6}{13}$",
        xy=(28.0, 18.15),
        xytext=(24.5, 25.5),
        fontsize=8.0,
        color="#1b5e91",
        arrowprops=dict(arrowstyle="->", color="#1b5e91", lw=0.8),
        bbox=dict(boxstyle="round,pad=0.25", fc="white", ec="#cccccc", alpha=0.95),
    )

    # Cross-check against hp_values.json at n=14, lam=0.6
    _, F14, G14, p1_14, p2_14 = solve_pareto_cubic(14, mp.mpf("0.6"))
    ref14 = hp_data["pareto_samples"]["14"]["0.6"]
    assert abs(float(F14) - float(ref14["F"])) < 1e-12
    assert abs(float(G14) - float(ref14["G"])) < 1e-12

    ax1.set_title(r"(a) Exact asymmetric fidelity frontier $(F, G)$ (Thm. 4.1)")
    ax1.set_xlabel(r"Verifier 1 average fidelity $F$")
    ax1.set_ylabel(r"Verifier 2 average fidelity $G$")
    ax1.set_xlim(0.0, 1.03)
    ax1.set_ylim(0.0, 1.03)
    ax1.set_aspect("equal", adjustable="box")
    ax1.grid(True, linestyle=":", alpha=0.45)
    ax1.legend(loc="lower left", frameon=True, framealpha=0.95)

    ax2.set_title(r"(b) Hidden-matching error frontier $(p_{\mathrm{Ver}_1}, p_{\mathrm{Ver}_2})$")
    ax2.set_xlabel(r"Verifier 1 error probability $p_{\mathrm{Ver}_1}$ (%)")
    ax2.set_ylabel(r"Verifier 2 error probability $p_{\mathrm{Ver}_2}$ (%)")
    ax2.set_xlim(-1.0, 52.0)
    ax2.set_ylim(-1.0, 52.0)
    ax2.set_aspect("equal", adjustable="box")
    ax2.grid(True, linestyle=":", alpha=0.45)
    ax2.legend(loc="upper right", frameon=True, framealpha=0.95)

    fig.tight_layout(w_pad=2.0)
    fig.savefig(PAPER_DIR / "fig2_pareto_frontier.pdf")
    fig.savefig(PAPER_DIR / "fig2_pareto_frontier.png", dpi=300)
    plt.close(fig)


def make_fig3(hp_data: dict) -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.0), dpi=300)

    ns = list(range(2, 25))
    F12_q2 = [float(mp.mpf(1) / 2 + mp.mpf(1) / n) for n in ns]
    F12_q3 = [float(mp.mpf(1) / n + (n - 2 + mp.sqrt(n * n + 4 * n - 4)) / (4 * n)) for n in ns]
    F13_q2 = [float((n + 6 + mp.sqrt(n * n + 12 * n - 12)) / (6 * n)) for n in ns]
    Fmp_q2 = [float(mp.mpf(3) / n - mp.mpf(2) / (n * n)) for n in ns]
    Fmp_q3 = [float(mp.mpf(2) / n - mp.mpf(1) / (n * n)) for n in ns]

    # Cross-check against hp_values.json at n=4 and n=14
    for n_chk in (4, 14):
        idx = ns.index(n_chk)
        ref = hp_data["table_all_n"][str(n_chk)]
        assert abs(F12_q2[idx] - float(ref["F12_q2"])) < 1e-12
        assert abs(F12_q3[idx] - float(ref["F12_q3"])) < 1e-12
        assert abs(F13_q2[idx] - float(ref["F13_q2"])) < 1e-12
        assert abs(Fmp_q2[idx] - float(ref["F_MP_q2"])) < 1e-12
        assert abs(Fmp_q3[idx] - float(ref["F_MP_q3"])) < 1e-12

    # Panel (a): Cloning & MP hierarchy
    ax1.plot(ns, F12_q2, color="#1b5e91", marker="o", markersize=3.2, label=r"$1\to 2$, $q=2$: $\frac{1}{2}+\frac{1}{n}$ (Thms. 3.1, 3.2)")
    ax1.plot(ns, F12_q3, color="#c94a38", linestyle="--", marker="s", markersize=2.8, label=r"$1\to 2$, $q\geq 3$: exact $U(1)^n$ (Thm. 6.1)")
    ax1.plot(ns, F13_q2, color="#2a7f62", linestyle="-", marker="^", markersize=3.2, label=r"$1\to 3$, $q=2$: isometric (Thm. 5.1)")
    ax1.plot(ns, Fmp_q2, color="#7b52ab", linestyle="-.", label=r"$1\to\infty$ MP, $q=2$: $\frac{3}{n}-\frac{2}{n^2}$")
    ax1.plot(ns, Fmp_q3, color="#d9822b", linestyle=":", linewidth=1.9, label=r"$1\to\infty$ MP, $q\geq 3$: $\frac{2}{n}-\frac{1}{n^2}$")

    ax1.axhline(0.5, color="#1b5e91", linestyle=":", linewidth=0.8, alpha=0.45)
    ax1.axhline(1.0 / 3.0, color="#2a7f62", linestyle=":", linewidth=0.8, alpha=0.45)

    ax1.set_title(r"(a) Analyzed cloning and estimation fidelities")
    ax1.set_xlabel(r"State dimension $n$")
    ax1.set_ylabel(r"Optimal average fidelity $\overline{F}$")
    ax1.set_xlim(1.5, 24.5)
    ax1.set_ylim(0.0, 1.05)
    ax1.grid(True, linestyle=":", alpha=0.45)
    ax1.legend(loc="upper right", frameon=True, framealpha=0.95, fontsize=7.9)

    # Panel (b): Complete 7-level B_n spectrum of n*Q(n) + q=2 vs q>=3 gap inset
    ns_spec = list(range(3, 25))
    eig_curves = [
        (r"$\frac{1}{2}+\frac{1}{n}$ (mult. $n$)", [0.5 + 1.0 / n for n in ns_spec], "#1b5e91", "-"),
        (r"$\frac{1}{2}$ (mult. $n$)", [0.5 for _ in ns_spec], "#2a7f62", "--"),
        (r"$\frac{2}{n}$ (mult. $\frac{n(n-1)(n-2)}{6}$)", [2.0 / n for n in ns_spec], "#d9822b", "-."),
        (r"$\frac{3}{2n}$ (mult. $\frac{n(n^2-4)}{3}$)", [1.5 / n for n in ns_spec], "#7b52ab", "-"),
        (r"$\frac{1}{n}$ (mult. $n$)", [1.0 / n for n in ns_spec], "#c94a38", ":"),
        (r"$\frac{1}{2n}$ (mult. $\frac{n(n^2-4)}{3}$)", [0.5 / n for n in ns_spec], "#8c564b", "--"),
    ]
    for lbl, vals, col, ls in eig_curves:
        ax2.plot(ns_spec, vals, color=col, linestyle=ls, label=lbl)

    # Shade spectral gap between top two eigenvalues (1/n)
    top1 = [0.5 + 1.0 / n for n in ns_spec]
    top2 = [max(0.5, 2.0 / n) for n in ns_spec]
    ax2.fill_between(ns_spec, top2, top1, color="#1b5e91", alpha=0.12)
    ax2.annotate(
        r"Exact top gap $\frac{1}{n}$" + "\n" + r"(all $n\geq 4$; $\frac{1}{6}$ at $n=3$)",
        xy=(11, 0.545),
        xytext=(11.5, 0.72),
        fontsize=8.0,
        arrowprops=dict(arrowstyle="->", color="#1b5e91", lw=0.85),
        bbox=dict(boxstyle="round,pad=0.25", fc="white", ec="#cccccc", alpha=0.95),
    )

    ax2.set_title(r"(b) Nonzero spectrum of $nQ(n)$ ($B_n$ blocks, Thm. 3.1)")
    ax2.set_xlabel(r"State dimension $n$")
    ax2.set_ylabel(r"Eigenvalue of $nQ(n)$")
    ax2.set_xlim(2.5, 24.5)
    ax2.set_ylim(0.0, 0.90)
    ax2.grid(True, linestyle=":", alpha=0.45)
    ax2.legend(loc="center right", bbox_to_anchor=(0.99, 0.31), frameon=True, framealpha=0.95, fontsize=7.4, ncol=2)

    fig.tight_layout(w_pad=2.0)
    fig.savefig(PAPER_DIR / "fig3_multicopy_qary.pdf")
    fig.savefig(PAPER_DIR / "fig3_multicopy_qary.png", dpi=300)
    plt.close(fig)


def main() -> None:
    hp_data = json.loads(HP_JSON.read_text(encoding="utf-8"))
    make_fig1(hp_data)
    make_fig2(hp_data)
    make_fig3(hp_data)
    print("FIGURES_ALL_GENERATED_OK")


if __name__ == "__main__":
    main()
