# Hyperoctahedral Cloning Theory for Discrete Phase States

Companion verification repository for:

> **Lluis Eriksson**, *Hyperoctahedral Cloning Theory for Discrete Phase States: Hidden-Matching Quantum Money Security, Asymmetric Pareto Frontier, Isometric 1-to-3 Cloning, and Phase-Alphabet Dichotomy* (December 2026).

## Main Results

1. **Theorem 3.1 (Full B_n Spectrum of n Q(n)):** Seven-branch rational spectrum, multiplicities, small-n degeneracies, and exact top spectral gap (`1/2` at `n=2`, `1/6` at `n=3`, `1/n` for `n >= 4`) for all `n >= 2`.
2. **Theorem 3.2 (Symmetric Duality and Coherent-Attack Security):** Explicit `n`-Kraus `B_n`-covariant symmetric cloner plus a self-contained coherent-attack security proof for hidden-matching quantum money (even `n >= 4`) via trace-nonincreasing conditional Choi maps, a paired white-register Azuma-Hoeffding martingale, and without-replacement sampling concentration below `e_min(n, eps_r) = (1 - eps_r)(1/4 - 1/(4(n-1))) -> 25%` (`24.950%` under fixed `eps_r = 2/999`).
3. **Theorem 4.1 (Asymmetric Cloning Pareto Frontier):** Exact cubic support function `P_n(t, lam) = 0`, second-order perturbation proof of `h_n''(lam) > 0`, and smooth strictly concave frontier `(F, G)` for all `n >= 3` (`(1, 1)` at `n = 2`).
4. **Theorem 5.1 (Isometric 1-to-3 Cloner, 1-to-inf Estimation Limit, All-M Bounds):** Exact `1 -> 3` fidelity `(n + 6 + sqrt(n^2 + 12n - 12)) / (6n)` uniquely attained for `n >= 3` by a pure rank-1 Choi isometry `V_n^(1->3)`; exact `1 -> inf` cloning-estimation limit `3/n - 2/n^2`; all-`M` sandwich bounds yielding asymptotic threshold `(M - 1)/(2M)`.
5. **Theorem 6.1 (q=2 vs. q>=3 Two-Copy Moment Dichotomy):** Exact collapse of two-copy Choi moments for all `q >= 3` to continuous `U(1)^n`, giving `1 -> 2` fidelity `(n + 2 + sqrt(n^2 + 4n - 4)) / (4n)`, strict binary gap `2 / (n(n + 2 + sqrt(n^2 + 4n - 4))) > 0`, and `1 -> inf` limit `2/n - 1/n^2`.

## Verification Components

| Component | Script / Module | Implemented Scope |
|---|---|---|
| 1. Exact rational checks | `verify/verify_zero_float.py` | Python `fractions` + stdlib (no SymPy); AST `(0,0,0)` check + 8 finite-dimensional/interpolation certificates |
| 2. High-precision arithmetic | `verify/hp_check.py` | `mpmath` 50-digit internal precision (`n=2..14` Sylvester checks, Table 2 values, Pareto samples) |
| 3. Matrix regression tests | `tests/test_all.py` | `pytest -v -W error` (6 test functions incl. `V_n^(1->3)` residual/fidelity, complex `q=3,4` MP trace, 5 boundary checks) |
| 4. Formal algebraic proofs | `lean/AmiriArrazola.lean` | Lean 4.36.0 `Init`-only (804 lines, 23 public theorems: 2 reflection lemmas + 21 audited mathematical identities in `AuditAxioms.lean`, axioms subset of `{propext, Quot.sound}`) |
| 5. Figures and table parity | `scripts/make_figures.py`, `scripts/check_tex_parity.py` | Vector PDFs + 300-DPI PNGs, Table 2 (77 cells) parity, editorial checks |

## Reproduction

```bash
python -W error verify/verify_zero_float.py
python -W error verify/hp_check.py
pytest -v -W error tests/test_all.py
(cd lean && lake build && lake env lean AuditAxioms.lean)
python -W error scripts/make_figures.py
python -W error scripts/check_tex_parity.py
```

## License

MIT License (c) 2026 Lluis Eriksson.
