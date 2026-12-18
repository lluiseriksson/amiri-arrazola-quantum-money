# Exact Hyperoctahedral Resolution of the Amiri-Arrazola Quantum Money Conjectures

Companion multi-layer verification repository for:

> **Lluis Eriksson**, *Exact Hyperoctahedral Resolution of the Amiri-Arrazola Quantum Money Conjectures, Asymmetric Cloning Frontier, Multi-Verifier Cloning, and Phase-Alphabet Dichotomy* (December 2026).

## Main Results Resolved

1. **Theorem 1 (Complete B_n Spectrum, Conjecture C1):** Exact closed-form 7-branch spectrum of `n Q(n)` for all `n >= 2`, proving `n ||Q(n)||_inf = 1/2 + 1/n` unconditionally with exact top spectral gap `1/n` for all `n >= 4` (`1/6` at `n = 3`, `1/2` at `n = 2`).
2. **Theorem 2 (Strong SDP Duality, Explicit Cloner, Conjecture C2):** Explicit `n`-Kraus `B_n`-covariant symmetric cloner attaining uniform per-state fidelity `1/2 + 1/n`, proving exact hidden-matching single-game threshold `1/4 - 1/(4(n-1))` for all even `n >= 4` (strictly below the Lemma 1 universal-cloning bound `1/4 - 1/(4(n+1))`) and `25%` asymptotic noise tolerance as `n -> inf, eps_r -> 0+` (`24.950%` under fixed `997/999`).
3. **Theorem 3 (Asymmetric Cloning Pareto Frontier):** Exact cubic support function `P_n(t, lam) = 0` and closed-form frontier `(F, G)` for all `n >= 2` and `lam in [0, 1]`.
4. **Theorem 4 (Isometric 1-to-3 Binary Cloning, Measure-and-Prepare, All-M Bounds):** Exact `1 -> 3` fidelity `(n + 6 + sqrt(n^2 + 12n - 12)) / (6n)` for all `n >= 2` via Perron-Frobenius orbit reduction and Sylvester's criterion, uniquely attained for `n >= 3` by a pure rank-1 Choi isometry `V_n^(1->3)`; exact MP limit `3/n - 2/n^2`; all-`M` sandwich bounds yielding asymptotic threshold `(M - 1) / (2M)`.
5. **Theorem 5 (q=2 vs. q>=3 Phase-Alphabet Dichotomy):** Exact collapse of every `q >= 3` ensemble to continuous `U(1)^n` cloning with fidelity `(n + 2 + sqrt(n^2 + 4n - 4)) / (4n)`, strict binary gap `2 / (n(n + 2 + sqrt(n^2 + 4n - 4))) > 0`, and MP limit `2/n - 1/n^2`.

## Verification Layers

| Layer | Script / Module | Scope |
|---|---|---|
| 1. Exact rational / symbolic | `verify/verify_zero_float.py` | AST `(0,0,0)` zero-float audit + 8 exact certificates |
| 2. 50-digit precision | `verify/hp_check.py` | `mpmath` 50-digit table, Pareto, and Sylvester checks |
| 3. Adversarial test suite | `tests/test_all.py` | `pytest -v -W error` (6 suites + 5 negative controls) |
| 4. Formal kernel proofs | `lean/AmiriArrazola.lean` | Lean 4.36.0 `Init`-only, 21 theorems, axioms subset of `{propext, Quot.sound}` |
| 5. Manuscript parity | `scripts/check_tex_parity.py` | Parses Table 2 cells, inline constants, and Lean ledger against artifacts |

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
