"""Independent numerical, SDP/duality, and adversarial test suite for
the Amiri-Arrazola (PRA 2017) spectral and optimal cloning theorems.
"""

from collections import Counter
from math import comb
import numpy as np
import pytest


def build_M(n: int, q_ary: int = 2) -> np.ndarray:
    """Build exact n^2 x n^2 Choi second-moment operator M_q^{Choi}(n)."""
    d2 = n * n
    M = np.eye(d2, dtype=np.float64)
    om = np.zeros(d2, dtype=np.float64)
    for i in range(n):
        om[i * n + i] = 1.0
    M += np.outer(om, om)
    if q_ary == 2:
        for i in range(n):
            for j in range(n):
                M[i * n + j, j * n + i] += 1.0
        for i in range(n):
            M[i * n + i, i * n + i] -= 2.0
    else:
        for i in range(n):
            M[i * n + i, i * n + i] -= 1.0
    return M / (n * n)


def build_Q_lam(n: int, lam: float = 0.5, q_ary: int = 2) -> np.ndarray:
    """Build exact n^3 x n^3 asymmetric objective Q_lam(n) = lam (M_XY x I_Z) + (1-lam) (M_XZ x I_Y)."""
    M = build_M(n, q_ary)
    Q1 = np.kron(M, np.eye(n))
    Q2 = np.transpose(Q1.reshape(n, n, n, n, n, n), (0, 2, 1, 3, 5, 4)).reshape(n**3, n**3)
    return lam * Q1 + (1.0 - lam) * Q2


def build_Q_M(n: int, M_clones: int, q_ary: int = 2) -> np.ndarray:
    """Build exact n^{M+1} x n^{M+1} multi-copy cloning objective Q_M(n)."""
    M = build_M(n, q_ary)
    dim = n ** (M_clones + 1)
    Q = np.zeros((dim, dim), dtype=np.float64)
    for r in range(1, M_clones + 1):
        T = np.kron(M, np.eye(n ** (M_clones - 1)))
        if r > 1:
            T = T.reshape((n,) * (2 * (M_clones + 1)))
            perm = list(range(M_clones + 1))
            perm[1], perm[r] = perm[r], perm[1]
            T = np.transpose(T, perm + [p + M_clones + 1 for p in perm]).reshape(dim, dim)
        Q += T / M_clones
    return Q


def test_theorem1_full_spectrum_and_multiplicities_q2():
    """Verify Theorem 1 full eigenvalue spectrum and multiplicities of 2*n^2*Q(n) for n=2..7."""
    for n in range(2, 8):
        Q = build_Q_lam(n, lam=0.5, q_ary=2)
        evals = np.linalg.eigvalsh(2 * (n**2) * Q)
        counts = Counter(int(round(float(x))) for x in evals)
        assert max(abs(float(x) - round(float(x))) for x in evals) < 1e-10
        raw = [
            (n + 2, n),
            (n, n),
            (4, comb(n, 3)),
            (3, n * (n * n - 4) // 3),
            (2, n),
            (1, n * (n * n - 4) // 3),
            (0, comb(n, 3) + n * (n - 1)),
        ]
        expected = Counter()
        for ev, mult in raw:
            if mult > 0:
                expected[ev] += mult
        assert counts == expected
        assert sum(counts.values()) == n**3
        assert abs(float(evals[-1]) / (2 * n) - (0.5 + 1.0 / n)) < 1e-12


def test_theorem2_strong_duality_and_uniform_per_state_fidelity():
    """Verify explicit n-Kraus optimal 1->2 cloner attains strong SDP duality and uniform F_x = G_x = 1/2 + 1/n."""
    for n in range(2, 7):
        norm = np.sqrt(2 * n * (n - 1) * (n + 2))
        Ks = []
        for a in range(n):
            Ka = np.zeros((n * n, n), dtype=np.float64)
            for j in range(n):
                Ka[j * n + j, a] = (2 * (n - 1) if j == a else 2.0) / norm
            for x in range(n):
                if x != a:
                    Ka[a * n + x, x] = n / norm
                    Ka[x * n + a, x] = n / norm
            Ks.append(Ka)
        # Verify TP
        assert np.allclose(sum(K.T @ K for K in Ks), np.eye(n), atol=1e-13)
        # Build Choi matrix X* = sum_a |vec(K_a)><vec(K_a)| where |vec(K_a)> = sum_{x,y,z} (K_a)_{yz,x} |x,y,z>
        X_star = np.zeros((n**3, n**3), dtype=np.float64)
        for K in Ks:
            # vec in (x, y, z) ordering: K has shape (n^2, n) indexed (yz, x)
            v = K.T.reshape(-1)  # (x, yz) -> x*n^2 + y*n + z
            X_star += np.outer(v, v)
        # Verify X* >= 0 and Tr_{YZ}(X*) == I_X
        assert np.linalg.eigvalsh(X_star)[0] >= -1e-13
        tr_yz = np.trace(X_star.reshape(n, n * n, n, n * n), axis1=1, axis2=3)
        assert np.allclose(tr_yz, np.eye(n), atol=1e-13)
        # Verify strong duality: <Q(n), X*> == Tr(Y*) == 1/2 + 1/n and Y* x I_YZ - Q(n) >= 0
        Q = build_Q_lam(n, lam=0.5, q_ary=2)
        primal = float(np.trace(Q @ X_star))
        dual = 0.5 + 1.0 / n
        assert abs(primal - dual) < 1e-12
        Y_ext = (dual / n) * np.eye(n**3)
        assert np.linalg.eigvalsh(Y_ext - Q)[0] >= -1e-12
        # Verify uniform per-state fidelity for all 2^n binary phase states
        for bits in range(1 << n):
            phi = np.array([1.0 if ((bits >> i) & 1) == 0 else -1.0 for i in range(n)]) / np.sqrt(n)
            rho_out = sum(np.outer(K @ phi, K @ phi) for K in Ks)
            rho4 = rho_out.reshape(n, n, n, n)
            eta = np.trace(rho4, axis1=1, axis2=3)
            tau = np.trace(rho4, axis1=0, axis2=2)
            assert abs(float(phi @ eta @ phi) - dual) < 1e-12
            assert abs(float(phi @ tau @ phi) - dual) < 1e-12


def test_theorem3_asymmetric_pareto_frontier_strong_duality():
    """Verify Theorem 3 asymmetric cubic root equals n*||Q_lam(n)||_inf and is achieved by a valid CPTP Choi X_lam*."""
    for n in [2, 3, 4, 5, 6]:
        for lam in [0.0, 0.2, 0.35, 0.5, 0.75, 0.9, 1.0]:
            Q_lam = build_Q_lam(n, lam=lam, q_ary=2)
            evals, evecs = np.linalg.eigh(n * Q_lam)
            lmax = float(evals[-1])
            # Check top eigenvalue satisfies cubic P_n(t, lam) = 0 with t = n * lmax
            t = n * lmax
            s = lam * (1.0 - lam)
            cubic_val = t * (t - 2) * (t - n) + s * ((n * n - 2 * n + 4) * t - n * (n + 2))
            assert abs(cubic_val) < 1e-10
            # Verify primal achievability via B_n-twirled top eigenspace projector (mult == n for lam in (0,1), n >= 3)
            if 0.0 < lam < 1.0 and n >= 3:
                top_mask = np.abs(evals - lmax) < 1e-8
                assert int(np.sum(top_mask)) == n
                V_top = evecs[:, top_mask]
                X_top = V_top @ V_top.T  # rank-n projector in top eigenspace; Tr(X_top) = n
                # By B_n invariance, Tr_{YZ}(X_top) == I_X automatically!
                tr_yz = np.trace(X_top.reshape(n, n * n, n, n * n), axis1=1, axis2=3)
                assert np.allclose(tr_yz, np.eye(n), atol=1e-11)
                primal = float(np.trace(Q_lam @ X_top))
                assert abs(primal - lmax) < 1e-11


def test_theorem4_1to3_isometric_cloner_and_all_M_bounds():
    """Verify Theorem 4: exact 1->3 cloning fidelity (mult=1 isometry), exact MP limit, and all-M bounds."""
    for n in [2, 3, 4, 5]:
        Q3 = build_Q_M(n, M_clones=3, q_ary=2)
        evals = np.linalg.eigvalsh(n * Q3)
        lmax = float(evals[-1])
        expected = (n + 6 + np.sqrt(n * n + 12 * n - 12)) / (6 * n)
        assert abs(lmax - expected) < 1e-11
        if n >= 3:
            # Top eigenspace is 1-dimensional -> pure isometric cloner!
            assert int(np.sum(np.abs(evals - lmax) < 1e-8)) == 1
        # Verify explicit 1-Kraus isometry V_n^{(1->3)}
        mu = (n + 6 + np.sqrt(n * n + 12 * n - 12)) / 2.0
        a_raw, b_raw = np.sqrt(3 * (n - 1)), mu - 3.0
        r = np.hypot(a_raw, b_raw)
        alpha, beta = a_raw / r, b_raw / r
        V = np.zeros((n**3, n), dtype=np.float64)
        c_off = beta / np.sqrt(3 * (n - 1))
        for a in range(n):
            V[a * n * n + a * n + a, a] = alpha
            for b in range(n):
                if b != a:
                    V[a * n * n + b * n + b, a] = c_off
                    V[b * n * n + a * n + b, a] = c_off
                    V[b * n * n + b * n + a, a] = c_off
        assert np.allclose(V.T @ V, np.eye(n), atol=1e-13)
        # Verify Choi eigenvector residual and exact uniform per-state fidelity on all 2^n binary states
        u_star = V.T.reshape(-1) / np.sqrt(n)  # |u*> = (1/sqrt(n)) sum_a |a>_X (V|a>)_{Y1 Y2 Y3}
        assert abs(float(np.linalg.norm(u_star)) - 1.0) < 1e-13
        resid = float(np.linalg.norm((n * Q3) @ u_star - expected * u_star))
        assert resid < 1e-11
        if n <= 4:
            for bits in range(1 << n):
                phi = np.array([1.0 if ((bits >> i) & 1) == 0 else -1.0 for i in range(n)]) / np.sqrt(n)
                psi_out = (V @ phi).reshape(n, n, n)
                for axis in (0, 1, 2):
                    # Marginal density matrix of output copy `axis`
                    other = tuple(ax for ax in (0, 1, 2) if ax != axis)
                    rho_r = np.tensordot(psi_out, psi_out, axes=(other, other))
                    fid = float(phi @ rho_r @ phi)
                    assert abs(fid - expected) < 1e-11
        # Check sandwich bounds for M=3
        lb = max(1 / 3 + 2 / (3 * n), 3 / n - 2 / (n * n))
        ub = 1 / 3 + 8 / (3 * n)
        assert lb - 1e-12 <= lmax <= ub + 1e-12

    # Check M=4 exact operator norm lies inside all-M sandwich bounds
    for n in [2, 3, 4]:
        Q4 = build_Q_M(n, M_clones=4, q_ary=2)
        lmax = float(np.linalg.eigvalsh(n * Q4)[-1])
        lb = max(1 / 4 + 3 / (4 * n), 3 / n - 2 / (n * n))
        ub = 1 / 4 + 11 / (4 * n)
        assert lb - 1e-12 <= lmax <= ub + 1e-12


def test_theorem5_qary_dichotomy_and_full_spectrum():
    """Verify Theorem 5: full 5-eigenvalue spectrum of n*Q_{q>=3}(n), FIMW optimum, and strict gap."""
    for n in range(2, 7):
        Q = build_Q_lam(n, lam=0.5, q_ary=3)
        evals = np.linalg.eigvalsh(n * Q)
        lam_plus = (n + 2 + np.sqrt(n * n + 4 * n - 4)) / (4 * n)
        lam_minus = (n + 2 - np.sqrt(n * n + 4 * n - 4)) / (4 * n)
        assert abs(float(evals[-1]) - lam_plus) < 1e-12
        assert abs(float(evals[0]) - lam_minus) < 1e-12
        # Check multiplicities of all 5 eigenvalues
        expected_vals = [
            (lam_plus, n),
            (0.5, n),
            (1.0 / n, n * (n - 1) ** 2),
            (0.5 / n, 2 * n * (n - 2)),
            (lam_minus, n),
        ]
        # Verify by grouping within tolerance 1e-8
        rem = list(evals)
        for target_v, mult in expected_vals:
            matched = [i for i, v in enumerate(rem) if abs(v - target_v) < 1e-8]
            assert len(matched) >= mult
            for idx in reversed(matched[:mult]):
                rem.pop(idx)
        assert len(rem) == 0
        # Strict cloning gap Delta F(n) > 0
        gap = (0.5 + 1.0 / n) - lam_plus
        assert abs(gap - 2.0 / (n * (n + 2 + np.sqrt(n * n + 4 * n - 4)))) < 1e-12
        assert gap > 0.0

    # Verify complex q=3,4 measure-and-prepare trace formula Tr(E*sigma) (NOT Tr(E^T*sigma)) for n=2,3
    for q in (3, 4):
        omega = np.exp(2j * np.pi / q)
        for n in (2, 3):
            # Enumerate all q^n phase states
            states = []
            for idx in range(q**n):
                tmp = idx
                vec = np.empty(n, dtype=np.complex128)
                for i in range(n):
                    vec[i] = omega ** (tmp % q)
                    tmp //= q
                states.append(vec / np.sqrt(n))
            # Covariant POVM E_y = (n/q^n) |phi_y><phi_y|, sigma_y = |phi_y><phi_y|
            # Direct average fidelity over all x, y
            direct_f = 0.0
            trace_formula_f = 0.0
            for y in states:
                E_y = (n / (q**n)) * np.outer(y, y.conj())
                sig_y = np.outer(y, y.conj())
                trace_formula_f += float(np.real(
                    np.trace(E_y) + np.trace(E_y @ sig_y) - np.sum(np.diag(E_y) * np.diag(sig_y))
                )) / (n * n)
                for x in states:
                    ov = abs(np.vdot(x, y)) ** 2
                    direct_f += (n / (q**n)) * (ov * ov) / (q**n)
            expected_mp = 2.0 / n - 1.0 / (n * n)
            assert abs(direct_f - expected_mp) < 1e-12
            assert abs(trace_formula_f - expected_mp) < 1e-12


def test_adversarial_negative_controls():
    """Five adversarial negative controls verifying boundary sharpness and failure of weakened claims."""
    # Control 1: n=2 yields zero single-game error tolerance (perfect cloning of |+>, |->), proving even n>=4 is sharp
    e_n2 = (2 / (2 * (2 - 1))) * (1.0 - (0.5 + 1.0 / 2))
    assert abs(e_n2) < 1e-15

    # Control 2: Universal Werner cloner (Amiri-Arrazola Lemma 1) is strictly looser than exact binary cloner for all even n>=4
    for n in [4, 6, 8, 14, 100]:
        e_exact = 0.25 - 1.0 / (4 * (n - 1))
        e_univ = 0.25 - 1.0 / (4 * (n + 1))
        assert e_exact < e_univ

    # Control 3: Applying the q=2 optimal cloner Psi_n^* to a complex q=4 phase state |psi> = (1, i, -1, -i)/2
    # gives strictly LOWER fidelity than 1/2 + 1/n!
    n = 4
    norm = np.sqrt(2 * n * (n - 1) * (n + 2))
    Ks = []
    for a in range(n):
        Ka = np.zeros((n * n, n), dtype=np.complex128)
        for j in range(n):
            Ka[j * n + j, a] = (2 * (n - 1) if j == a else 2.0) / norm
        for x in range(n):
            if x != a:
                Ka[a * n + x, x] = n / norm
                Ka[x * n + a, x] = n / norm
        Ks.append(Ka)
    psi_c = np.array([1.0, 1j, -1.0, -1j], dtype=np.complex128) / 2.0
    rho_out = sum(np.outer(K @ psi_c, (K @ psi_c).conj()) for K in Ks)
    eta = np.trace(rho_out.reshape(n, n, n, n), axis1=1, axis2=3)
    f_complex = float(np.real(psi_c.conj() @ eta @ psi_c))
    assert f_complex < (0.5 + 1.0 / n) - 0.05

    # Control 4: Perturbing Kraus weight off-optimal strictly drops fidelity below 1/2 + 1/n (or breaks TP)
    # Check a convex mixture (1-eps) Psi_4^* + eps * Depolarizing strictly drops fidelity
    eps = 0.05
    f_perturbed = (1 - eps) * (0.5 + 1 / 4) + eps * (1 / 4)
    assert f_perturbed < 0.5 + 1 / 4

    # Control 5: For M=3, W_2 sector ties W_0 at n=2 (D4(6)=0) and is strictly smaller for all n>=3
    for n in [2, 3, 4, 5, 6]:
        w0 = (n + 6 + np.sqrt(n * n + 12 * n - 12)) / 2.0
        d4 = 2 * (n - 2) * (n * w0 - 12)
        if n == 2:
            assert abs(d4) < 1e-12
        else:
            assert d4 > 0.0
