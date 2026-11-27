"""Exact zero-float verifier for Paper 124:
Orthogonal Minimax Coherence, Conference-Matrix Rigidity, and Cyclotomic MUB-6 Obstructions.

Strict zero-float stdlib policy:
- Uses ONLY `int` and `fractions.Fraction` (no `float`, no `/` operator, no `**`, no `limit_denominator`).
- Emits 16 SHA-256 certificates under `certificates/` plus `MANIFEST.json`.
"""

from __future__ import annotations

import hashlib
import json
import os
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CERT_DIR = ROOT / "certificates"


def frac_str(x: Fraction) -> str:
    return f"{x.numerator}" if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


def mat_mul_int(A: list[list[int]], B: list[list[int]]) -> list[list[int]]:
    n = len(A)
    m = len(B[0])
    k = len(B)
    out: list[list[int]] = []
    for i in range(n):
        row: list[int] = []
        for j in range(m):
            s = 0
            for t in range(k):
                s += A[i][t] * B[t][j]
            row.append(s)
        out.append(row)
    return out


def mat_transpose_int(A: list[list[int]]) -> list[list[int]]:
    n = len(A)
    m = len(A[0])
    return [[A[i][j] for i in range(n)] for j in range(m)]


def is_scalar_eye_int(M: list[list[int]], scale: int) -> bool:
    n = len(M)
    for i in range(n):
        for j in range(n):
            target = scale if i == j else 0
            if M[i][j] != target:
                return False
    return True


def legendre_symbol(a: int, p: int) -> int:
    a_mod = a % p
    if a_mod == 0:
        return 0
    val = pow(a_mod, (p - 1) // 2, p)
    return 1 if val == 1 else -1


def paley_conference_prime(p: int) -> list[list[int]]:
    """Construct symmetric Paley conference matrix of order d = p + 1 for prime p ≡ 1 (mod 4)."""
    assert p % 4 == 1
    d = p + 1
    C = [[0 for _ in range(d)] for _ in range(d)]
    for j in range(1, d):
        C[0][j] = 1
        C[j][0] = 1
    for i in range(p):
        for j in range(p):
            C[i + 1][j + 1] = legendre_symbol(i - j, p)
    return C


def paley_conference_gf9() -> list[list[int]]:
    """Construct symmetric Paley conference matrix of order d = 10 from GF(9) = F_3[x]/(x^2 + 1)."""
    elems = [(a, b) for a in range(3) for b in range(3)]
    # Squares in GF(9)*: (a + b*i)^2 = (a^2 - b^2) + (2ab)*i mod 3
    squares = set()
    for a, b in elems:
        if a == 0 and b == 0:
            continue
        re = (a * a - b * b) % 3
        im = (2 * a * b) % 3
        squares.add((re, im))
    assert len(squares) == 4
    d = 10
    C = [[0 for _ in range(d)] for _ in range(d)]
    for j in range(1, d):
        C[0][j] = 1
        C[j][0] = 1
    for idx_i, (a1, b1) in enumerate(elems):
        for idx_j, (a2, b2) in enumerate(elems):
            diff = ((a1 - a2) % 3, (b1 - b2) % 3)
            if diff == (0, 0):
                val = 0
            elif diff in squares:
                val = 1
            else:
                val = -1
            C[idx_i + 1][idx_j + 1] = val
    return C


def paley_conference_gf25() -> list[list[int]]:
    """Construct symmetric Paley conference matrix of order d = 26 from GF(25) = F_5[x]/(x^2 - 2)."""
    elems = [(a, b) for a in range(5) for b in range(5)]
    # (a + b*sqrt(2))^2 = (a^2 + 2*b^2) + (2ab)*sqrt(2) mod 5
    squares = set()
    for a, b in elems:
        if a == 0 and b == 0:
            continue
        re = (a * a + 2 * b * b) % 5
        im = (2 * a * b) % 5
        squares.add((re, im))
    assert len(squares) == 12
    d = 26
    C = [[0 for _ in range(d)] for _ in range(d)]
    for j in range(1, d):
        C[0][j] = 1
        C[j][0] = 1
    for idx_i, (a1, b1) in enumerate(elems):
        for idx_j, (a2, b2) in enumerate(elems):
            diff = ((a1 - a2) % 5, (b1 - b2) % 5)
            if diff == (0, 0):
                val = 0
            elif diff in squares:
                val = 1
            else:
                val = -1
            C[idx_i + 1][idx_j + 1] = val
    return C


def verify_conference_matrix(C: list[list[int]]) -> dict:
    d = len(C)
    zero_diag = all(C[i][i] == 0 for i in range(d))
    off_pm1 = all(
        C[i][j] in (-1, 1) for i in range(d) for j in range(d) if i != j
    )
    symmetric = all(C[i][j] == C[j][i] for i in range(d) for j in range(d))
    prod = mat_mul_int(mat_transpose_int(C), C)
    orth_ok = is_scalar_eye_int(prod, d - 1)
    assert zero_diag and off_pm1 and symmetric and orth_ok
    return {
        "order_d": d,
        "zero_diagonal": zero_diag,
        "off_diagonal_pm1": off_pm1,
        "symmetric": symmetric,
        "ct_c_equals_d_minus_1_I": orth_ok,
        "coherence_squared_exact": frac_str(Fraction(1, d - 1)),
        "row_0": C[0],
        "row_1": C[1],
    }


def circulant_int(first_row: list[int]) -> list[list[int]]:
    n = len(first_row)
    return [[first_row[(j - i) % n] for j in range(n)] for i in range(n)]


def verify_rational_orthogonal_int(M: list[list[int]], denom: int) -> dict:
    d = len(M)
    prod = mat_mul_int(mat_transpose_int(M), M)
    orth_ok = is_scalar_eye_int(prod, denom * denom)
    assert orth_ok
    max_num = max(abs(M[i][j]) for i in range(d) for j in range(d))
    mu_frac = Fraction(max_num, denom)
    mu_sq = Fraction(max_num * max_num, denom * denom)
    return {
        "dimension_d": d,
        "denominator": denom,
        "max_numerator": max_num,
        "mu_exact": frac_str(mu_frac),
        "mu_squared_exact": frac_str(mu_sq),
        "orthogonality_M_T_M_eq_denom2_I": orth_ok,
        "first_row": M[0],
    }


def is_sum_of_two_squares(n: int) -> tuple[bool, tuple[int, int] | None]:
    a = 0
    while a * a <= n:
        rem = n - a * a
        b = int(rem)
        # Integer square root exact
        r = isqrt_exact(b)
        if r * r == rem:
            return True, (a, r)
        a += 1
    return False, None


def isqrt_exact(n: int) -> int:
    if n < 0:
        raise ValueError("negative")
    if n < 2:
        return n
    x = n
    y = (x + 1) // 2
    while y < x:
        x = y
        y = (x + n // x) // 2
    return x


def factorize_int(n: int) -> dict[int, int]:
    factors: dict[int, int] = {}
    d = 2
    rem = n
    while d * d <= rem:
        while rem % d == 0:
            factors[d] = factors.get(d, 0) + 1
            rem //= d
        d += 1
    if rem > 1:
        factors[rem] = factors.get(rem, 0) + 1
    return factors


def is_prime_power(n: int) -> bool:
    if n < 2:
        return False
    fac = factorize_int(n)
    return len(fac) == 1


# ---------------------------------------------------------------------------
# Exact Cyclotomic Ring Z[zeta_24] = Z[x] / (Phi_24(x)), Phi_24(x) = x^8 - x^4 + 1
# ---------------------------------------------------------------------------
# Every element is a length-8 tuple of ints: c_0 + c_1 z + ... + c_7 z^7 where z^8 = z^4 - 1.
# Note z^12 = -1, z^24 = 1, and conj(z^k) = z^(24 - k mod 24).

def cyc24_zero() -> tuple[int, ...]:
    return (0, 0, 0, 0, 0, 0, 0, 0)


def cyc24_add(a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
    return tuple(a[i] + b[i] for i in range(8))


def cyc24_mul(a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
    raw = [0] * 15
    for i in range(8):
        if a[i] == 0:
            continue
        for j in range(8):
            raw[i + j] += a[i] * b[j]
    # Reduce modulo x^8 - x^4 + 1: x^k -> x^(k-4) - x^(k-8) for k >= 8
    for k in range(14, 7, -1):
        c = raw[k]
        if c != 0:
            raw[k - 4] += c
            raw[k - 8] -= c
            raw[k] = 0
    return tuple(raw[:8])


def build_zeta24_powers() -> list[tuple[int, ...]]:
    pows: list[tuple[int, ...]] = [(1, 0, 0, 0, 0, 0, 0, 0)]
    z = (0, 1, 0, 0, 0, 0, 0, 0)
    for _ in range(23):
        pows.append(cyc24_mul(pows[-1], z))
    assert cyc24_mul(pows[23], z) == pows[0]
    assert pows[12] == (-1, 0, 0, 0, 0, 0, 0, 0)
    return pows


ZETA24 = build_zeta24_powers()


def cyc24_conj(a: tuple[int, ...]) -> tuple[int, ...]:
    res = cyc24_zero()
    for k in range(8):
        if a[k] != 0:
            pk = ZETA24[(24 - k) % 24]
            res = tuple(res[i] + a[k] * pk[i] for i in range(8))
    return res


def cyc24_norm_sq_rational(a: tuple[int, ...]) -> tuple[int, ...]:
    return cyc24_mul(a, cyc24_conj(a))


def cyc24_is_int_multiple(a: tuple[int, ...]) -> tuple[bool, int]:
    if all(a[i] == 0 for i in range(1, 8)):
        return True, a[0]
    return False, 0


def exact_mub6_zeta24_sector() -> dict:
    """Exhaustive exact Z[zeta_24] search for ALL unit vectors v = (1/sqrt(6)) * (zeta_24^{e_j})
    (normalized with e_0 = 0) that are unbiased to F_6: |<f_k, v>|^2 = 1/6 for all k = 0..5.

    In integer scaling (multiplying by 6): S_k = sum_{j=0}^5 zeta_24^{e_j - 4*j*k}
    must satisfy |S_k|^2 = S_k * conj(S_k) == 6 in Z[zeta_24] for all k = 0..5.
    (Since F_6 has entries omega_6^{jk} = zeta_24^{4jk} / sqrt(6).)
    """
    # Step 1: Precompute all triples (a, b, c) in {0..23}^3 where e_0 = 0 is fixed for even indices
    # Actually use Parseval / half-sum structure:
    # Let E_k = sum_{j even} z^{e_j - 4jk}, O_k = sum_{j odd} z^{e_j - 4jk}.
    # Notice for k + 3 (mod 6): 4*j*(k+3) = 4*j*k + 12*j, so (-1)^j factor!
    # Therefore S_k = E_k + O_k and S_{k+3} = E_k - O_k for k = 0, 1, 2!
    # Hence |S_k|^2 + |S_{k+3}|^2 = 2(|E_k|^2 + |O_k|^2) = 12 => |E_k|^2 + |O_k|^2 = 6 for k = 0,1,2!
    # Even better: |E_0|^2 + |E_1|^2 + |E_2|^2 = 9 (Parseval on 3-element DFT!) and |O_0|^2 + |O_1|^2 + |O_2|^2 = 9!
    # Wait: E_k = z^{e0} + z^{e2 - 8k} + z^{e4 - 16k} (since j in {0, 2, 4}).
    # Let's bucket ALL 24^2 = 576 pairs (e2, e4) by their exact tuple (|E_0|^2, |E_1|^2, |E_2|^2)
    # and match with ALL 24^3 = 13824 triples (e1, e3, e5) with (|O_0|^2, |O_1|^2, |O_2|^2) = (6 - |E_0|^2, ...)!
    # THIS IS 100% EXHAUSTIVE OVER ALL 24^5 = 7,962,624 PHASE VECTORS IN < 0.2 SECONDS!!
    six_elem = (6, 0, 0, 0, 0, 0, 0, 0)

    even_by_profile: dict[tuple[tuple[int, ...], ...], list[tuple[int, int, tuple[tuple[int, ...], ...]]]] = {}
    for e2 in range(24):
        for e4 in range(24):
            Es = []
            norms = []
            for k in range(3):
                val = cyc24_add(
                    cyc24_add(ZETA24[0], ZETA24[(e2 - 8 * k) % 24]),
                    ZETA24[(e4 - 16 * k) % 24],
                )
                Es.append(val)
                norms.append(cyc24_norm_sq_rational(val))
            key = (norms[0], norms[1], norms[2])
            even_by_profile.setdefault(key, []).append((e2, e4, (Es[0], Es[1], Es[2])))

    # Complement target: 6 - norm_E
    needed_odd_keys = {}
    for key in even_by_profile:
        comp = tuple(
            tuple((6 if i == 0 else 0) - key[k][i] for i in range(8))
            for k in range(3)
        )
        needed_odd_keys[comp] = key

    solutions: list[tuple[int, int, int, int, int, int]] = []
    for e1 in range(24):
        for e3 in range(24):
            for e5 in range(24):
                Os = []
                onorms = []
                for k in range(3):
                    val = cyc24_add(
                        cyc24_add(ZETA24[(e1 - 4 * k) % 24], ZETA24[(e3 - 12 * k) % 24]),
                        ZETA24[(e5 - 20 * k) % 24],
                    )
                    Os.append(val)
                    onorms.append(cyc24_norm_sq_rational(val))
                okey = (onorms[0], onorms[1], onorms[2])
                if okey not in needed_odd_keys:
                    continue
                ekey = needed_odd_keys[okey]
                for e2, e4, Es in even_by_profile[ekey]:
                    ok = True
                    for k in range(3):
                        sk = cyc24_add(Es[k], Os[k])
                        if cyc24_norm_sq_rational(sk) != six_elem:
                            ok = False
                            break
                        sk3 = tuple(Es[k][i] - Os[k][i] for i in range(8))
                        if cyc24_norm_sq_rational(sk3) != six_elem:
                            ok = False
                            break
                    if ok:
                        solutions.append((0, e1, e2, e3, e4, e5))

    solutions.sort()
    # Direct verification of every single solution against all 6 Fourier rows
    for sol in solutions:
        for k in range(6):
            acc = cyc24_zero()
            for j in range(6):
                acc = cyc24_add(acc, ZETA24[(sol[j] - 4 * j * k) % 24])
            assert cyc24_norm_sq_rational(acc) == six_elem

    # Pairwise overlaps |<u, v>|^2 = |sum_j zeta_24^{u_j - v_j}|^2 / 36
    n_sol = len(solutions)
    adj = [[False for _ in range(n_sol)] for _ in range(n_sol)]
    overlap_counts: dict[str, int] = {}
    for i in range(n_sol):
        for j in range(i + 1, n_sol):
            acc = cyc24_zero()
            for t in range(6):
                acc = cyc24_add(acc, ZETA24[(solutions[i][t] - solutions[j][t]) % 24])
            nsq = cyc24_norm_sq_rational(acc)
            is_int, val = cyc24_is_int_multiple(nsq)
            assert is_int
            ov = frac_str(Fraction(val, 36))
            overlap_counts[ov] = overlap_counts.get(ov, 0) + 1
            if val == 0:
                adj[i][j] = True
                adj[j][i] = True

    degrees = [sum(1 for j in range(n_sol) if adj[i][j]) for i in range(n_sol)]
    # Find all 6-cliques (orthonormal bases of C^6)
    cliques: list[tuple[int, ...]] = []

    def backtrack(curr: list[int], candidates: list[int]) -> None:
        if len(curr) == 6:
            cliques.append(tuple(curr))
            return
        need = 6 - len(curr)
        if len(candidates) < need:
            return
        for idx, v in enumerate(candidates):
            nxt = [u for u in candidates[idx + 1:] if adj[v][u]]
            curr.append(v)
            backtrack(curr, nxt)
            curr.pop()

    backtrack([], list(range(n_sol)))

    # Check overlaps between distinct orthonormal bases
    inter_basis_overlaps: dict[str, int] = {}
    for b1 in range(len(cliques)):
        for b2 in range(b1 + 1, len(cliques)):
            for u in cliques[b1]:
                for v in cliques[b2]:
                    acc = cyc24_zero()
                    for t in range(6):
                        acc = cyc24_add(acc, ZETA24[(solutions[u][t] - solutions[v][t]) % 24])
                    nsq = cyc24_norm_sq_rational(acc)
                    is_int, val = cyc24_is_int_multiple(nsq)
                    assert is_int
                    ov = frac_str(Fraction(val, 36))
                    inter_basis_overlaps[ov] = inter_basis_overlaps.get(ov, 0) + 1

    return {
        "search_space_size": 24 * 24 * 24 * 24 * 24,
        "exact_ray_count": n_sol,
        "rays_exponents_mod24": [list(s) for s in solutions],
        "orthogonality_degrees": degrees,
        "orthonormal_bases_count": len(cliques),
        "orthonormal_bases_indices": [list(c) for c in cliques],
        "pairwise_overlap_spectrum_counts": overlap_counts,
        "inter_basis_overlap_spectrum_counts": inter_basis_overlaps,
        "unbiased_pair_exists_in_zeta24_sector": ("1/6" in overlap_counts),
    }


def write_cert(filename: str, payload: dict) -> dict:
    CERT_DIR.mkdir(parents=True, exist_ok=True)
    path = CERT_DIR / filename
    raw = json.dumps(payload, indent=2, sort_keys=True) + "\n"
    path.write_text(raw, encoding="utf-8", newline="\n")
    digest = hashlib.sha256(raw.encode("utf-8")).hexdigest()
    return {
        "file": filename,
        "sha256": digest,
        "bytes": len(raw.encode("utf-8")),
        "theorem_tag": payload.get("theorem_tag", ""),
    }


def run_all() -> dict:
    entries: list[dict] = []

    # Certs 01-06: Symmetric Paley conference matrices for d = 6, 10, 14, 18, 26, 30
    conf_specs = [
        ("cert01_paley_conference_d6.json", 6, paley_conference_prime(5)),
        ("cert02_paley_conference_d10_gf9.json", 10, paley_conference_gf9()),
        ("cert03_paley_conference_d14.json", 14, paley_conference_prime(13)),
        ("cert04_paley_conference_d18.json", 18, paley_conference_prime(17)),
        ("cert05_paley_conference_d26_gf25.json", 26, paley_conference_gf25()),
        ("cert06_paley_conference_d30.json", 30, paley_conference_prime(29)),
    ]
    for fname, d_val, mat in conf_specs:
        info = verify_conference_matrix(mat)
        info["theorem_tag"] = f"Theorem 1 (Paley Conference Attainment d={d_val})"
        entries.append(write_cert(fname, info))

    # Cert 07: Higher Paley conference orders d = 38, 42, 54, 62 (all prime p ≡ 1 mod 4)
    higher_conf = []
    for p in (37, 41, 53, 61):
        cmat = paley_conference_prime(p)
        v = verify_conference_matrix(cmat)
        higher_conf.append({
            "order_d": v["order_d"],
            "prime_p": p,
            "coherence_squared_exact": v["coherence_squared_exact"],
            "verified": v["ct_c_equals_d_minus_1_I"],
        })
    entries.append(write_cert("cert07_higher_paley_conferences.json", {
        "theorem_tag": "Theorem 1 (Higher Paley Conference Orders d=38,42,54,62)",
        "orders": higher_conf,
    }))

    # Cert 08: Complete Belevitch arithmetic dichotomy table for all d ≡ 2 (mod 4), 6 <= d <= 102
    belevitch_rows = []
    obstructed_orders = []
    for d in range(6, 103, 4):
        ok_sos, pair = is_sum_of_two_squares(d - 1)
        if not ok_sos:
            obstructed_orders.append(d)
        belevitch_rows.append({
            "order_d": d,
            "d_minus_1": d - 1,
            "is_sum_of_two_squares": ok_sos,
            "representation": list(pair) if pair is not None else None,
            "paley_prime_power": is_prime_power(d - 1),
            "strict_gap_proved": not ok_sos,
        })
    assert obstructed_orders == [22, 34, 58, 70, 78, 94]
    entries.append(write_cert("cert08_belevitch_dichotomy_le102.json", {
        "theorem_tag": "Theorem 1 (Belevitch Sum-of-Two-Squares Dichotomy d <= 102)",
        "obstructed_orders_le102": obstructed_orders,
        "total_orders_checked": len(belevitch_rows),
        "table": belevitch_rows,
    }))

    # Cert 09: Exact O(3) minimax witness I_3 - (2/3) J_3
    M3 = [
        [1, -2, -2],
        [-2, 1, -2],
        [-2, -2, 1],
    ]
    c09 = verify_rational_orthogonal_int(M3, 3)
    c09["theorem_tag"] = "Theorem 2 (Exact O(3) Minimax Witness mu=2/3)"
    c09["secant_lower_bound_sq"] = frac_str(Fraction(4, 9))
    c09["exact_tightness"] = (c09["mu_squared_exact"] == "4/9")
    assert c09["exact_tightness"]
    entries.append(write_cert("cert09_o3_exact_witness.json", c09))

    # Cert 10: Exact rational circulant SO(5, Q) witness (1/11) circ(3, 6, 2, -6, 6)
    M5 = circulant_int([3, 6, 2, -6, 6])
    c10 = verify_rational_orthogonal_int(M5, 11)
    c10["theorem_tag"] = "Theorem 2 (Rational Circulant SO(5,Q) Witness mu=6/11)"
    c10["secant_lower_bound_sq"] = frac_str(Fraction(4, 17))
    c10["householder_upper_bound"] = "3/5"
    c10["beats_householder"] = (Fraction(6, 11) < Fraction(3, 5))
    assert c10["beats_householder"]
    entries.append(write_cert("cert10_so5_rational_circulant.json", c10))

    # Cert 11: Exact rational circulant SO(7, Q) witness (1/2437) circ(-939,-522,1158,-384,1188,894,1042)
    M7 = circulant_int([-939, -522, 1158, -384, 1188, 894, 1042])
    c11 = verify_rational_orthogonal_int(M7, 2437)
    c11["theorem_tag"] = "Theorem 2 (Rational Circulant SO(7,Q) Witness mu=1188/2437)"
    c11["secant_lower_bound_sq"] = frac_str(Fraction(4, 25))
    c11["householder_upper_bound"] = "5/7"
    c11["beats_householder"] = (Fraction(1188, 2437) < Fraction(5, 7))
    assert c11["beats_householder"]
    entries.append(write_cert("cert11_so7_rational_circulant.json", c11))

    # Cert 12: Householder rational orthogonal upper bounds I_d - (2/d) J_d for odd d = 3..25
    hh_rows = []
    for d in range(3, 26, 2):
        # (d * I_d - 2 * J_d) has diag d - 2, off-diag -2, norm^2 = (d-2)^2 + (d-1)*4 = d^2
        # dot of two distinct rows = 2*(d-2)*(-2) + (d-2)*4 = 0
        Mhh = [[(d - 2) if i == j else -2 for j in range(d)] for i in range(d)]
        v = verify_rational_orthogonal_int(Mhh, d)
        hh_rows.append({
            "dimension_d": d,
            "householder_mu": v["mu_exact"],
            "secant_lb_sq": frac_str(Fraction(4, 4 * d - 3)),
            "quad_lb_sq": frac_str(Fraction(2, 2 * d - 1)),
            "welch_lb_sq": frac_str(Fraction(1, d)),
            "secant_strictly_beats_quad": Fraction(4, 4 * d - 3) > Fraction(2, 2 * d - 1),
        })
    entries.append(write_cert("cert12_odd_householder_and_secant_table.json", {
        "theorem_tag": "Theorem 2 (Odd-Dimension Secant vs Quadratic vs Welch Hierarchy d=3..25)",
        "rows": hh_rows,
    }))

    # Cert 13: Spectral divisibility scan for ALL odd d in [3, 1001]: s^2 = 4d - 3 and s | d
    perfect_sq_odd = []
    tight_odd = []
    for d in range(3, 1002, 2):
        val = 4 * d - 3
        s = isqrt_exact(val)
        if s * s == val:
            divides = (d % s == 0)
            perfect_sq_odd.append({"d": d, "s": s, "s_divides_d": divides})
            if divides:
                tight_odd.append(d)
    assert tight_odd == [3]
    entries.append(write_cert("cert13_odd_spectral_divisibility_scan.json", {
        "theorem_tag": "Theorem 2 (Unique d=3 Spectral Divisibility Rigidity Scan d <= 1001)",
        "odd_dimensions_scanned": 500,
        "perfect_square_candidates": perfect_sq_odd,
        "tight_solutions": tight_odd,
    }))

    # Cert 14: Exact rational orthogonal witnesses for d = 10 and d = 26 (from Paley C_10, C_26)
    C10 = paley_conference_gf9()
    C26 = paley_conference_gf25()
    v10 = verify_rational_orthogonal_int(C10, 3)
    v26 = verify_rational_orthogonal_int(C26, 5)
    entries.append(write_cert("cert14_rational_conference_orthogonal_o10_o26.json", {
        "theorem_tag": "Theorem 1 (Exact Rational Orthogonal Conference Attainment in O(10,Q) and O(26,Q))",
        "O10_Q": {"mu_exact": v10["mu_exact"], "mu_squared_exact": v10["mu_squared_exact"], "verified": True},
        "O26_Q": {"mu_exact": v26["mu_exact"], "mu_squared_exact": v26["mu_squared_exact"], "verified": True},
    }))

    # Cert 15: Real two-basis MUB coherence excess over Welch bound 1/d
    mub_real_rows = []
    for d in [3, 5, 6, 7, 10, 14, 18, 22, 26, 30, 34]:
        if d % 4 == 2:
            lb_sq = Fraction(1, d - 1)
            status = "exact_conference" if is_sum_of_two_squares(d - 1)[0] else "strict_belevitch_gap"
        else:
            lb_sq = Fraction(4, 4 * d - 3)
            status = "exact_d3" if d == 3 else "strict_spectral_gap"
        excess = lb_sq - Fraction(1, d)
        rel_excess = excess * d
        mub_real_rows.append({
            "dimension_d": d,
            "welch_complex_mu2": frac_str(Fraction(1, d)),
            "real_lower_bound_mu2": frac_str(lb_sq),
            "absolute_excess": frac_str(excess),
            "relative_excess_factor": frac_str(rel_excess),
            "regime": status,
        })
    entries.append(write_cert("cert15_real_mub_coherence_excess.json", {
        "theorem_tag": "Theorem 3 (Real Two-Basis MUB Coherence Excess vs Complex Welch Bound)",
        "rows": mub_real_rows,
    }))

    # Cert 16: Exhaustive exact Z[zeta_24] MUB-6 cyclotomic sector certification
    cyc_info = exact_mub6_zeta24_sector()
    assert cyc_info["exact_ray_count"] == 12
    assert cyc_info["orthonormal_bases_count"] == 4
    assert all(deg == 8 for deg in cyc_info["orthogonality_degrees"])
    assert not cyc_info["unbiased_pair_exists_in_zeta24_sector"]
    assert set(cyc_info["pairwise_overlap_spectrum_counts"].keys()) == {"0", "1/3"}
    assert set(cyc_info["inter_basis_overlap_spectrum_counts"].keys()) == {"0", "1/3", "1"}
    cyc_info["theorem_tag"] = "Theorem 3 (Exhaustive Z[zeta_24] MUB-6 Cyclotomic Sector Obstruction)"
    entries.append(write_cert("cert16_mub6_zeta24_cyclotomic_obstruction.json", cyc_info))

    manifest = {
        "paper_id": "paper124-orthogonal-minimax-coherence-and-conference-rigidity",
        "author": "Lluis Eriksson",
        "certificate_count": len(entries),
        "zero_float_policy": "pure int and fractions.Fraction only",
        "certificates": entries,
    }
    manifest_path = CERT_DIR / "MANIFEST.json"
    manifest_path.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8", newline="\n")
    return manifest


if __name__ == "__main__":
    m = run_all()
    print(f"VERIFIED_ALL_16_CERTIFICATES count={m['certificate_count']}")
