"""Adversarial test suite for Paper 124 (56 strict tests)."""

from __future__ import annotations

import ast
import hashlib
import json
import sys
from fractions import Fraction
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "verification"))
import verify_orthogonal_coherence as voc

CERT_DIR = ROOT / "certificates"
LEAN_FILE = ROOT / "lean" / "OrthogonalMinimaxCoherence.lean"
VERIFIER_FILE = ROOT / "verification" / "verify_orthogonal_coherence.py"


def load_cert(name: str) -> dict:
    return json.loads((CERT_DIR / name).read_text(encoding="utf-8"))


# ---------------------------------------------------------------------------
# 1. Zero-Float AST Policy & Structural Integrity Tests (1-10)
# ---------------------------------------------------------------------------
def test_01_ast_no_float_calls_or_literals():
    tree = ast.parse(VERIFIER_FILE.read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            pytest.fail(f"Float literal found at line {node.lineno}")
        if isinstance(node, ast.Name) and node.id == "float":
            pytest.fail(f"float builtin referenced at line {node.lineno}")


def test_02_ast_no_truediv_or_pow():
    tree = ast.parse(VERIFIER_FILE.read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.BinOp) and isinstance(node.op, (ast.Div, ast.Pow)):
            # Allow Path `/` joins only; check no numeric Div or Pow
            if isinstance(node.op, ast.Pow):
                pytest.fail(f"Pow operator at line {node.lineno}")
            # Check Path joins: left is Name('ROOT'|'CERT_DIR') or BinOp
            if not (
                isinstance(node.left, ast.Name) and node.left.id in ("ROOT", "CERT_DIR")
                or isinstance(node.left, ast.Attribute)
                or isinstance(node.left, ast.Call)
                or isinstance(node.left, ast.BinOp)
            ):
                pytest.fail(f"Numeric Div operator at line {node.lineno}")


def test_03_ast_no_limit_denominator_or_math_imports():
    src = VERIFIER_FILE.read_text(encoding="utf-8")
    tree = ast.parse(src)
    for node in ast.walk(tree):
        if isinstance(node, ast.Attribute) and node.attr == "limit_denominator":
            pytest.fail(f"limit_denominator attribute at line {node.lineno}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                assert alias.name not in ("math", "numpy", "scipy", "sympy", "decimal")
        if isinstance(node, ast.ImportFrom):
            assert node.module not in ("math", "numpy", "scipy", "sympy", "decimal")


def test_04_manifest_exists_and_has_16_certs():
    manifest = json.loads((CERT_DIR / "MANIFEST.json").read_text(encoding="utf-8"))
    assert manifest["certificate_count"] == 16
    assert len(manifest["certificates"]) == 16


def test_05_all_manifest_sha256_match_disk():
    manifest = json.loads((CERT_DIR / "MANIFEST.json").read_text(encoding="utf-8"))
    for entry in manifest["certificates"]:
        p = CERT_DIR / entry["file"]
        assert p.exists(), f"Missing {entry['file']}"
        raw = p.read_bytes()
        assert hashlib.sha256(raw).hexdigest() == entry["sha256"]
        assert len(raw) == entry["bytes"]


def test_06_all_certificates_have_theorem_tags():
    manifest = json.loads((CERT_DIR / "MANIFEST.json").read_text(encoding="utf-8"))
    for entry in manifest["certificates"]:
        assert entry["theorem_tag"].startswith("Theorem ")


def _strip_lean_comments(src: str) -> str:
    import re
    no_block = re.sub(r"/-.*?-/", "", src, flags=re.S)
    return "\n".join(line.split("--", 1)[0] for line in no_block.splitlines())


def test_07_lean_file_has_20_theorems_and_no_sorry():
    code = _strip_lean_comments(LEAN_FILE.read_text(encoding="utf-8"))
    assert code.count("theorem thm") == 20
    assert "sorry" not in code
    assert "admit" not in code


def test_08_lean_file_has_no_grind_or_classical():
    code = _strip_lean_comments(LEAN_FILE.read_text(encoding="utf-8"))
    assert "grind" not in code
    assert "Classical." not in code
    assert "axiom " not in code


def test_09_lean_prints_axioms_for_all_20_theorems():
    src = LEAN_FILE.read_text(encoding="utf-8")
    assert src.count("#print axioms thm") == 20


def test_10_verifier_idempotent_manifest_hashes():
    before = (CERT_DIR / "MANIFEST.json").read_text(encoding="utf-8")
    voc.run_all()
    after = (CERT_DIR / "MANIFEST.json").read_text(encoding="utf-8")
    assert before == after


# ---------------------------------------------------------------------------
# 2. Theorem 1: Conference Matrices & Belevitch Dichotomy (11-26)
# ---------------------------------------------------------------------------
@pytest.mark.parametrize("p", [5, 13, 17, 29, 37, 41, 53, 61])
def test_11_to_18_paley_prime_conference_exact(p):
    C = voc.paley_conference_prime(p)
    info = voc.verify_conference_matrix(C)
    assert info["order_d"] == p + 1
    assert info["ct_c_equals_d_minus_1_I"] is True
    assert info["coherence_squared_exact"] == f"1/{p}"


def test_19_paley_gf9_d10_exact():
    C = voc.paley_conference_gf9()
    info = voc.verify_conference_matrix(C)
    assert info["order_d"] == 10
    assert info["coherence_squared_exact"] == "1/9"


def test_20_paley_gf25_d26_exact():
    C = voc.paley_conference_gf25()
    info = voc.verify_conference_matrix(C)
    assert info["order_d"] == 26
    assert info["coherence_squared_exact"] == "1/25"


def test_21_cert01_through_cert06_orders():
    expected = [
        ("cert01_paley_conference_d6.json", 6, "1/5"),
        ("cert02_paley_conference_d10_gf9.json", 10, "1/9"),
        ("cert03_paley_conference_d14.json", 14, "1/13"),
        ("cert04_paley_conference_d18.json", 18, "1/17"),
        ("cert05_paley_conference_d26_gf25.json", 26, "1/25"),
        ("cert06_paley_conference_d30.json", 30, "1/29"),
    ]
    for fname, d, mu2 in expected:
        c = load_cert(fname)
        assert c["order_d"] == d
        assert c["coherence_squared_exact"] == mu2
        assert c["ct_c_equals_d_minus_1_I"] is True


def test_22_belevitch_obstructed_orders_le102():
    c = load_cert("cert08_belevitch_dichotomy_le102.json")
    assert c["obstructed_orders_le102"] == [22, 34, 58, 70, 78, 94]
    assert c["total_orders_checked"] == 25


@pytest.mark.parametrize("d", [22, 34, 58, 70, 78, 94])
def test_23_to_28_belevitch_no_sum_of_two_squares(d):
    ok, pair = voc.is_sum_of_two_squares(d - 1)
    assert ok is False
    assert pair is None


def test_29_rational_conference_o10_and_o26():
    c = load_cert("cert14_rational_conference_orthogonal_o10_o26.json")
    assert c["O10_Q"]["mu_exact"] == "1/3"
    assert c["O26_Q"]["mu_exact"] == "1/5"


def test_30_polynomial_identity_exhaustive_grid():
    for m in range(1, 8):
        for x in range(m + 1):
            for y in range(m + 1):
                lhs = x * y - (x * x + y * y - m * m)
                rhs = (m - x) * (m - y) + x * (m - x) + y * (m - y)
                assert lhs == rhs
                assert lhs >= 0


def test_31_three_row_sign_parity_exhaustive_d6():
    # Exhaustive check over all sign vectors in {-1, +1}^6 with row 1 = (+1)^6
    for mask2 in range(64):
        for mask3 in range(64):
            p12 = sum(1 for j in range(6) if (mask2 >> j) & 1)
            p13 = sum(1 for j in range(6) if (mask3 >> j) & 1)
            p23 = sum(1 for j in range(6) if ((mask2 >> j) & 1) == ((mask3 >> j) & 1))
            assert not (p12 == 3 and p13 == 3 and p23 == 3)
            assert (p12 + p13 + p23) % 2 == 0


def test_32_shared_zero_column_impossibility():
    # For any odd m = 4k + 1, sum of m terms in {-1, +1} is odd hence never 0
    for k in range(1, 15):
        m = 4 * k + 1
        for p in range(m + 1):
            assert 2 * p - m != 0


# ---------------------------------------------------------------------------
# 3. Theorem 2: Odd-Dimension Secant Bound, Divisibility & Rational Witnesses (33-46)
# ---------------------------------------------------------------------------
def test_33_o3_witness_cert():
    c = load_cert("cert09_o3_exact_witness.json")
    assert c["mu_exact"] == "2/3"
    assert c["mu_squared_exact"] == "4/9"
    assert c["exact_tightness"] is True


def test_34_so5_rational_circulant_cert():
    c = load_cert("cert10_so5_rational_circulant.json")
    assert c["mu_exact"] == "6/11"
    assert c["mu_squared_exact"] == "36/121"
    assert c["beats_householder"] is True
    assert Fraction(4, 17) < Fraction(36, 121) < Fraction(9, 25)


def test_35_so7_rational_circulant_cert():
    c = load_cert("cert11_so7_rational_circulant.json")
    assert c["mu_exact"] == "1188/2437"
    assert c["beats_householder"] is True
    assert Fraction(4, 25) < Fraction(1188 * 1188, 2437 * 2437) < Fraction(25, 49)


def test_36_secant_identity_exact_integers():
    for m in range(2, 7):
        for r in range(1, m):
            delta = m * m - r * r
            for s in range(delta + 1):
                lhs = delta * delta * (m * m - s) - (m * delta - (m - r) * s) * (m * delta - (m - r) * s)
                rhs = (m - r) * (m - r) * s * (delta - s)
                assert lhs == rhs
                assert lhs >= 0


def test_37_odd_spectral_divisibility_unique_d3():
    c = load_cert("cert13_odd_spectral_divisibility_scan.json")
    assert c["odd_dimensions_scanned"] == 500
    assert c["tight_solutions"] == [3]


def test_38_odd_spectral_divisibility_extended_d5001():
    tight = []
    for d in range(3, 5002, 2):
        val = 4 * d - 3
        s = voc.isqrt_exact(val)
        if s * s == val and d % s == 0:
            tight.append(d)
    assert tight == [3]


def test_39_odd_secant_strictly_beats_quad_and_welch():
    c = load_cert("cert12_odd_householder_and_secant_table.json")
    assert len(c["rows"]) == 12
    for row in c["rows"]:
        assert row["secant_strictly_beats_quad"] is True
        d = row["dimension_d"]
        assert Fraction(4, 4 * d - 3) > Fraction(2, 2 * d - 1) > Fraction(1, d)


def test_40_odd_nonvanishing_threshold():
    for d in range(3, 50, 2):
        assert Fraction(4, 4 * d - 3) < Fraction(1, d - 1)


def test_41_o3_seidel_equation_holds():
    # S = -J_3 + I_3 satisfies S^2 + S = 2 I_3
    S = [[0, -1, -1], [-1, 0, -1], [-1, -1, 0]]
    S2 = voc.mat_mul_int(S, S)
    for i in range(3):
        for j in range(3):
            target = 2 if i == j else 0
            assert S2[i][j] + S[i][j] == target


def test_42_so5_circulant_determinant_plus_one():
    # Check exact determinant of M5 = 11^5 (so U_5 in SO(5, Q))
    M5 = voc.circulant_int([3, 6, 2, -6, 6])
    # Exact Bareiss determinant over Fraction
    A = [[Fraction(x, 1) for x in row] for row in M5]
    det = Fraction(1, 1)
    for col in range(5):
        piv = next(r for r in range(col, 5) if A[r][col] != 0)
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            det = -det
        pv = A[col][col]
        det *= pv
        for r in range(col + 1, 5):
            factor = A[r][col] * Fraction(pv.denominator, pv.numerator)
            for c in range(col, 5):
                A[r][c] -= factor * A[col][c]
    assert det == Fraction(11 * 11 * 11 * 11 * 11, 1)


def test_43_so7_circulant_orthogonality_direct():
    def exact_det(mat):
        n = len(mat)
        A = [[Fraction(x, 1) for x in row] for row in mat]
        det = Fraction(1, 1)
        for col in range(n):
            piv = next(r for r in range(col, n) if A[r][col] != 0)
            if piv != col:
                A[col], A[piv] = A[piv], A[col]
                det = -det
            pv = A[col][col]
            det *= pv
            for r in range(col + 1, n):
                factor = A[r][col] * Fraction(pv.denominator, pv.numerator)
                for c in range(col, n):
                    A[r][c] -= factor * A[col][c]
        return det

    # Verify det(U_3) = -1 (Householder reflection)
    M3 = [[1, -2, -2], [-2, 1, -2], [-2, -2, 1]]
    assert exact_det(M3) == Fraction(-27, 1)
    # Verify U_7 orthogonality and det(U_7) = +1
    M7 = voc.circulant_int([-939, -522, 1158, -384, 1188, 894, 1042])
    P = voc.mat_mul_int(voc.mat_transpose_int(M7), M7)
    assert voc.is_scalar_eye_int(P, 2437 * 2437)
    assert exact_det(M7) == Fraction(2437 ** 7, 1)


def test_44_householder_orthogonality_d9():
    M9 = [[7 if i == j else -2 for j in range(9)] for i in range(9)]
    v = voc.verify_rational_orthogonal_int(M9, 9)
    assert v["mu_exact"] == "7/9"


def test_45_belevitch_higher_example_d122_vs_d118():
    # d=122: d-1=121=11^2+0^2 (sum of 2 squares); d=118: d-1=117=9*13=9^2+6^2 (sum of 2 squares)
    # d=130: d-1=129=3*43 (NOT sum of 2 squares, 129 % 9 == 3)
    assert voc.is_sum_of_two_squares(121)[0] is True
    assert voc.is_sum_of_two_squares(117)[0] is True
    assert voc.is_sum_of_two_squares(129)[0] is False


def test_46_real_mub_excess_table():
    c = load_cert("cert15_real_mub_coherence_excess.json")
    assert len(c["rows"]) == 11
    by_d = {r["dimension_d"]: r for r in c["rows"]}
    assert by_d[3]["absolute_excess"] == "1/9"
    assert by_d[6]["absolute_excess"] == "1/30"
    assert by_d[22]["regime"] == "strict_belevitch_gap"


# ---------------------------------------------------------------------------
# 4. Theorem 3: Exact Z[zeta_24] Cyclotomic MUB-6 Obstruction (47-56)
# ---------------------------------------------------------------------------
def test_47_zeta24_ring_relations():
    z = (0, 1, 0, 0, 0, 0, 0, 0)
    assert voc.ZETA24[0] == (1, 0, 0, 0, 0, 0, 0, 0)
    assert voc.ZETA24[12] == (-1, 0, 0, 0, 0, 0, 0, 0)
    assert voc.cyc24_mul(voc.ZETA24[23], z) == voc.ZETA24[0]
    # Phi_24(z) = z^8 - z^4 + 1 = 0
    lhs = tuple(voc.ZETA24[8][i] - voc.ZETA24[4][i] + voc.ZETA24[0][i] for i in range(8))
    assert lhs == voc.cyc24_zero()


def test_48_zeta24_conjugation_unit_modulus():
    for k in range(24):
        nrm = voc.cyc24_norm_sq_rational(voc.ZETA24[k])
        assert nrm == (1, 0, 0, 0, 0, 0, 0, 0)


def test_49_cert16_exact_ray_count_12():
    c = load_cert("cert16_mub6_zeta24_cyclotomic_obstruction.json")
    assert c["search_space_size"] == 7962624
    assert c["exact_ray_count"] == 12


def test_50_cert16_four_orthonormal_bases():
    c = load_cert("cert16_mub6_zeta24_cyclotomic_obstruction.json")
    assert c["orthonormal_bases_count"] == 4
    assert c["orthogonality_degrees"] == [8] * 12


def test_51_cert16_zero_unbiased_pairs():
    c = load_cert("cert16_mub6_zeta24_cyclotomic_obstruction.json")
    assert c["unbiased_pair_exists_in_zeta24_sector"] is False
    assert "1/6" not in c["pairwise_overlap_spectrum_counts"]
    assert "1/6" not in c["inter_basis_overlap_spectrum_counts"]


def test_52_cert16_inter_basis_spectrum_exact_0_and_third():
    c = load_cert("cert16_mub6_zeta24_cyclotomic_obstruction.json")
    assert c["pairwise_overlap_spectrum_counts"] == {"0": 48, "1/3": 18}
    assert c["inter_basis_overlap_spectrum_counts"] == {"0": 132, "1/3": 72, "1": 12}


def test_53_cert16_every_ray_directly_unbiased_to_f6():
    c = load_cert("cert16_mub6_zeta24_cyclotomic_obstruction.json")
    six_elem = (6, 0, 0, 0, 0, 0, 0, 0)
    for exps in c["rays_exponents_mod24"]:
        assert len(exps) == 6
        assert exps[0] == 0
        for k in range(6):
            acc = voc.cyc24_zero()
            for j in range(6):
                acc = voc.cyc24_add(acc, voc.ZETA24[(exps[j] - 4 * j * k) % 24])
            assert voc.cyc24_norm_sq_rational(acc) == six_elem


def test_54_cert16_bases_pairwise_orthogonal():
    c = load_cert("cert16_mub6_zeta24_cyclotomic_obstruction.json")
    rays = c["rays_exponents_mod24"]
    for basis in c["orthonormal_bases_indices"]:
        assert len(basis) == 6
        for idx_a in range(6):
            for idx_b in range(idx_a + 1, 6):
                u = rays[basis[idx_a]]
                v = rays[basis[idx_b]]
                acc = voc.cyc24_zero()
                for t in range(6):
                    acc = voc.cyc24_add(acc, voc.ZETA24[(u[t] - v[t]) % 24])
                assert acc == voc.cyc24_zero()


def test_55_dft_f6_unitarity_in_zeta24():
    # Check F_6^* F_6 = 6 I_6 in Z[zeta_24]
    for r1 in range(6):
        for r2 in range(6):
            acc = voc.cyc24_zero()
            for j in range(6):
                acc = voc.cyc24_add(acc, voc.ZETA24[(4 * j * (r1 - r2)) % 24])
            target = (6, 0, 0, 0, 0, 0, 0, 0) if r1 == r2 else voc.cyc24_zero()
            assert acc == target


def test_56_higher_paley_cert07_integrity():
    c = load_cert("cert07_higher_paley_conferences.json")
    assert [o["order_d"] for o in c["orders"]] == [38, 42, 54, 62]
    assert all(o["verified"] for o in c["orders"])
