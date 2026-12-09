"""Pytest suite for zero-float exact verification of m_perp(S^3) <= 27/40."""
import os
import subprocess
import sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
sys.path.insert(0, os.path.join(ROOT, "src"))

import audit_zero_float
import verify_all


def test_zero_float_ast_audit():
    target = os.path.join(ROOT, "src", "verify_all.py")
    assert audit_zero_float.audit_file(target) == []


def test_f4_structures_and_o4_congruence():
    bases, s8, t6 = verify_all.discover_f4_structures()
    assert len(bases) == 24
    assert len(s8) == 9
    assert len(t6) == 16
    verify_all.verify_o4_congruence_certificates(s8, t6)


def test_r12_and_r6_exhaustive_raw():
    max_r12, tight_r12, max_r6 = verify_all.verify_r12_and_r6_exact()
    assert max_r12 == 18
    assert tight_r12 == 17269
    assert max_r6 == 0


def test_primal_tightness_27_40():
    bases, s8, t6 = verify_all.discover_f4_structures()
    s8_w, t6_w = verify_all.verify_primal_tightness_witness(bases, s8, t6)
    assert sum(s8_w.values()) == 1
    assert sum(t6_w.values()) == 1


def test_chebyshev_period12():
    verify_all.verify_chebyshev_period12()


def test_f4_orbits_and_bounds():
    bases, s8, t6 = verify_all.discover_f4_structures()
    group = verify_all.build_aut_f4_group()
    assert len(group) == 1152
    has_orbs, max1, tight1, max3 = verify_all.verify_f4_via_orbits(bases, s8, t6, group)
    assert has_orbs is True
    assert max1 == 306
    assert tight1 == 2112
    assert max3 == 98


def test_independent_c_raw_verifier():
    c_src = os.path.join(ROOT, "src", "verify_raw_masks.c")
    c_bin = os.path.join(ROOT, "verify_raw_masks_bin")
    subprocess.run(["gcc", "-O2", "-Wall", "-Wextra", "-Werror", "-o", c_bin, c_src], check=True)
    res = subprocess.run([c_bin], check=True, capture_output=True, text=True)
    assert "ALL ZERO-SYMMETRY-TRUST INTEGER BOUNDS PASSED!" in res.stdout
    assert "27/40" in res.stdout
    assert "49/72" in res.stdout
