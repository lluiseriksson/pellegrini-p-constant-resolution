"""Pytest verification suite for pellegrini-p-constant-resolution."""
import json
import math
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "src"))
import verify_pconstant as vp


def test_manifest_exists_and_consistent():
    m = json.loads(Path("certs/manifest.json").read_text(encoding="utf-8"))
    assert m["G1_minimal_p2"]["order"] == 4032
    assert m["G1_minimal_p2"]["fpf_violations"] == 0
    assert m["G1_minimal_p2"]["odd_nonabelian_lt63"] == [21, 27, 39, 55, 57]
    assert m["G2_minimal_odd_nonhom"]["order"] == 5832
    assert m["G2_minimal_odd_nonhom"]["fpf_violations"] == 0
    assert m["G3_nonabelian_p2"]["order"] == 258048
    assert m["G3_nonabelian_p2"]["fpf_violations"] == 0
    assert m["G3_nonabelian_p2"]["center_order"] == 64
    assert m["SL2_5_2I"]["order"] == 120
    assert m["SL2_5_2I"]["derived_order"] == 120


def test_f64_primitive_and_fpf():
    assert vp.verify_f64_irred(67)
    g = 2
    assert vp.poly_pow_f2(g, 63, 67) == 1
    assert vp.poly_pow_f2(g, 21, 67) != 1
    assert vp.poly_pow_f2(g, 9, 67) != 1


def test_gr_lifts_up_to_e5():
    for e in range(1, 6):
        m = 1 << e
        f = vp.graeffe_lift(e)
        y = [0, 1, 0, 0, 0, 0]
        assert vp.pmod_pow(y, 63, f, m) == [1] + [0] * 5
        y2 = vp.pmod_pow(y, 2, f, m)
        assert vp.eval_poly_ring(f, y2, f, m) == [0] * 6
        assert [c % 2 for c in f] == [1, 1, 0, 0, 0, 0, 1]


def test_sl25_embeddings_all_non_unit_zero():
    m = json.loads(Path("certs/manifest.json").read_text(encoding="utf-8"))
    for emb in m["SL2_5_2I"]["embeddings"]:
        assert emb["non_unit_det"] == 0
    assert m["SL2_5_2I"]["order_distribution"] == {
        "1": 1, "2": 1, "3": 20, "4": 30, "5": 24, "6": 20, "10": 24
    }


def test_g4_nonabelian_odd_primes():
    m = json.loads(Path("certs/manifest.json").read_text(encoding="utf-8"))
    assert [r["p"] for r in m["G4_nonabelian_odd_examples"]] == [43, 127, 211]
    for r in m["G4_nonabelian_odd_examples"]:
        assert r["fpf_violations"] == 0
        assert r["group_order"] == (r["p"] ** 6) * 63
        assert math.gcd(r["p"], 63) == 1


def test_ast_zero_float():
    res = subprocess.run(
        [sys.executable, "scripts/check_ast.py", "src/verify_pconstant.py"],
        capture_output=True, text=True, check=True,
    )
    assert "(float_lits=0, float_calls=0, float_imports=0, truediv=0)" in res.stdout
