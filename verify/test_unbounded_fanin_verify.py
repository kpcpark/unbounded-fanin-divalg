"""
Standalone deterministic pytest verification & adversarial stress-test suite for
`unbounded_fanin_verify.py` (accompanying `C_infty(C^c) = 3c` and division-algebra bounds).
"""
from __future__ import annotations

import ast
from fractions import Fraction
from pathlib import Path
import sys

import pytest

_HERE = Path(__file__).resolve().parent
if str(_HERE) not in sys.path:
    sys.path.insert(0, str(_HERE))

import unbounded_fanin_verify as uv  # noqa: E402

STRICT_ALLOWED_STDLIB = frozenset({
    "__future__",
    "dataclasses",
    "fractions",
    "itertools",
    "math",
    "random",
    "typing",
})
BANNED_CALLS = frozenset({"eval", "exec", "compile", "__import__", "open"})


def test_ast_purity_and_line_budget() -> None:
    target = Path(__file__).resolve().parent / "unbounded_fanin_verify.py"
    source = target.read_text(encoding="utf-8")
    lines = source.splitlines()
    assert len(lines) < 1000, f"unbounded_fanin_verify.py has {len(lines)} >= 1000 lines"

    tree = ast.parse(source, filename=str(target))
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                assert alias.name in STRICT_ALLOWED_STDLIB, f"Forbidden import {alias.name}"
        elif isinstance(node, ast.ImportFrom):
            mod = node.module or ""
            assert mod in STRICT_ALLOWED_STDLIB, f"Forbidden from-import {mod}"
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            assert node.func.id not in BANNED_CALLS, f"Forbidden call {node.func.id}"


def test_def_a1_dag_evaluator_and_validation() -> None:
    circ = uv.ArithCircuit(3, ("a", "b", "c"))
    a, b, c = circ.var(0), circ.var(1), circ.var(2)
    one = circ.const(1)
    p_rep = circ.prod((a, a, circ.sum(((one, 1), (b, 1)))))
    p_nest = circ.prod((circ.sum(((p_rep, 1), (c, 2))), circ.sum(((a, 1), (b, -1), (one, 3)))))
    out = circ.affine(((p_nest, 2), (p_rep, -1)), offset=5)
    circ.set_outputs((out,))
    assert circ.product_count == 2 and circ.max_fanin == 3

    pa, pb, pc = uv.poly_var(0), uv.poly_var(1), uv.poly_var(2)
    exp_rep = uv.poly_mul(uv.poly_mul(pa, pa), uv.poly_add(uv.poly_const(1), pb))
    exp_nest = uv.poly_mul(
        uv.poly_add(exp_rep, uv.poly_scale(pc, 2)),
        uv.poly_add(uv.poly_sub(pa, pb), uv.poly_const(3)),
    )
    target = uv.poly_add(uv.poly_sub(uv.poly_scale(exp_nest, 2), exp_rep), uv.poly_const(5))
    res = uv.verify_circuit_exact(circ, (target,), seed=1)
    assert res["exact"] and res["max_abs_error"] == Fraction(0) and res["max_eval_error"] == Fraction(0)

    with pytest.raises(ValueError):
        circ.prod((a,))


def test_optimal_r_plus_3c_over_q_f2_f3() -> None:
    suite = uv.verify_optimal_r_plus_3c_suite()
    assert suite["passed"] is True
    assert suite["real_complex"]["R^0xC^1"]["product_count"] == 3
    assert suite["real_complex"]["R^0xC^2"]["product_count"] == 6
    assert suite["real_complex"]["R^0xC^3"]["product_count"] == 9
    assert suite["real_complex"]["R^0xC^4"]["product_count"] == 12
    assert suite["real_complex"]["R^2xC^3"]["product_count"] == 11
    for c in (1, 2, 3):
        assert suite["F4_over_F2"][f"F4^{c}"]["product_count"] == 3 * c
        assert suite["F4_over_F2"][f"F4^{c}"]["max_abs_error"] == Fraction(0)
        assert suite["F9_over_F3"][f"F9^{c}"]["product_count"] == 3 * c
        assert suite["F9_over_F3"][f"F9^{c}"]["max_abs_error"] == Fraction(0)

    c4_1, t4_1 = uv.build_gf_quad_ext_circuit_and_target(1, 2)
    for bits in range(16):
        pt = [Fraction((bits >> k) & 1) for k in range(4)]
        assert c4_1.evaluate_point(pt) == [uv.poly_eval(t, pt, mod_p=2) for t in t4_1]


def test_exact_vs_approximate_separation_bini_and_spiizer_e24() -> None:
    sep = uv.verify_exact_vs_approx_separation()
    assert sep["passed"] is True
    assert sep["m2_a22_zero_exact"]["product_count"] == 6
    assert sep["m2_a22_zero_exact"]["max_abs_error"] == Fraction(0)

    for b_run, expected_d in zip(sep["bini_5prod"], (Fraction(1, 10), Fraction(1, 100), Fraction(1, 1000))):
        assert b_run["product_count"] == 5
        assert b_run["max_abs_error"] == expected_d
        assert Fraction(b_run["inv_delta_blowup"]) == Fraction(1) / expected_d

    e24 = sep["spiizer_e24_c3"]
    for run, expected_d in zip(e24, (Fraction(1, 10), Fraction(1, 100), Fraction(1, 1000))):
        assert run["product_count"] == 7
        assert run["fanins"] == [24, 20, 20, 20, 20, 20, 20]
        assert Fraction(run["output_scale_delta_inv2"]) == Fraction(1) / (2 * expected_d * expected_d)
        assert Fraction(run["coeff_err_over_delta2"]) == Fraction(2)
    assert e24[2]["max_eval_error"] < e24[1]["max_eval_error"] / 90


def test_adversarial_topological_elimination_c_h_o_and_m2() -> None:
    suite = uv.verify_adversarial_elimination_suite()
    assert suite["passed"] is True
    for label in ("C_d2", "H_d4", "O_d8"):
        case = suite["cases"][label]
        assert case["adv_exact_error"] == "0"
        assert case["elim_outcome"] == "dropped_d_plus_1"
        assert case["adv_max_fanin"] == 4
    m2_case = suite["cases"]["M2_a22_zero"]
    assert m2_case["adv_exact_error"] == "0"
    assert m2_case["dropped"] >= 2 and m2_case["psi_products"] >= 4

    for seed in range(3):
        c_base = uv.build_real_complex_optimal_circuit(0, 1)
        c_tgts = uv.division_algebra_targets(2)
        c_adv = uv.build_adversarial_nested_circuit(c_base, (0, 1), (2, 3), seed=seed)
        assert uv.verify_circuit_exact(c_adv, c_tgts, seed=seed)["max_abs_error"] == Fraction(0)
        res_c = uv.run_topological_elimination(c_adv, (0, 1), (2, 3), (), c_tgts, ())
        assert res_c["passed"] and res_c["outcome"] == "dropped_d_plus_1" and res_c["dropped"] >= 3


def test_branch2_constant_shift_contradiction_d2_and_d4() -> None:
    circ = uv.ArithCircuit(8, tuple(f"v{i}" for i in range(8)))
    xs = [circ.var(i) for i in range(4)]
    ys = [circ.var(4 + i) for i in range(4)]
    q0 = circ.prod((circ.affine(((xs[0], 1),), -2), circ.affine(((ys[0], 1),), 3)))
    q1 = circ.prod((circ.affine(((xs[1], 1), (q0, 2)), 1), circ.affine(((ys[1], -1),), 2)))
    q2 = circ.prod((circ.affine(((xs[2], 1), (q1, -1)), -4), circ.affine(((ys[2], 3),), -1)))
    q3 = circ.prod((circ.affine(((xs[3], 1), (q0, 1), (q2, 1)), -3), circ.affine(((ys[3], 1),), 5)))
    circ.set_outputs((q0, q1, q2, q3))
    res = uv.run_topological_elimination(circ, (0, 1, 2, 3), (4, 5, 6, 7), (), uv.division_algebra_targets(4), ())
    assert res["passed"] is True
    assert res["outcome"] == "contradiction_at_step_d"
    assert res["alpha_shift"] == [Fraction(2), Fraction(-1), Fraction(4), Fraction(3)]
    assert res["bilinear_11"]["innovation_ranks"] == [1, 1, 1, 1]
    assert res["bilinear_11"]["surviving_outside_span"] == 0


def test_m2_hyperplane_6_orbits() -> None:
    res = uv.classify_m2_hyperplane_orbits()
    assert res["passed"] is True
    orbits = res["orbits"]
    expected = {
        "Orbit 1: a22=0": (4, 2, 6, False),
        "Orbit 2: a11+a22=0": (4, 4, 6, True),
        "Orbit 3a: a11+b22=0": (4, 2, 6, False),
        "Orbit 3b: a11+b11=0": (4, 3, 7, True),
        "Orbit 4: a11+a22+b11=0": (4, 4, 7, True),
        "Orbit 5: trA+trB=0": (4, 4, 7, True),
    }
    for name, (dim_w, min_r, max_r, e13) in expected.items():
        info = orbits[name]
        assert info["dimW"] == dim_w and info["dimW_F2"] == dim_w
        assert info["min_quad_rank"] == min_r
        assert info["max_quad_rank"] == max_r
        assert info["lemma_e13_applies"] is e13
        assert info["nullstellensatz_no_rank2"] is e13
        assert info["has_F2_linear_product"] is (not e13)


def test_run_all_verifications_master() -> None:
    res = uv.run_all_verifications()
    assert res["all_passed"] is True
