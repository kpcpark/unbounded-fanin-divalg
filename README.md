# Unbounded Fan-In Lower Bounds for Finite-Dimensional Division Algebras and $C_\infty(\mathbb{C}^c) = 3c$

[![Lean 4](https://img.shields.io/badge/Lean-v4.36.0-blue.svg)](lean-toolchain)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)

This repository contains the complete **Lean 4.36.0 + Mathlib4 formalization**, **exact zero-error Python symbolic companion**, and **standalone LaTeX manuscript** resolving the open problem posed by Yuval Spiizer in [*Partial Homogenization and the Structure of Optimal Algebraic Algorithms*](https://arxiv.org/abs/2611.23622) (`arXiv:2611.23622v1`, Section 3 / Theorem 1.5(b) / Theorem E.20): proving $C_\infty(\mathbb{C}^c) = 3c$ for every $c \ge 1$ (in particular $C_\infty(\mathbb{C}^3) = 9$), together with general direct-sum lower bounds for arbitrary finite-dimensional division algebras over every field.

---

## 1. Main Mathematical Results

Let $C_\infty(\phi)$ denote the minimum number of product gates (of arbitrary unbounded fan-in) in a division-free arithmetic circuit DAG (`Definition A.1` of `arXiv:2611.23622v1`) of arbitrary depth computing $\phi$, where linear combinations are free.

| Theorem (`paper/main.tex`) | Mathematical Statement | Lean 4 Identifier (`UnboundedFanIn`) |
| :--- | :--- | :--- |
| **Theorem 1.1** ($d \ge 2$) | Over any field $F$ (including $`\mathbb{F}_2`$), any $d$-dimensional division algebra $D$ ($d \ge 2$, unit/associativity not required), and any tuple $`\psi \in (F[X_2])^k`$, $`C_\infty(D \oplus \psi) \ge (d + 1) + C_\infty(\psi)`$. | `divAlg_direct_sum_unbounded_fanin_lb` |
| **Theorem 1.1** ($d = 1$) | For $d = 1$, $C_\infty(F \oplus \psi) \ge 1 + C_\infty(\psi)$ over every field $F$. | `field_direct_sum_unbounded_fanin_lb` |
| **Theorem 1.2** | Over every field $F$ and all $r, c \in \mathbb{N}$, if $a^2 - p_\kappa ab + q_\kappa b^2 \neq 0$ on $(a,b) \neq (0,0)$, then $C_\infty\!\left(F^r \times \prod_{\kappa=1}^c F[\tau]/(\tau^2 - p_\kappa\tau + q_\kappa)\right) = r + 3c$. | `quad_ext_tubal_ring_exact` |
| **Corollary 1.3** | For $p_\kappa^2 < 4q_\kappa$ over $\mathbb{R}$, $C_\infty(\mathbb{R}^r \times \prod_\kappa \mathbb{R}[\tau]/(\tau^2 - p_\kappa\tau + q_\kappa)) = r + 3c$. In particular, **$C_\infty(\mathbb{C}^c) = 3c$ for all $c \in \mathbb{N}$** and **$C_\infty(\mathbb{C}^3) = 9$**. | `real_tubal_ring_exact`, `complex_powers_exact`, `complex_cube_exact` |
| **Theorem 1.4** | Over $\mathbb{R}$, $C_\infty(\mathbb{H}^q) \ge 5q$ for $q$ quaternion multiplications and $C_\infty(\mathbb{O}^s) \ge 9s$ for $s$ octonion multiplications (no zero divisors verified via Degen's 8-square identity). | `quaternions_unbounded_fanin_lb`, `octonions_unbounded_fanin_lb` |

### Why Previous Techniques Stopped at $2c + 2$
Classical direct-sum bounds (Winograd 1970, Fiduccia–Zalcstein 1977, Grigoriev 1978, Alder–Strassen 1981) require fan-in $\le 2$ bilinear gates, while Spiizer's single-gate linear hyperplane restriction (`Lemma E.18`) and constant-free partial homogenization eliminate at most one spare gate on $\mathbb{C}^c$ (`2c + 2 <= C_∞(ℂ^c)`, leaving $c \ge 3$ open). Our proof introduces **Topological Division-Algebra Elimination** (`ValidActiveSeq`) combined with a **field-universal zero-locus subspace dichotomy** (`zero_locus_subspace_dichotomy`), **constant-shift forcing**, and a **shifted $(1,1)$-bilinear projection** (`bilinProj`) that closes the critical branch $|A_d| = m - d$ without assuming bounded fan-in, bounded depth, infinite base fields, or associativity.

---

## 2. Repository Structure and Lean 4 Mapping

```text
unbounded-fanin-divalg/
├── lean-toolchain                  # leanprover/lean4:v4.36.0
├── lakefile.toml                   # Lake project targeting UnboundedFanIn (pinned mathlib4 v4.36.0)
├── lake-manifest.json              # Locked transitive dependency commits (mathlib rev fc4f59e...)
├── UnboundedFanIn.lean             # Root barrel + main_theorems_summary
├── UnboundedFanIn/
│   ├── Model.lean                  # Def A.1 DAG <-> CircuitSeq equivalence & FinDivAlg foundations
│   ├── Elimination.lean            # ValidActiveSeq, eliminate_one_step, eliminate_loop, projection
│   ├── Bilinear.lean               # Jacobian rank |E| >= d, constant-shift forcing, (1,1)-bilinProj contradiction
│   └── LowerBounds.lean            # Main theorems: D ⊕ ψ, tubal rings, ℂ^c, ℍ^q, 𝕆^s
├── scripts/
│   └── check_axioms.lean           # #print axioms check for all 9 exported theorems
├── verify/
│   ├── unbounded_fanin_verify.py   # Pure-stdlib symbolic verifier (Fraction / GF(2) / GF(3))
│   ├── test_unbounded_fanin_verify.py  # 8-test pytest suite (AST purity, exact r+3c, Bini/E.24 contrast, adversarial)
│   └── run_verify.py               # Zero-dependency CLI verification runner
├── paper/
│   └── main.tex                    # Self-contained LaTeX manuscript (arXiv-ready)
├── LICENSE                         # MIT License
└── CITATION.cff                    # Machine-readable citation metadata
```

Every theorem in the formalization uses **only the three standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` placeholders, zero `native_decide`, and no custom axioms.

---

## 3. Reproducing the Verification

### Lean 4.36.0 Kernel Check
Install [elan](https://github.com/leanprover/elan), fetch prebuilt Mathlib4 oleans, build the library, and audit theorem axioms:

```bash
lake exe cache get
lake build
lake env lean scripts/check_axioms.lean
```

### Exact Symbolic Python Companion (Pure Standard Library)
Requires Python 3.10+ (plus `pytest` only for the test runner):

```bash
python verify/run_verify.py
pytest verify/test_unbounded_fanin_verify.py -v
```

What `verify/` checks with exact rational (`Fraction`) and finite-field (`GF(2)`, `GF(3)`) arithmetic:
- Exact $0$-error `Def A.1` DAG evaluation and `product_count = r + 3c` witnesses over $\mathbb{R}$, $\mathbb{C}$, $\mathbb{F}_4/\mathbb{F}_2$ (exhaustive 16-point check on $\mathbb{F}_4$), and $\mathbb{F}_9/\mathbb{F}_3$.
- Separation between exact complexity and border/approximate complexity: $`M_2|_{a_{22}=0}`$ exact $6$-product vs. Bini $5$-product ($\delta^{-1}$ blowup), and $\mathbb{C}^3$ exact $9$-product vs. Spiizer `Example E.24` $7$-product approximate circuit (fan-ins `[24, 20, 20, 20, 20, 20, 20]`, $\frac{1}{2}\delta^{-2}$ output scaling, $O(\delta^2)$ error).
- Adversarial deeply nested high-fan-in obfuscated circuits on $\mathbb{C}$, $\mathbb{H}$, $\mathbb{O}$, and $`M_2|_{a_{22}=0}`$, plus Branch 2 constant-shift $\alpha$ contradiction examples.
- 6-orbit classification of $2 \times 2$ matrix multiplication hyperplane restrictions $`M_2|_{\ker \ell}`$ over $\mathbb{Q}$ and $`\mathbb{F}_2`$ for follow-up work on $`C_\infty(M_2)`$.

---

## 4. AI-Assistance and Methodology Disclosure

In the interest of complete scholarly transparency regarding attribution: the detailed proof discovery and technical constructions, all subcase analyses, the Lean 4.36.0 + Mathlib4 formalization, the companion Python exact symbolic verifier, and the drafting of the manuscript text (`paper/main.tex`) were predominantly generated by AI systems orchestrated and directed by the author. The human author selected the target open problems from `arXiv:2611.23622v1`, steered the overall topological variable-elimination and normal-form pipeline, audited the formalization of `Definition A.1` and every exported theorem statement against the literature, and enforced scope boundaries and referee-level consistency checks throughout. **All mathematical claims and theorems presented in `paper/main.tex` are independently and deterministically verified** by the Lean 4.36.0 kernel (typechecking against `mathlib4 v4.36.0` using only `propext`, `Classical.choice`, and `Quot.sound`, with zero `sorry`s) and the standalone exact Python symbolic verifier.

---

## 5. Citation

- **Paper / Archive DOI (v1.1.0):** `https://doi.org/10.5281/zenodo.24657386` (Concept DOI, all versions: `https://doi.org/10.5281/zenodo.24604175`)
- **Repository:** `https://github.com/kpcpark/unbounded-fanin-divalg`
- **Primary Open-Problem Source:** Yuval Spiizer, *Partial Homogenization and the Structure of Optimal Algebraic Algorithms*, `arXiv:2611.23622v1` (2026).
