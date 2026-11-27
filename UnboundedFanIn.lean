import UnboundedFanIn.Model
import UnboundedFanIn.Elimination
import UnboundedFanIn.Bilinear
import UnboundedFanIn.LowerBounds

namespace UnboundedFanIn

/-- Unified entry-point theorem bundling the division-algebra direct-sum lower bound,
    exact tubal-ring complexity `r + 3c`, `C_∞(ℂ^c) = 3c`, and `ℍ^q` / `𝕆^s` lower bounds. -/
theorem main_theorems_summary :
    (∀ (F : Type) [Field F] (d : ℕ), 2 ≤ d → ∀ (D : FinDivAlg F d)
      (X₂ : Type) [DecidableEq X₂] (ψ : List (MvPolynomial X₂ F))
      (C : ArithCircuit F ((Fin d ⊕ Fin d) ⊕ X₂)),
      C.computes (divAlgDirectSum D ψ) →
      ∃ C' : ArithCircuit F X₂,
        C'.computes ψ ∧ C'.productCount + (d + 1) ≤ C.productCount) ∧
    (∀ (F : Type) [Field F] (r c : ℕ) (p q : Fin c → F),
      (∀ κ a b, a^2 - p κ * a * b + q κ * b^2 = 0 → a = 0 ∧ b = 0) →
      (∀ C : ArithCircuit F ((Fin r ⊕ Fin r) ⊕ (Fin c × (Fin 2 ⊕ Fin 2))),
        C.computes (tubalPolys F r c p q) → r + 3 * c ≤ C.productCount) ∧
      (∃ C : ArithCircuit F ((Fin r ⊕ Fin r) ⊕ (Fin c × (Fin 2 ⊕ Fin 2))),
        C.computes (tubalPolys F r c p q) ∧ C.productCount = r + 3 * c)) ∧
    (∀ c : ℕ,
      (∀ C : ArithCircuit ℝ ((Fin 0 ⊕ Fin 0) ⊕ (Fin c × (Fin 2 ⊕ Fin 2))),
        C.computes (tubalPolys ℝ 0 c (fun _ => 0) (fun _ => 1)) → 3 * c ≤ C.productCount) ∧
      (∃ C : ArithCircuit ℝ ((Fin 0 ⊕ Fin 0) ⊕ (Fin c × (Fin 2 ⊕ Fin 2))),
        C.computes (tubalPolys ℝ 0 c (fun _ => 0) (fun _ => 1)) ∧ C.productCount = 3 * c)) ∧
    (∀ (q : ℕ) (C : ArithCircuit ℝ (Fin q × (Fin 4 ⊕ Fin 4))),
      C.computes (iteratedDivAlgPolys quaternionDivAlg q) →
      5 * q ≤ C.productCount) ∧
    (∀ (s : ℕ) (C : ArithCircuit ℝ (Fin s × (Fin 8 ⊕ Fin 8))),
      C.computes (iteratedDivAlgPolys octonionDivAlg s) →
      9 * s ≤ C.productCount) :=
  ⟨fun F _ d hd D X₂ _ ψ C h => divAlg_direct_sum_unbounded_fanin_lb F d hd D X₂ ψ C h,
   fun F _ r c p q h => quad_ext_tubal_ring_exact F r c p q h,
   complex_powers_exact,
   quaternions_unbounded_fanin_lb,
   octonions_unbounded_fanin_lb⟩

end UnboundedFanIn
