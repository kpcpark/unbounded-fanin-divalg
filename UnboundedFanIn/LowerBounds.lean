import UnboundedFanIn.Bilinear

/-!
# Module 4: Main Division-Algebra, Tubal-Ring, `ℂ^c`, Quaternion, and Octonion Theorems

Proves the `∀`-quantified unbounded fan-in direct-sum lower bounds and exact complexity formulas:
- `divAlg_direct_sum_unbounded_fanin_lb` (`d ≥ 2`, drop `d + 1`) and
  `field_direct_sum_unbounded_fanin_lb` (`d = 1`, drop `1`) over every field `F`.
- `quad_ext_tubal_ring_exact`: `C_∞(F^r × ∏_κ F[τ]/(τ² - p_κ τ + q_κ)) = r + 3c` over every field `F`.
- `real_tubal_ring_exact`, `complex_powers_exact` (`∀ c, C_∞(ℂ^c) = 3c`), and `complex_cube_exact` (`C_∞(ℂ^3) = 9`).
- `quaternions_unbounded_fanin_lb` (`∀ q, 5 * q ≤ C.productCount`) and
  `octonions_unbounded_fanin_lb` (`∀ s, 9 * s ≤ C.productCount` via Degen's 8-square identity).
  (Note: extension to `2×2` matrix multiplication `M_2` is left for future work.)
-/

namespace UnboundedFanIn

open Matrix Submodule Module BigOperators

/-! ## Section 5: Main Division-Algebra, Tubal-Ring, `ℂ^c`, Quaternion & Octonion Theorems -/

section MainDivAlgTheorems

/-- **Main Theorem 1:** Direct-sum unbounded fan-in lower bound for any `d ≥ 2` division algebra `D`
    over ANY field `F` (including `𝔽_2`): eliminating `D` drops product count by at least `d + 1`. -/
theorem divAlg_direct_sum_unbounded_fanin_lb :
    ∀ (F : Type*) [Field F] (d : ℕ), 2 ≤ d → ∀ (D : FinDivAlg F d)
      (X₂ : Type*) [DecidableEq X₂] (ψ : List (MvPolynomial X₂ F))
      (C : ArithCircuit F ((Fin d ⊕ Fin d) ⊕ X₂)),
      C.computes (divAlgDirectSum D ψ) →
      ∃ C' : ArithCircuit F X₂, C'.computes ψ ∧ C'.productCount + (d + 1) ≤ C.productCount := by
  intro F _ d hd D X₂ _ ψ C hcomp
  let S := C.toCircuitSeq
  have hS_comp : S.computes (divAlgDirectSum D ψ) := C.toCircuitSeq_computes _ hcomp
  have htarg_D : ∀ p ∈ divAlgPolys D, MvPolynomial.rename Sum.inl p ∈ divAlgDirectSum D ψ :=
    fun p hp => List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
  have htarg_ψ : ∀ g ∈ ψ, MvPolynomial.rename Sum.inr g ∈ divAlgDirectSum D ψ :=
    fun g hg => List.mem_append_right _ (List.mem_map.mpr ⟨g, hg, rfl⟩)
  obtain ⟨res, hbranch⟩ := eliminate_loop S (divAlgDirectSum D ψ) hS_comp d
  rcases hbranch with ⟨hEd, hAd⟩ | ⟨hEd, hdone⟩
  · by_cases hlt : res.st.A.card + (d + 1) ≤ C.productCount
    · obtain ⟨C', hC'c, hC'p⟩ := project_psi_of_elimResult res ψ htarg_ψ
      exact ⟨C', hC'c, by rw [hC'p]; exact hlt⟩
    · have hAm : res.st.A.card + d = C.productCount := by omega
      by_cases hhas : ∃ k ∈ res.st.A, ∃ x : Fin d ⊕ Fin d, Sum.inl x ∈ (res.st.q_cur k).vars
      · obtain ⟨_, _, τ, st', _, _, _, _, _, hcard_lt, _, _, hval', hτ_inr, _, _, _, htarget_map, _⟩ :=
          eliminate_one_step res.st res.valid hhas
        have hfixes' : ∀ y : X₂, (τ.comp res.σ) (MvPolynomial.X (Sum.inr y)) =
            MvPolynomial.X (Sum.inr y) := fun y => by
          simp [res.fixes_X₂ y, hτ_inr y]
        obtain ⟨C', hC'c, hC'p⟩ := project_psi_of_state st' hval' (τ.comp res.σ) hfixes' ψ
          (fun g hg => htarget_map _ (res.target_mem _ (htarg_ψ g hg)))
        refine ⟨C', hC'c, ?_⟩
        omega
      · push Not at hhas
        exact False.elim (divAlg_normal_form_contradiction hd D hS_comp htarg_D res hhas hAm)
  · obtain ⟨_, _, _, _, _, hE_ge, _⟩ := divAlg_elim_subspace_properties (by omega) D htarg_D res hdone
    have hE_eq : res.st.E.card = d := le_antisymm hEd hE_ge
    by_cases hlt : res.st.A.card + (d + 1) ≤ C.productCount
    · obtain ⟨C', hC'c, hC'p⟩ := project_psi_of_elimResult res ψ htarg_ψ
      exact ⟨C', hC'c, by rw [hC'p]; exact hlt⟩
    · have hAm : res.st.A.card + d = C.productCount := by
        have := res.card_add
        rw [hE_eq] at this
        omega
      exact False.elim (divAlg_normal_form_contradiction hd D hS_comp htarg_D res hdone hAm)

/-- **Main Theorem 2:** `d = 1` field direct-sum unbounded fan-in lower bound over EVERY field `F`. -/
theorem field_direct_sum_unbounded_fanin_lb :
    ∀ (F : Type*) [Field F] (D : FinDivAlg F 1) (X₂ : Type*) [DecidableEq X₂]
      (ψ : List (MvPolynomial X₂ F)) (C : ArithCircuit F ((Fin 1 ⊕ Fin 1) ⊕ X₂)),
      C.computes (divAlgDirectSum D ψ) →
      ∃ C' : ArithCircuit F X₂, C'.computes ψ ∧ C'.productCount + 1 ≤ C.productCount := by
  intro F _ D X₂ _ ψ C hcomp
  let S := C.toCircuitSeq
  have hS_comp : S.computes (divAlgDirectSum D ψ) := C.toCircuitSeq_computes _ hcomp
  have htarg_D : ∀ p ∈ divAlgPolys D, MvPolynomial.rename Sum.inl p ∈ divAlgDirectSum D ψ :=
    fun p hp => List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
  have htarg_ψ : ∀ g ∈ ψ, MvPolynomial.rename Sum.inr g ∈ divAlgDirectSum D ψ :=
    fun g hg => List.mem_append_right _ (List.mem_map.mpr ⟨g, hg, rfl⟩)
  obtain ⟨res0, hE0⟩ := eliminate_loop S (divAlgDirectSum D ψ) hS_comp 0
  rcases hE0 with ⟨hE_zero, _⟩ | ⟨hE_le, hdone0⟩
  · by_cases hhas : ∃ k ∈ res0.st.A, ∃ x : Fin 1 ⊕ Fin 1, Sum.inl x ∈ (res0.st.q_cur k).vars
    · obtain ⟨_, _, τ, st', _, _, _, _, _, hcard_lt, _, _, hval', hτ_inr, _, _, _, htarget_map, _⟩ :=
        eliminate_one_step res0.st res0.valid hhas
      have hfixes' : ∀ y : X₂, (τ.comp res0.σ) (MvPolynomial.X (Sum.inr y)) =
          MvPolynomial.X (Sum.inr y) := fun y => by
        simp [res0.fixes_X₂ y, hτ_inr y]
      obtain ⟨C', hC'c, hC'p⟩ := project_psi_of_state st' hval' (τ.comp res0.σ) hfixes' ψ
        (fun g hg => htarget_map _ (res0.target_mem _ (htarg_ψ g hg)))
      have hA_le : res0.st.A.card ≤ C.productCount := by simpa [hE_zero] using res0.card_add
      exact ⟨C', hC'c, by omega⟩
    · push Not at hhas
      obtain ⟨_, _, _, _, _, hE_ge, _⟩ := divAlg_elim_subspace_properties le_rfl D htarg_D res0 hhas
      omega
  · obtain ⟨_, _, _, _, _, hE_ge, _⟩ := divAlg_elim_subspace_properties le_rfl D htarg_D res0 hdone0
    omega

section TubalAndCayleyDickson

private lemma computes_of_rename_equiv {F V₁ V₂ : Type*} [CommRing F]
    (C : ArithCircuit F V₂) (e : V₁ ≃ V₂)
    {l₁ : List (MvPolynomial V₁ F)} {l₂ : List (MvPolynomial V₂ F)}
    (hl : l₂ = l₁.map (MvPolynomial.rename e))
    (hcomp : C.computes l₂) :
    (C.renameVars e.symm).computes l₁ := by
  have hr := C.renameVars_computes e.symm hcomp
  rw [hl, List.map_map] at hr
  have hcomp_id : (MvPolynomial.rename (e.symm : V₂ → V₁) ∘ MvPolynomial.rename e :
      MvPolynomial V₁ F → MvPolynomial V₁ F) = id := by
    funext p
    dsimp only [Function.comp_def]
    rw [MvPolynomial.rename_rename]
    have hinv : (e.symm : V₂ → V₁) ∘ e = id := funext e.left_inv
    rw [hinv, MvPolynomial.rename_id_apply]
    rfl
  rwa [hcomp_id, List.map_id] at hr

/-- 1-dimensional division algebra `F` itself. -/
def fieldDivAlg (F : Type*) [Field F] : FinDivAlg F 1 where
  c _ _ _ := 1
  no_zero_divisors := by
    intro x y h
    have h0 := h 0
    simp only [Fin.sum_univ_one, one_mul, mul_eq_zero] at h0
    rcases h0 with hx | hy
    · left; ext i; fin_cases i; exact hx
    · right; ext i; fin_cases i; exact hy

/-- 2-dimensional division algebra `F[τ]/(τ² - p τ + q)` over ANY field `F` (including `𝔽_2`). -/
def quadExtDivAlg {F : Type*} [Field F] (p q : F)
    (hirr : ∀ a b : F, a^2 - p * a * b + q * b^2 = 0 → a = 0 ∧ b = 0) : FinDivAlg F 2 where
  c a b s := match a.val, b.val, s.val with
    | 0, 0, 0 => 1
    | 1, 1, 0 => -q
    | 0, 1, 1 => 1
    | 1, 0, 1 => 1
    | 1, 1, 1 => p
    | _, _, _ => 0
  no_zero_divisors := by
    intro x y h
    have h0 : x 0 * y 0 - q * x 1 * y 1 = 0 := by
      have h' := h 0
      simp [Fin.sum_univ_two] at h'
      rw [← h']
      ring
    have h1 : x 0 * y 1 + x 1 * y 0 + p * x 1 * y 1 = 0 := by
      have h' := h 1
      simp [Fin.sum_univ_two] at h'
      rw [← h']
      ring
    have hnorm : (x 0 ^ 2 - p * x 0 * (-x 1) + q * (-x 1) ^ 2) * y 1 = 0 := by
      calc (x 0 ^ 2 - p * x 0 * (-x 1) + q * (-x 1) ^ 2) * y 1
          = x 0 * (x 0 * y 1 + x 1 * y 0 + p * x 1 * y 1) - x 1 * (x 0 * y 0 - q * x 1 * y 1) := by ring
        _ = 0 := by rw [h1, h0]; ring
    rcases mul_eq_zero.mp hnorm with hN | hy1
    · obtain ⟨hx0, hnx1⟩ := hirr (x 0) (-x 1) hN
      have hx1 : x 1 = 0 := neg_eq_zero.mp hnx1
      left; ext i; fin_cases i <;> assumption
    · have h0' : x 0 * y 0 = 0 := by simpa [hy1] using h0
      have h1' : x 1 * y 0 = 0 := by simpa [hy1] using h1
      by_cases hy0 : y 0 = 0
      · right; ext i; fin_cases i <;> assumption
      · left
        have hx0 : x 0 = 0 := (mul_eq_zero.mp h0').resolve_right hy0
        have hx1 : x 1 = 0 := (mul_eq_zero.mp h1').resolve_right hy0
        ext i; fin_cases i <;> assumption

/-- Polynomial list for the tubal ring `F^r × ∏_{κ : Fin c} F[τ]/(τ^2 - p κ τ + q κ)`. -/
noncomputable def tubalPolys (F : Type*) [Field F] : (r c : ℕ) → (p q : Fin c → F) →
    List (MvPolynomial ((Fin r ⊕ Fin r) ⊕ (Fin c × (Fin 2 ⊕ Fin 2))) F)
  | 0, 0, _, _ => []
  | r + 1, c, p, q =>
    let head : MvPolynomial ((Fin (r + 1) ⊕ Fin (r + 1)) ⊕ (Fin c × (Fin 2 ⊕ Fin 2))) F :=
      MvPolynomial.X (Sum.inl (Sum.inl 0)) * MvPolynomial.X (Sum.inl (Sum.inr 0))
    let e : ((Fin r ⊕ Fin r) ⊕ (Fin c × (Fin 2 ⊕ Fin 2))) →
        ((Fin (r + 1) ⊕ Fin (r + 1)) ⊕ (Fin c × (Fin 2 ⊕ Fin 2))) :=
      fun v => match v with
        | .inl (.inl i) => .inl (.inl i.succ)
        | .inl (.inr i) => .inl (.inr i.succ)
        | .inr z => .inr z
    head :: (tubalPolys F r c p q).map (MvPolynomial.rename e)
  | 0, c + 1, p, q =>
    let a0 := MvPolynomial.X (R := F) (Sum.inr ((0 : Fin (c + 1)), Sum.inl (0 : Fin 2)))
    let a1 := MvPolynomial.X (R := F) (Sum.inr ((0 : Fin (c + 1)), Sum.inl (1 : Fin 2)))
    let b0 := MvPolynomial.X (R := F) (Sum.inr ((0 : Fin (c + 1)), Sum.inr (0 : Fin 2)))
    let b1 := MvPolynomial.X (R := F) (Sum.inr ((0 : Fin (c + 1)), Sum.inr (1 : Fin 2)))
    let head0 := a0 * b0 - MvPolynomial.C (q 0) * a1 * b1
    let head1 := a0 * b1 + a1 * b0 + MvPolynomial.C (p 0) * a1 * b1
    let e : ((Fin 0 ⊕ Fin 0) ⊕ (Fin c × (Fin 2 ⊕ Fin 2))) →
        ((Fin 0 ⊕ Fin 0) ⊕ (Fin (c + 1) × (Fin 2 ⊕ Fin 2))) :=
      fun v => match v with
        | .inl x => .inl x
        | .inr (κ, z) => .inr (κ.succ, z)
    head0 :: head1 :: (tubalPolys F 0 c (p ∘ Fin.succ) (q ∘ Fin.succ)).map (MvPolynomial.rename e)

private def tubalHeadFieldEquiv (r c : ℕ) :
    ((Fin 1 ⊕ Fin 1) ⊕ ((Fin r ⊕ Fin r) ⊕ (Fin c × (Fin 2 ⊕ Fin 2)))) ≃
      ((Fin (r + 1) ⊕ Fin (r + 1)) ⊕ (Fin c × (Fin 2 ⊕ Fin 2))) where
  toFun v := match v with
    | .inl (.inl _) => .inl (.inl 0)
    | .inl (.inr _) => .inl (.inr 0)
    | .inr (.inl (.inl i)) => .inl (.inl i.succ)
    | .inr (.inl (.inr i)) => .inl (.inr i.succ)
    | .inr (.inr z) => .inr z
  invFun v := match v with
    | .inl (.inl i) => Fin.cases (.inl (.inl 0)) (fun j => .inr (.inl (.inl j))) i
    | .inl (.inr i) => Fin.cases (.inl (.inr 0)) (fun j => .inr (.inl (.inr j))) i
    | .inr z => .inr (.inr z)
  left_inv v := by
    rcases v with ⟨i | i⟩ | ⟨⟨i | i⟩ | z⟩
    · fin_cases i; rfl
    · fin_cases i; rfl
    · simp
    · simp
    · rfl
  right_inv v := by
    rcases v with ⟨i | i⟩ | z
    · refine Fin.cases rfl (fun _ => rfl) i
    · refine Fin.cases rfl (fun _ => rfl) i
    · rfl

private def tubalHeadQuadEquiv (c : ℕ) :
    ((Fin 2 ⊕ Fin 2) ⊕ ((Fin 0 ⊕ Fin 0) ⊕ (Fin c × (Fin 2 ⊕ Fin 2)))) ≃
      ((Fin 0 ⊕ Fin 0) ⊕ (Fin (c + 1) × (Fin 2 ⊕ Fin 2))) where
  toFun v := match v with
    | .inl z => .inr (0, z)
    | .inr (.inl x) => .inl x
    | .inr (.inr (κ, z)) => .inr (κ.succ, z)
  invFun v := match v with
    | .inl x => .inr (.inl x)
    | .inr (κ, z) => Fin.cases (.inl z) (fun κ' => .inr (.inr (κ', z))) κ
  left_inv v := by
    rcases v with z | ⟨⟨x | x⟩ | ⟨κ, z⟩⟩
    · simp
    · exact Fin.elim0 x
    · exact Fin.elim0 x
    · simp
  right_inv v := by
    rcases v with ⟨x | x⟩ | ⟨κ, z⟩
    · exact Fin.elim0 x
    · exact Fin.elim0 x
    · refine Fin.cases rfl (fun _ => rfl) κ

private lemma tubalPolys_succ_left {F : Type*} [Field F] (r c : ℕ) (p q : Fin c → F) :
    tubalPolys F (r + 1) c p q =
      (divAlgDirectSum (fieldDivAlg F) (tubalPolys F r c p q)).map
        (MvPolynomial.rename (tubalHeadFieldEquiv r c)) := by
  simp only [tubalPolys, divAlgDirectSum, divAlgPolys, List.map_map,
    List.ofFn_succ, List.ofFn_zero, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
  congr 1
  · simp [fieldDivAlg, tubalHeadFieldEquiv]
  · refine List.map_congr_left fun g _ => ?_
    simp only [Function.comp_def, MvPolynomial.rename_rename]
    refine congrArg (fun φ => MvPolynomial.rename φ g) ?_
    ext v
    rcases v with ⟨i | i⟩ | z <;> rfl

private lemma tubalPolys_succ_right {F : Type*} [Field F] (c : ℕ) (p q : Fin (c + 1) → F)
    (hirr : ∀ a b : F, a^2 - p 0 * a * b + q 0 * b^2 = 0 → a = 0 ∧ b = 0) :
    tubalPolys F 0 (c + 1) p q =
      (divAlgDirectSum (quadExtDivAlg (p 0) (q 0) hirr)
        (tubalPolys F 0 c (p ∘ Fin.succ) (q ∘ Fin.succ))).map
        (MvPolynomial.rename (tubalHeadQuadEquiv c)) := by
  simp only [tubalPolys, divAlgDirectSum, divAlgPolys, List.map_map,
    List.ofFn_succ, List.ofFn_zero, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
  have h0 : MvPolynomial.rename (tubalHeadQuadEquiv c)
      (MvPolynomial.rename Sum.inl (∑ a : Fin 2, ∑ b : Fin 2,
        MvPolynomial.C ((quadExtDivAlg (p 0) (q 0) hirr).c a b 0) *
          MvPolynomial.X (Sum.inl a) * MvPolynomial.X (Sum.inr b))) =
      MvPolynomial.X (Sum.inr (0, Sum.inl 0)) * MvPolynomial.X (Sum.inr (0, Sum.inr 0)) -
      MvPolynomial.C (q 0) * MvPolynomial.X (Sum.inr (0, Sum.inl 1)) *
        MvPolynomial.X (Sum.inr (0, Sum.inr 1)) := by
    simp [Fin.sum_univ_two, quadExtDivAlg, tubalHeadQuadEquiv, sub_eq_add_neg, mul_assoc]
  have h1 : MvPolynomial.rename (tubalHeadQuadEquiv c)
      (MvPolynomial.rename Sum.inl (∑ a : Fin 2, ∑ b : Fin 2,
        MvPolynomial.C ((quadExtDivAlg (p 0) (q 0) hirr).c a b 1) *
          MvPolynomial.X (Sum.inl a) * MvPolynomial.X (Sum.inr b))) =
      MvPolynomial.X (Sum.inr (0, Sum.inl 0)) * MvPolynomial.X (Sum.inr (0, Sum.inr 1)) +
      MvPolynomial.X (Sum.inr (0, Sum.inl 1)) * MvPolynomial.X (Sum.inr (0, Sum.inr 0)) +
      MvPolynomial.C (p 0) * MvPolynomial.X (Sum.inr (0, Sum.inl 1)) *
        MvPolynomial.X (Sum.inr (0, Sum.inr 1)) := by
    simp [Fin.sum_univ_two, quadExtDivAlg, tubalHeadQuadEquiv, add_assoc, mul_assoc]
  refine congrArg₂ List.cons h0.symm (congrArg₂ List.cons h1.symm ?_)
  refine List.map_congr_left fun g _ => ?_
  simp only [Function.comp_def, MvPolynomial.rename_rename]
  refine congrArg (fun φ => MvPolynomial.rename φ g) ?_
  ext v
  rcases v with ⟨x | x⟩ | ⟨κ, z⟩
  · exact Fin.elim0 x
  · exact Fin.elim0 x
  · rfl

private lemma tubal_lb_aux {F : Type*} [Field F] :
    ∀ (r c : ℕ) (p q : Fin c → F),
      (∀ κ a b, a^2 - p κ * a * b + q κ * b^2 = 0 → a = 0 ∧ b = 0) →
      ∀ (C : ArithCircuit F ((Fin r ⊕ Fin r) ⊕ (Fin c × (Fin 2 ⊕ Fin 2)))),
        C.computes (tubalPolys F r c p q) → r + 3 * c ≤ C.productCount := by
  intro r
  induction r with
  | zero =>
    intro c
    induction c with
    | zero => intro _ _ _ _ _; simp
    | succ c ih =>
      intro p q hirr C hcomp
      have hirr0 := hirr 0
      let e := tubalHeadQuadEquiv c
      let C_pre := C.renameVars e.symm
      have hcomp_pre : C_pre.computes (divAlgDirectSum (quadExtDivAlg (p 0) (q 0) hirr0)
          (tubalPolys F 0 c (p ∘ Fin.succ) (q ∘ Fin.succ))) :=
        computes_of_rename_equiv C e (tubalPolys_succ_right c p q hirr0) hcomp
      obtain ⟨C', hC'c, hC'p⟩ := divAlg_direct_sum_unbounded_fanin_lb F 2 le_rfl
        (quadExtDivAlg (p 0) (q 0) hirr0) _ _ C_pre hcomp_pre
      have hih := ih (p ∘ Fin.succ) (q ∘ Fin.succ) (fun κ => hirr κ.succ) C' hC'c
      have hpc : C_pre.productCount = C.productCount := C.renameVars_productCount e.symm
      omega
  | succ r ih =>
    intro c p q hirr C hcomp
    let e := tubalHeadFieldEquiv r c
    let C_pre := C.renameVars e.symm
    have hcomp_pre : C_pre.computes (divAlgDirectSum (fieldDivAlg F) (tubalPolys F r c p q)) :=
      computes_of_rename_equiv C e (tubalPolys_succ_left r c p q) hcomp
    obtain ⟨C', hC'c, hC'p⟩ := field_direct_sum_unbounded_fanin_lb F (fieldDivAlg F)
      _ _ C_pre hcomp_pre
    have hih := ih c p q hirr C' hC'c
    have hpc : C_pre.productCount = C.productCount := C.renameVars_productCount e.symm
    omega

private lemma tubal_ub_aux {F : Type*} [Field F] :
    ∀ (r c : ℕ) (p q : Fin c → F),
      ∃ C : ArithCircuit F ((Fin r ⊕ Fin r) ⊕ (Fin c × (Fin 2 ⊕ Fin 2))),
        C.computes (tubalPolys F r c p q) ∧ C.productCount = r + 3 * c := by
  intro r c p q
  let V := ((Fin r ⊕ Fin r) ⊕ (Fin c × (Fin 2 ⊕ Fin 2)))
  let q_fn : Fin (r + 3 * c) → MvPolynomial V F := fun idx =>
    if h : idx.val < r then
      MvPolynomial.X (Sum.inl (Sum.inl ⟨idx.val, h⟩)) *
        MvPolynomial.X (Sum.inl (Sum.inr ⟨idx.val, h⟩))
    else
      let rem := idx.val - r
      let κ : Fin c := ⟨rem / 3, by omega⟩
      let a0 := MvPolynomial.X (R := F) (Sum.inr (κ, Sum.inl 0))
      let a1 := MvPolynomial.X (R := F) (Sum.inr (κ, Sum.inl 1))
      let b0 := MvPolynomial.X (R := F) (Sum.inr (κ, Sum.inr 0))
      let b1 := MvPolynomial.X (R := F) (Sum.inr (κ, Sum.inr 1))
      match rem % 3 with
      | 0 => a0 * b0
      | 1 => a1 * b1
      | _ => (a0 + a1) * (b0 + b1)
  let fac_fn : Fin (r + 3 * c) → List (MvPolynomial V F) := fun idx =>
    if h : idx.val < r then
      [MvPolynomial.X (Sum.inl (Sum.inl ⟨idx.val, h⟩)),
       MvPolynomial.X (Sum.inl (Sum.inr ⟨idx.val, h⟩))]
    else
      let rem := idx.val - r
      let κ : Fin c := ⟨rem / 3, by omega⟩
      let a0 := MvPolynomial.X (R := F) (Sum.inr (κ, Sum.inl 0))
      let a1 := MvPolynomial.X (R := F) (Sum.inr (κ, Sum.inl 1))
      let b0 := MvPolynomial.X (R := F) (Sum.inr (κ, Sum.inr 0))
      let b1 := MvPolynomial.X (R := F) (Sum.inr (κ, Sum.inr 1))
      match rem % 3 with
      | 0 => [a0, b0]
      | 1 => [a1, b1]
      | _ => [a0 + a1, b0 + b1]
  let S : CircuitSeq F V (r + 3 * c) :=
    { q := q_fn
      factors := fac_fn
      q_eq := fun idx => by
        dsimp only [q_fn, fac_fn]
        split_ifs
        · simp
        · have hm : (idx.val - r) % 3 = 0 ∨ (idx.val - r) % 3 = 1 ∨ (idx.val - r) % 3 = 2 := by omega
          rcases hm with hm | hm | hm <;> simp [hm]
      factors_mem := fun idx u hu => by
        dsimp only [fac_fn] at hu
        split_ifs at hu with h
        · simp only [List.mem_cons] at hu
          rcases hu with rfl | rfl | hnil
          · exact Submodule.span_mono Set.subset_union_left (X_mem_span_affineSet _)
          · exact Submodule.span_mono Set.subset_union_left (X_mem_span_affineSet _)
          · cases hnil
        · split at hu <;>
          · simp only [List.mem_cons] at hu
            rcases hu with rfl | rfl | hnil
            · first
              | exact Submodule.span_mono Set.subset_union_left (X_mem_span_affineSet _)
              | exact Submodule.span_mono Set.subset_union_left (Submodule.add_mem _ (X_mem_span_affineSet _) (X_mem_span_affineSet _))
            · first
              | exact Submodule.span_mono Set.subset_union_left (X_mem_span_affineSet _)
              | exact Submodule.span_mono Set.subset_union_left (Submodule.add_mem _ (X_mem_span_affineSet _) (X_mem_span_affineSet _))
            · cases hnil }
  have hS_comp : S.computes (tubalPolys F r c p q) := by
    have h_all : ∀ f ∈ tubalPolys F r c p q,
        (∃ i : Fin r, f = MvPolynomial.X (Sum.inl (Sum.inl i)) * MvPolynomial.X (Sum.inl (Sum.inr i))) ∨
        (∃ κ : Fin c,
          let a0 := MvPolynomial.X (R := F) (Sum.inr (κ, Sum.inl 0))
          let a1 := MvPolynomial.X (R := F) (Sum.inr (κ, Sum.inl 1))
          let b0 := MvPolynomial.X (R := F) (Sum.inr (κ, Sum.inr 0))
          let b1 := MvPolynomial.X (R := F) (Sum.inr (κ, Sum.inr 1))
          f = a0 * b0 - MvPolynomial.C (q κ) * a1 * b1 ∨
          f = a0 * b1 + a1 * b0 + MvPolynomial.C (p κ) * a1 * b1) := by
      clear S q_fn fac_fn
      induction r with
      | zero =>
        induction c with
        | zero => intro f hf; simp [tubalPolys] at hf
        | succ c ihc =>
          intro f hf
          simp only [tubalPolys, List.mem_cons, List.mem_map] at hf
          rcases hf with rfl | rfl | ⟨g, hg, rfl⟩
          · exact Or.inr ⟨0, Or.inl rfl⟩
          · exact Or.inr ⟨0, Or.inr rfl⟩
          · rcases ihc (p ∘ Fin.succ) (q ∘ Fin.succ) g hg with ⟨i, _⟩ | ⟨κ, hκ⟩
            · exact Fin.elim0 i
            · refine Or.inr ⟨κ.succ, ?_⟩
              rcases hκ with rfl | rfl
              · left; simp [map_sub, map_mul, MvPolynomial.rename_X]
              · right; simp [map_add, map_mul, MvPolynomial.rename_X]
      | succ r ihr =>
        intro f hf
        simp only [tubalPolys, List.mem_cons, List.mem_map] at hf
        rcases hf with rfl | ⟨g, hg, rfl⟩
        · exact Or.inl ⟨0, rfl⟩
        · rcases ihr g hg with ⟨i, rfl⟩ | ⟨κ, hκ⟩
          · exact Or.inl ⟨i.succ, by simp [map_mul, MvPolynomial.rename_X]⟩
          · refine Or.inr ⟨κ, ?_⟩
            rcases hκ with rfl | rfl
            · left; simp [map_sub, map_mul, MvPolynomial.rename_X]
            · right; simp [map_add, map_mul, MvPolynomial.rename_X]
    intro f hf
    rcases h_all f hf with ⟨i, rfl⟩ | ⟨κ, hκ⟩
    · let idx : Fin (r + 3 * c) := ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩
      have hq_idx : S.q idx = MvPolynomial.X (Sum.inl (Sum.inl i)) * MvPolynomial.X (Sum.inl (Sum.inr i)) := by
        simp [S, q_fn, idx, i.isLt]
      rw [← hq_idx]
      exact Submodule.subset_span (Or.inr ⟨idx, rfl⟩)
    · let i0 : Fin (r + 3 * c) := ⟨r + 3 * κ.val, by omega⟩
      let i1 : Fin (r + 3 * c) := ⟨r + 3 * κ.val + 1, by omega⟩
      let i2 : Fin (r + 3 * c) := ⟨r + 3 * κ.val + 2, by omega⟩
      have hi0 : S.q i0 = MvPolynomial.X (Sum.inr (κ, Sum.inl 0)) * MvPolynomial.X (Sum.inr (κ, Sum.inr 0)) := by
        have hnot : ¬ (i0.val < r) := by dsimp [i0]; omega
        have hdiv : (i0.val - r) / 3 = κ.val := by dsimp [i0]; omega
        have hmod : (i0.val - r) % 3 = 0 := by dsimp [i0]; omega
        simp [S, q_fn, hnot, hdiv, hmod, Fin.eta]
      have hi1 : S.q i1 = MvPolynomial.X (Sum.inr (κ, Sum.inl 1)) * MvPolynomial.X (Sum.inr (κ, Sum.inr 1)) := by
        have hnot : ¬ (i1.val < r) := by dsimp [i1]; omega
        have hdiv : (i1.val - r) / 3 = κ.val := by dsimp [i1]; omega
        have hmod : (i1.val - r) % 3 = 1 := by dsimp [i1]; omega
        simp [S, q_fn, hnot, hdiv, hmod, Fin.eta]
      have hi2 : S.q i2 = (MvPolynomial.X (Sum.inr (κ, Sum.inl 0)) + MvPolynomial.X (Sum.inr (κ, Sum.inl 1))) *
          (MvPolynomial.X (Sum.inr (κ, Sum.inr 0)) + MvPolynomial.X (Sum.inr (κ, Sum.inr 1))) := by
        have hnot : ¬ (i2.val < r) := by dsimp [i2]; omega
        have hdiv : (i2.val - r) / 3 = κ.val := by dsimp [i2]; omega
        have hmod : (i2.val - r) % 3 = 2 := by dsimp [i2]; omega
        simp [S, q_fn, hnot, hdiv, hmod, Fin.eta]
      have hq0 : S.q i0 ∈ Submodule.span F (affineSet F V ∪ Set.range S.q) :=
        Submodule.subset_span (Or.inr ⟨i0, rfl⟩)
      have hq1 : S.q i1 ∈ Submodule.span F (affineSet F V ∪ Set.range S.q) :=
        Submodule.subset_span (Or.inr ⟨i1, rfl⟩)
      have hq2 : S.q i2 ∈ Submodule.span F (affineSet F V ∪ Set.range S.q) :=
        Submodule.subset_span (Or.inr ⟨i2, rfl⟩)
      rcases hκ with rfl | rfl
      · have hkar : MvPolynomial.X (Sum.inr (κ, Sum.inl 0)) * MvPolynomial.X (Sum.inr (κ, Sum.inr 0)) -
            MvPolynomial.C (q κ) * MvPolynomial.X (Sum.inr (κ, Sum.inl 1)) *
              MvPolynomial.X (Sum.inr (κ, Sum.inr 1)) = S.q i0 - q κ • S.q i1 := by
          rw [hi0, hi1, Algebra.smul_def, MvPolynomial.algebraMap_eq]; ring
        rw [hkar]
        exact Submodule.sub_mem _ hq0 (Submodule.smul_mem _ _ hq1)
      · have hkar : MvPolynomial.X (Sum.inr (κ, Sum.inl 0)) * MvPolynomial.X (Sum.inr (κ, Sum.inr 1)) +
            MvPolynomial.X (Sum.inr (κ, Sum.inl 1)) * MvPolynomial.X (Sum.inr (κ, Sum.inr 0)) +
            MvPolynomial.C (p κ) * MvPolynomial.X (Sum.inr (κ, Sum.inl 1)) *
              MvPolynomial.X (Sum.inr (κ, Sum.inr 1)) =
            S.q i2 - S.q i0 + (p κ - 1) • S.q i1 := by
          rw [hi0, hi1, hi2, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_sub, map_one]
          ring
        rw [hkar]
        exact Submodule.add_mem _ (Submodule.sub_mem _ hq2 hq0) (Submodule.smul_mem _ _ hq1)
  obtain ⟨C, hCp, hCc⟩ := S.toArithCircuit (tubalPolys F r c p q) hS_comp
  exact ⟨C, hCc, hCp⟩

/-- **Main Theorem 3:** Exact `C_∞(F^r × ∏_κ F[τ]/(τ² - p_κ τ + q_κ)) = r + 3c` over EVERY field `F`
    (valid in ALL characteristics, including `𝔽_2`). -/
theorem quad_ext_tubal_ring_exact :
    ∀ (F : Type*) [Field F] (r c : ℕ) (p q : Fin c → F),
      (∀ κ a b, a^2 - p κ * a * b + q κ * b^2 = 0 → a = 0 ∧ b = 0) →
      (∀ C : ArithCircuit F ((Fin r ⊕ Fin r) ⊕ (Fin c × (Fin 2 ⊕ Fin 2))),
        C.computes (tubalPolys F r c p q) → r + 3 * c ≤ C.productCount) ∧
      (∃ C : ArithCircuit F ((Fin r ⊕ Fin r) ⊕ (Fin c × (Fin 2 ⊕ Fin 2))),
        C.computes (tubalPolys F r c p q) ∧ C.productCount = r + 3 * c) :=
  fun _ _ r c p q hirr => ⟨tubal_lb_aux r c p q hirr, tubal_ub_aux r c p q⟩

/-- **Main Theorem 4a:** Real tubal ring `ℝ^r × ∏_κ ℝ[τ]/(τ² - p_κ τ + q_κ)` with `(p_κ)² < 4 q_κ`
    has exact unbounded fan-in complexity `r + 3c`. -/
theorem real_tubal_ring_exact :
    ∀ (r c : ℕ) (p q : Fin c → ℝ),
      (∀ κ, (p κ)^2 < 4 * q κ) →
      (∀ C : ArithCircuit ℝ ((Fin r ⊕ Fin r) ⊕ (Fin c × (Fin 2 ⊕ Fin 2))),
        C.computes (tubalPolys ℝ r c p q) → r + 3 * c ≤ C.productCount) ∧
      (∃ C : ArithCircuit ℝ ((Fin r ⊕ Fin r) ⊕ (Fin c × (Fin 2 ⊕ Fin 2))),
        C.computes (tubalPolys ℝ r c p q) ∧ C.productCount = r + 3 * c) := by
  intro r c p q hdisc
  refine quad_ext_tubal_ring_exact ℝ r c p q ?_
  intro κ a b h
  have h1 : (2 * a - p κ * b)^2 + (4 * q κ - (p κ)^2) * b^2 = 0 := by
    calc (2 * a - p κ * b)^2 + (4 * q κ - (p κ)^2) * b^2
        = 4 * (a^2 - p κ * a * b + q κ * b^2) := by ring
      _ = 0 := by rw [h]; ring
  have hsq1 : 0 ≤ (2 * a - p κ * b)^2 := sq_nonneg _
  have hsq2 : 0 ≤ b^2 := sq_nonneg _
  have hpos : 0 < 4 * q κ - (p κ)^2 := sub_pos.mpr (hdisc κ)
  have hprod0 : (4 * q κ - (p κ)^2) * b^2 = 0 := by
    linarith [mul_nonneg hpos.le hsq2]
  have hb0 : b = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hprod0).resolve_left hpos.ne')
  have h2a0 : (2 * a - p κ * b)^2 = 0 := by
    linarith [mul_nonneg hpos.le hsq2]
  have hlin : 2 * a - p κ * b = 0 := sq_eq_zero_iff.mp h2a0
  rw [hb0, mul_zero, sub_zero] at hlin
  have ha0 : a = 0 := by linarith
  exact ⟨ha0, hb0⟩

/-- **Main Theorem 4b:** Resolution of `arXiv:2611.23622v1` §3 Open Problem: `C_∞(ℂ^c) = 3c` for ALL `c`. -/
theorem complex_powers_exact :
    ∀ c : ℕ,
      (∀ C : ArithCircuit ℝ ((Fin 0 ⊕ Fin 0) ⊕ (Fin c × (Fin 2 ⊕ Fin 2))),
        C.computes (tubalPolys ℝ 0 c (fun _ => 0) (fun _ => 1)) → 3 * c ≤ C.productCount) ∧
      (∃ C : ArithCircuit ℝ ((Fin 0 ⊕ Fin 0) ⊕ (Fin c × (Fin 2 ⊕ Fin 2))),
        C.computes (tubalPolys ℝ 0 c (fun _ => 0) (fun _ => 1)) ∧ C.productCount = 3 * c) := by
  intro c
  have h := real_tubal_ring_exact 0 c (fun _ => 0) (fun _ => 1) (fun _ => by norm_num)
  simp only [Nat.zero_add] at h
  exact h

/-- **Main Theorem 4c:** Exact complexity `C_∞(ℂ^3) = 9` over `ℝ`. -/
theorem complex_cube_exact :
    (∀ C : ArithCircuit ℝ ((Fin 0 ⊕ Fin 0) ⊕ (Fin 3 × (Fin 2 ⊕ Fin 2))),
      C.computes (tubalPolys ℝ 0 3 (fun _ => 0) (fun _ => 1)) → 9 ≤ C.productCount) ∧
    (∃ C : ArithCircuit ℝ ((Fin 0 ⊕ Fin 0) ⊕ (Fin 3 × (Fin 2 ⊕ Fin 2))),
      C.computes (tubalPolys ℝ 0 3 (fun _ => 0) (fun _ => 1)) ∧ C.productCount = 9) := by
  have h := complex_powers_exact 3
  simp only [Nat.reduceMul] at h
  exact h

private lemma fin4_val_0 : (0 : Fin 4).val = 0 := rfl
private lemma fin4_val_1 : (1 : Fin 4).val = 1 := rfl
private lemma fin4_val_2 : (2 : Fin 4).val = 2 := rfl
private lemma fin4_val_3 : (3 : Fin 4).val = 3 := rfl

/-- Explicit Hamilton quaternion division algebra `ℍ` over `ℝ`. -/
noncomputable def quaternionDivAlg : FinDivAlg ℝ 4 where
  c a b s := match a.val, b.val, s.val with
    | 0, 0, 0 => 1 | 1, 1, 0 => -1 | 2, 2, 0 => -1 | 3, 3, 0 => -1
    | 0, 1, 1 => 1 | 1, 0, 1 => 1  | 2, 3, 1 => 1  | 3, 2, 1 => -1
    | 0, 2, 2 => 1 | 1, 3, 2 => -1 | 2, 0, 2 => 1  | 3, 1, 2 => 1
    | 0, 3, 3 => 1 | 1, 2, 3 => 1  | 2, 1, 3 => -1 | 3, 0, 3 => 1
    | _, _, _ => 0
  no_zero_divisors := by
    intro x y h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    simp only [Fin.sum_univ_four, fin4_val_0, fin4_val_1, fin4_val_2, fin4_val_3] at h0 h1 h2 h3
    have hnorm : (x 0^2 + x 1^2 + x 2^2 + x 3^2) * (y 0^2 + y 1^2 + y 2^2 + y 3^2) =
        (x 0 * y 0 - x 1 * y 1 - x 2 * y 2 - x 3 * y 3)^2 +
        (x 0 * y 1 + x 1 * y 0 + x 2 * y 3 - x 3 * y 2)^2 +
        (x 0 * y 2 - x 1 * y 3 + x 2 * y 0 + x 3 * y 1)^2 +
        (x 0 * y 3 + x 1 * y 2 - x 2 * y 1 + x 3 * y 0)^2 := by ring
    have hsum0 : (x 0 * y 0 - x 1 * y 1 - x 2 * y 2 - x 3 * y 3)^2 +
        (x 0 * y 1 + x 1 * y 0 + x 2 * y 3 - x 3 * y 2)^2 +
        (x 0 * y 2 - x 1 * y 3 + x 2 * y 0 + x 3 * y 1)^2 +
        (x 0 * y 3 + x 1 * y 2 - x 2 * y 1 + x 3 * y 0)^2 = 0 := by
      have hz0 : x 0 * y 0 - x 1 * y 1 - x 2 * y 2 - x 3 * y 3 = 0 := by rw [← h0]; ring
      have hz1 : x 0 * y 1 + x 1 * y 0 + x 2 * y 3 - x 3 * y 2 = 0 := by rw [← h1]; ring
      have hz2 : x 0 * y 2 - x 1 * y 3 + x 2 * y 0 + x 3 * y 1 = 0 := by rw [← h2]; ring
      have hz3 : x 0 * y 3 + x 1 * y 2 - x 2 * y 1 + x 3 * y 0 = 0 := by rw [← h3]; ring
      rw [hz0, hz1, hz2, hz3]; ring
    rw [hsum0] at hnorm
    rcases mul_eq_zero.mp hnorm with hx | hy
    · have hx0 : x 0 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)])
      have hx1 : x 1 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)])
      have hx2 : x 2 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)])
      have hx3 : x 3 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)])
      left; ext i; fin_cases i <;> assumption
    · have hy0 : y 0 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3)])
      have hy1 : y 1 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3)])
      have hy2 : y 2 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3)])
      have hy3 : y 3 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3)])
      right; ext i; fin_cases i <;> assumption

/-- Cayley-Dickson quaternion & octonion helpers on `Fin 4 → ℝ` and `Fin 8 → ℝ`. -/
private noncomputable def qmul (a b : Fin 4 → ℝ) : Fin 4 → ℝ := quaternionDivAlg.mul a b
private noncomputable def qconj (a : Fin 4 → ℝ) : Fin 4 → ℝ := fun i => if i = 0 then a 0 else -a i
private noncomputable def qdot (a b : Fin 4 → ℝ) : ℝ :=
  a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3
private noncomputable def qnorm (a : Fin 4 → ℝ) : ℝ := qdot a a

private lemma qmul_0 (a b : Fin 4 → ℝ) :
    qmul a b 0 = a 0 * b 0 - a 1 * b 1 - a 2 * b 2 - a 3 * b 3 := by
  simp only [qmul, FinDivAlg.mul, quaternionDivAlg, Fin.sum_univ_four,
    fin4_val_0, fin4_val_1, fin4_val_2, fin4_val_3]
  ring

private lemma qmul_1 (a b : Fin 4 → ℝ) :
    qmul a b 1 = a 0 * b 1 + a 1 * b 0 + a 2 * b 3 - a 3 * b 2 := by
  simp only [qmul, FinDivAlg.mul, quaternionDivAlg, Fin.sum_univ_four,
    fin4_val_0, fin4_val_1, fin4_val_2, fin4_val_3]
  ring

private lemma qmul_2 (a b : Fin 4 → ℝ) :
    qmul a b 2 = a 0 * b 2 - a 1 * b 3 + a 2 * b 0 + a 3 * b 1 := by
  simp only [qmul, FinDivAlg.mul, quaternionDivAlg, Fin.sum_univ_four,
    fin4_val_0, fin4_val_1, fin4_val_2, fin4_val_3]
  ring

private lemma qmul_3 (a b : Fin 4 → ℝ) :
    qmul a b 3 = a 0 * b 3 + a 1 * b 2 - a 2 * b 1 + a 3 * b 0 := by
  simp only [qmul, FinDivAlg.mul, quaternionDivAlg, Fin.sum_univ_four,
    fin4_val_0, fin4_val_1, fin4_val_2, fin4_val_3]
  ring

private lemma qconj_0 (a : Fin 4 → ℝ) : qconj a 0 = a 0 := by simp [qconj]
private lemma qconj_1 (a : Fin 4 → ℝ) : qconj a 1 = -a 1 := by simp [qconj]
private lemma qconj_2 (a : Fin 4 → ℝ) : qconj a 2 = -a 2 := by simp [qconj]
private lemma qconj_3 (a : Fin 4 → ℝ) : qconj a 3 = -a 3 := by simp [qconj]

private lemma qnorm_qconj (a : Fin 4 → ℝ) : qnorm (qconj a) = qnorm a := by
  simp only [qnorm, qdot, qconj_0, qconj_1, qconj_2, qconj_3]
  ring

private lemma qnorm_qmul (a b : Fin 4 → ℝ) : qnorm (qmul a b) = qnorm a * qnorm b := by
  simp only [qnorm, qdot, qmul_0, qmul_1, qmul_2, qmul_3]
  ring

private lemma qmul_assoc (a b c : Fin 4 → ℝ) : qmul (qmul a b) c = qmul a (qmul b c) := by
  ext s
  fin_cases s
  · simp only [Fin.zero_eta, Fin.isValue, qmul_0, qmul_1, qmul_2, qmul_3]; ring
  · simp only [Fin.mk_one, Fin.isValue, qmul_0, qmul_1, qmul_2, qmul_3]; ring
  · simp only [Fin.reduceFinMk, Fin.isValue, qmul_0, qmul_1, qmul_2, qmul_3]; ring
  · simp only [Fin.reduceFinMk, Fin.isValue, qmul_0, qmul_1, qmul_2, qmul_3]; ring

private lemma qdot_qmul_right (a b c : Fin 4 → ℝ) :
    qdot (qmul a b) c = qdot a (qmul c (qconj b)) := by
  simp only [qdot, qmul_0, qmul_1, qmul_2, qmul_3, qconj_0, qconj_1, qconj_2, qconj_3]
  ring

private lemma qdot_qmul_left (a b c : Fin 4 → ℝ) :
    qdot (qmul a b) c = qdot b (qmul (qconj a) c) := by
  simp only [qdot, qmul_0, qmul_1, qmul_2, qmul_3, qconj_0, qconj_1, qconj_2, qconj_3]
  ring

private lemma qnorm_sub (u v : Fin 4 → ℝ) :
    qnorm (fun i => u i - v i) = qnorm u + qnorm v - 2 * qdot u v := by
  simp only [qnorm, qdot]; ring

private lemma qnorm_add (u v : Fin 4 → ℝ) :
    qnorm (fun i => u i + v i) = qnorm u + qnorm v + 2 * qdot u v := by
  simp only [qnorm, qdot]; ring

private lemma cd_cross_cancel (a b c d : Fin 4 → ℝ) :
    qdot (qmul a c) (qmul (qconj d) b) = qdot (qmul d a) (qmul b (qconj c)) := by
  rw [qdot_qmul_right, qdot_qmul_left, qmul_assoc]

private def lo4 (x : Fin 8 → ℝ) : Fin 4 → ℝ := fun i => x ⟨i.val, by omega⟩
private def hi4 (x : Fin 8 → ℝ) : Fin 4 → ℝ := fun i => x ⟨i.val + 4, by omega⟩

private lemma lo4_apply (x : Fin 8 → ℝ) :
    lo4 x 0 = x 0 ∧ lo4 x 1 = x 1 ∧ lo4 x 2 = x 2 ∧ lo4 x 3 = x 3 := ⟨rfl, rfl, rfl, rfl⟩

private lemma hi4_apply (x : Fin 8 → ℝ) :
    hi4 x 0 = x 4 ∧ hi4 x 1 = x 5 ∧ hi4 x 2 = x 6 ∧ hi4 x 3 = x 7 := ⟨rfl, rfl, rfl, rfl⟩

private lemma lo4_zero : lo4 0 = 0 := rfl
private lemma hi4_zero : hi4 0 = 0 := rfl
private lemma lo4_add (x₁ x₂ : Fin 8 → ℝ) : lo4 (x₁ + x₂) = lo4 x₁ + lo4 x₂ := rfl
private lemma hi4_add (x₁ x₂ : Fin 8 → ℝ) : hi4 (x₁ + x₂) = hi4 x₁ + hi4 x₂ := rfl
private lemma lo4_smul (r : ℝ) (x : Fin 8 → ℝ) : lo4 (r • x) = r • lo4 x := rfl
private lemma hi4_smul (r : ℝ) (x : Fin 8 → ℝ) : hi4 (r • x) = r • hi4 x := rfl

private lemma finDivAlg_mul_zero_left {F : Type*} [Field F] {d : ℕ} (D : FinDivAlg F d)
    (v : Fin d → F) : D.mul 0 v = 0 := by
  ext s; simp [FinDivAlg.mul]

private lemma finDivAlg_mul_zero_right {F : Type*} [Field F] {d : ℕ} (D : FinDivAlg F d)
    (u : Fin d → F) : D.mul u 0 = 0 := by
  ext s; simp [FinDivAlg.mul]

private lemma finDivAlg_mul_add_left {F : Type*} [Field F] {d : ℕ} (D : FinDivAlg F d)
    (u₁ u₂ v : Fin d → F) : D.mul (u₁ + u₂) v = D.mul u₁ v + D.mul u₂ v := by
  ext s
  simp only [FinDivAlg.mul, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

private lemma finDivAlg_mul_add_right {F : Type*} [Field F] {d : ℕ} (D : FinDivAlg F d)
    (u v₁ v₂ : Fin d → F) : D.mul u (v₁ + v₂) = D.mul u v₁ + D.mul u v₂ := by
  ext s
  simp only [FinDivAlg.mul, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma finDivAlg_mul_smul_left {F : Type*} [Field F] {d : ℕ} (D : FinDivAlg F d)
    (r : F) (u v : Fin d → F) : D.mul (r • u) v = r • D.mul u v := by
  ext s
  simp only [FinDivAlg.mul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

private lemma finDivAlg_mul_smul_right {F : Type*} [Field F] {d : ℕ} (D : FinDivAlg F d)
    (u : Fin d → F) (r : F) (v : Fin d → F) : D.mul u (r • v) = r • D.mul u v := by
  ext s
  simp only [FinDivAlg.mul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

private lemma qconj_zero : qconj 0 = 0 := by
  ext i; simp only [qconj, Pi.zero_apply]; split_ifs <;> simp

private lemma qconj_add (u v : Fin 4 → ℝ) : qconj (u + v) = qconj u + qconj v := by
  ext i; simp only [qconj, Pi.add_apply]; split_ifs <;> ring

private lemma qconj_smul (r : ℝ) (u : Fin 4 → ℝ) : qconj (r • u) = r • qconj u := by
  ext i; simp only [qconj, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

private noncomputable def octMulVec (x y : Fin 8 → ℝ) : Fin 8 → ℝ :=
  let hi := fun i => qmul (lo4 x) (lo4 y) i - qmul (qconj (hi4 y)) (hi4 x) i
  let lo := fun i => qmul (hi4 y) (lo4 x) i + qmul (hi4 x) (qconj (lo4 y)) i
  fun s => if hs : s.val < 4 then hi ⟨s.val, hs⟩ else lo ⟨s.val - 4, by omega⟩

private lemma octMulVec_zero_left (y : Fin 8 → ℝ) : octMulVec 0 y = 0 := by
  ext s
  simp only [octMulVec, lo4_zero, hi4_zero, qmul, finDivAlg_mul_zero_left,
    finDivAlg_mul_zero_right, Pi.zero_apply, sub_zero, add_zero]
  split_ifs <;> rfl

private lemma octMulVec_zero_right (x : Fin 8 → ℝ) : octMulVec x 0 = 0 := by
  ext s
  simp only [octMulVec, lo4_zero, hi4_zero, qconj_zero, qmul, finDivAlg_mul_zero_left,
    finDivAlg_mul_zero_right, Pi.zero_apply, sub_zero, add_zero]
  split_ifs <;> rfl

private lemma octMulVec_add_left (x₁ x₂ y : Fin 8 → ℝ) :
    octMulVec (x₁ + x₂) y = octMulVec x₁ y + octMulVec x₂ y := by
  ext s
  dsimp only [octMulVec, Pi.add_apply]
  split_ifs
  · simp only [lo4_add, hi4_add, qmul, finDivAlg_mul_add_left, finDivAlg_mul_add_right,
      Pi.add_apply]
    ring
  · simp only [lo4_add, hi4_add, qmul, finDivAlg_mul_add_right, finDivAlg_mul_add_left,
      Pi.add_apply]
    ring

private lemma octMulVec_add_right (x y₁ y₂ : Fin 8 → ℝ) :
    octMulVec x (y₁ + y₂) = octMulVec x y₁ + octMulVec x y₂ := by
  ext s
  dsimp only [octMulVec, Pi.add_apply]
  split_ifs
  · simp only [lo4_add, hi4_add, qconj_add, qmul, finDivAlg_mul_add_right,
      finDivAlg_mul_add_left, Pi.add_apply]
    ring
  · simp only [lo4_add, hi4_add, qconj_add, qmul, finDivAlg_mul_add_left,
      finDivAlg_mul_add_right, Pi.add_apply]
    ring

private lemma octMulVec_smul_left (r : ℝ) (x y : Fin 8 → ℝ) :
    octMulVec (r • x) y = r • octMulVec x y := by
  ext s
  dsimp only [octMulVec, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · simp only [lo4_smul, hi4_smul, qmul, finDivAlg_mul_smul_left, finDivAlg_mul_smul_right,
      Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [lo4_smul, hi4_smul, qmul, finDivAlg_mul_smul_right, finDivAlg_mul_smul_left,
      Pi.smul_apply, smul_eq_mul]
    ring

private lemma octMulVec_smul_right (x : Fin 8 → ℝ) (r : ℝ) (y : Fin 8 → ℝ) :
    octMulVec x (r • y) = r • octMulVec x y := by
  ext s
  dsimp only [octMulVec, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · simp only [lo4_smul, hi4_smul, qconj_smul, qmul, finDivAlg_mul_smul_right,
      finDivAlg_mul_smul_left, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [lo4_smul, hi4_smul, qconj_smul, qmul, finDivAlg_mul_smul_left,
      finDivAlg_mul_smul_right, Pi.smul_apply, smul_eq_mul]
    ring

private lemma octMulVec_sum_left {ι : Type*} (s : Finset ι) (f : ι → Fin 8 → ℝ) (y : Fin 8 → ℝ) :
    octMulVec (∑ i ∈ s, f i) y = ∑ i ∈ s, octMulVec (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [octMulVec_zero_left]
  | @insert i s hi ih => simp [Finset.sum_insert hi, octMulVec_add_left, ih]

private lemma octMulVec_sum_right {ι : Type*} (s : Finset ι) (x : Fin 8 → ℝ) (f : ι → Fin 8 → ℝ) :
    octMulVec x (∑ i ∈ s, f i) = ∑ i ∈ s, octMulVec x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [octMulVec_zero_right]
  | @insert i s hi ih => simp [Finset.sum_insert hi, octMulVec_add_right, ih]

private lemma pi_eq_sum_single {n : ℕ} (x : Fin n → ℝ) :
    x = ∑ a : Fin n, x a • Pi.single a (1 : ℝ) := by
  ext s
  simp [Finset.sum_apply, Pi.single_apply]

private noncomputable def octNorm (x : Fin 8 → ℝ) : ℝ :=
  ∑ i : Fin 8, x i ^ 2

private lemma octNorm_eq_qnorm (x : Fin 8 → ℝ) :
    octNorm x = qnorm (lo4 x) + qnorm (hi4 x) := by
  simp only [octNorm, qnorm, qdot, Fin.sum_univ_eight, lo4_apply, hi4_apply]
  ring

private lemma octNorm_octMulVec (x y : Fin 8 → ℝ) :
    octNorm (octMulVec x y) = octNorm x * octNorm y := by
  have hlo : lo4 (octMulVec x y) =
      fun i => qmul (lo4 x) (lo4 y) i - qmul (qconj (hi4 y)) (hi4 x) i := by
    ext i
    simp [lo4, octMulVec, i.isLt]
  have hhi : hi4 (octMulVec x y) =
      fun i => qmul (hi4 y) (lo4 x) i + qmul (hi4 x) (qconj (lo4 y)) i := by
    ext i
    have hnot : ¬ (i.val + 4 < 4) := by omega
    simp [hi4, octMulVec, hnot]
  rw [octNorm_eq_qnorm (octMulVec x y), hlo, hhi, qnorm_sub, qnorm_add,
    qnorm_qmul, qnorm_qmul, qnorm_qmul, qnorm_qmul, qnorm_qconj, qnorm_qconj,
    cd_cross_cancel, octNorm_eq_qnorm x, octNorm_eq_qnorm y]
  change (qnorm (lo4 x) * qnorm (lo4 y) + qnorm (hi4 y) * qnorm (hi4 x) -
        2 * qdot (qmul (hi4 y) (lo4 x)) (qmul (hi4 x) (qconj (lo4 y)))) +
      (qnorm (hi4 y) * qnorm (lo4 x) + qnorm (hi4 x) * qnorm (lo4 y) +
        2 * qdot (qmul (hi4 y) (lo4 x)) (qmul (hi4 x) (qconj (lo4 y)))) =
      (qnorm (lo4 x) + qnorm (hi4 x)) * (qnorm (lo4 y) + qnorm (hi4 y))
  ring

/-- Explicit octonion division algebra `𝕆` over `ℝ` (Degen's 8-square multiplicativity). -/
noncomputable def octonionDivAlg : FinDivAlg ℝ 8 where
  c a b s := octMulVec (Pi.single a 1) (Pi.single b 1) s
  no_zero_divisors := by
    intro x y h
    have hmul_eq : ∀ s : Fin 8,
        (∑ a : Fin 8, ∑ b : Fin 8, octMulVec (Pi.single a 1) (Pi.single b 1) s * x a * y b) =
        octMulVec x y s := by
      intro s
      conv_rhs => rw [pi_eq_sum_single x, pi_eq_sum_single y]
      rw [octMulVec_sum_left]
      simp only [octMulVec_sum_right, octMulVec_smul_left, octMulVec_smul_right,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    have hz : ∀ s : Fin 8, octMulVec x y s = 0 := fun s => (hmul_eq s).symm.trans (h s)
    have h8sq := octNorm_octMulVec x y
    have hnorm0 : octNorm (octMulVec x y) = 0 := by
      simp [octNorm, hz]
    rw [hnorm0] at h8sq
    rcases mul_eq_zero.mp h8sq.symm with hx | hy
    · left; ext i
      have hsq : x i ^ 2 = 0 := by
        have h1 : x i ^ 2 ≤ octNorm x :=
          Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        have h2 : 0 ≤ x i ^ 2 := sq_nonneg (x i)
        linarith
      exact sq_eq_zero_iff.mp hsq
    · right; ext i
      have hsq : y i ^ 2 = 0 := by
        have h1 : y i ^ 2 ≤ octNorm y :=
          Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        have h2 : 0 ≤ y i ^ 2 := sq_nonneg (y i)
        linarith
      exact sq_eq_zero_iff.mp hsq

/-- Iterated direct-sum polynomials for `n` copies of `D`. -/
noncomputable def iteratedDivAlgPolys {F : Type*} [Field F] {d : ℕ} (D : FinDivAlg F d) :
    (n : ℕ) → List (MvPolynomial (Fin n × (Fin d ⊕ Fin d)) F)
  | 0 => []
  | n + 1 =>
    let e : ((Fin d ⊕ Fin d) ⊕ (Fin n × (Fin d ⊕ Fin d))) → (Fin (n + 1) × (Fin d ⊕ Fin d)) :=
      fun v => match v with
        | .inl p => (0, p)
        | .inr (k, p) => (k.succ, p)
    (divAlgDirectSum D (iteratedDivAlgPolys D n)).map (MvPolynomial.rename e)

private def iteratedDivAlgEquiv (d n : ℕ) :
    ((Fin d ⊕ Fin d) ⊕ (Fin n × (Fin d ⊕ Fin d))) ≃ (Fin (n + 1) × (Fin d ⊕ Fin d)) where
  toFun v := match v with
    | .inl p => (0, p)
    | .inr (k, p) => (k.succ, p)
  invFun v := Fin.cases (.inl v.2) (fun k => .inr (k, v.2)) v.1
  left_inv v := by rcases v with p | ⟨k, p⟩ <;> simp
  right_inv v := by rcases v with ⟨k, p⟩; refine Fin.cases rfl (fun _ => rfl) k

private lemma iteratedDivAlg_lb {F : Type*} [Field F] {d : ℕ} (hd : 2 ≤ d)
    (D : FinDivAlg F d) :
    ∀ (n : ℕ) (C : ArithCircuit F (Fin n × (Fin d ⊕ Fin d))),
      C.computes (iteratedDivAlgPolys D n) → (d + 1) * n ≤ C.productCount := by
  intro n
  induction n with
  | zero => intro _ _; simp
  | succ n ih =>
    intro C hcomp
    let e := iteratedDivAlgEquiv d n
    let C_pre := C.renameVars e.symm
    have hcomp_pre : C_pre.computes (divAlgDirectSum D (iteratedDivAlgPolys D n)) :=
      computes_of_rename_equiv C e rfl hcomp
    obtain ⟨C', hC'c, hC'p⟩ := divAlg_direct_sum_unbounded_fanin_lb F d hd D _ _ C_pre hcomp_pre
    have hih := ih C' hC'c
    have hpc : C_pre.productCount = C.productCount := C.renameVars_productCount e.symm
    rw [Nat.mul_succ]
    omega

/-- **Main Theorem 5a:** Unbounded fan-in lower bound `5q` for `q` quaternion multiplications over `ℝ`. -/
theorem quaternions_unbounded_fanin_lb :
    ∀ (q : ℕ) (C : ArithCircuit ℝ (Fin q × (Fin 4 ⊕ Fin 4))),
      C.computes (iteratedDivAlgPolys quaternionDivAlg q) → 5 * q ≤ C.productCount :=
  fun q C hcomp => iteratedDivAlg_lb (by omega) quaternionDivAlg q C hcomp

/-- **Main Theorem 5b:** Unbounded fan-in lower bound `9s` for `s` octonion multiplications over `ℝ`. -/
theorem octonions_unbounded_fanin_lb :
    ∀ (s : ℕ) (C : ArithCircuit ℝ (Fin s × (Fin 8 ⊕ Fin 8))),
      C.computes (iteratedDivAlgPolys octonionDivAlg s) → 9 * s ≤ C.productCount :=
  fun s C hcomp => iteratedDivAlg_lb (by omega) octonionDivAlg s C hcomp

end TubalAndCayleyDickson

end MainDivAlgTheorems

end UnboundedFanIn
