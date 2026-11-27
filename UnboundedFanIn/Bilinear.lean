import UnboundedFanIn.Elimination

/-!
# Module 3: Bilinear `(1,1)`-Projection and Normal Form Contradiction

Establishes the Jacobian rank bound `d ≤ |E|` and block dichotomy (`divAlg_elim_subspace_properties`),
constant-shift forcing on the eliminated block, and the shifted `(1,1)`-bilinear rank-1 span
contradiction (`divAlg_normal_form_contradiction_left`, `divAlg_normal_form_contradiction`) closing
the critical branch `|A_d| = m - d` for every `FinDivAlg F d` (`2 ≤ d`).
-/

namespace UnboundedFanIn

open Matrix Submodule Module BigOperators

/-! ## Section 4: Bilinear `(1,1)`-Projection Induction & Closing `|A_d| = m - d` -/

section BilinearProjection

private noncomputable def setX₂Zero {F X₁ X₂ : Type*} [CommRing F] :
    MvPolynomial (X₁ ⊕ X₂) F →ₐ[F] MvPolynomial X₁ F :=
  MvPolynomial.aeval (fun v => match v with | Sum.inl x => MvPolynomial.X x | Sum.inr _ => 0)

private lemma setX₂Zero_rename_inl {F X₁ X₂ : Type*} [CommRing F]
    (p : MvPolynomial X₁ F) :
    setX₂Zero (X₂ := X₂) (MvPolynomial.rename Sum.inl p) = p := by
  dsimp only [setX₂Zero]
  rw [MvPolynomial.aeval_rename]
  exact MvPolynomial.aeval_X_left_apply p

private lemma setX₂Zero_eq_C_of_no_inl {F X₁ X₂ : Type*} [CommRing F]
    [DecidableEq X₁] [DecidableEq X₂] {g : MvPolynomial (X₁ ⊕ X₂) F}
    (hg : ∀ x : X₁, Sum.inl x ∉ g.vars) :
    setX₂Zero g = MvPolynomial.C (MvPolynomial.constantCoeff g) := by
  have hvars : ∀ w ∈ g.vars,
      (fun v : X₁ ⊕ X₂ => match v with | Sum.inl x => MvPolynomial.X x | Sum.inr _ => (0 : MvPolynomial X₁ F)) w = 0 := by
    intro w hw
    cases w with
    | inl x => exact absurd hw (hg x)
    | inr y => rfl
  dsimp only [setX₂Zero]
  rw [MvPolynomial.aeval_eq_constantCoeff_of_vars hvars, MvPolynomial.algebraMap_eq]

private lemma setX₂Zero_totalDegree_le_one_of_R {F X₁ X₂ : Type*} [CommRing F]
    [DecidableEq X₁] [DecidableEq X₂] (E : Finset X₁) {p : MvPolynomial (X₁ ⊕ X₂) F}
    (hp : p ∈ Submodule.span F (affineActive F E X₂ ∪ R_subring F X₁ X₂)) :
    (setX₂Zero p).totalDegree ≤ 1 := by
  have himg : ∀ g ∈ affineActive F E X₂ ∪ R_subring F X₁ X₂,
      (setX₂Zero g).totalDegree ≤ 1 := by
    intro g hg
    rcases hg with (rfl | ⟨v, _, rfl⟩) | hr
    · simp
    · cases v with
      | inl x =>
        rw [setX₂Zero, MvPolynomial.aeval_X]
        rcases subsingleton_or_nontrivial F with _ | _
        · simp [Subsingleton.elim (MvPolynomial.X x : MvPolynomial X₁ F) 0]
        · simp
      | inr y => simp [setX₂Zero]
    · rw [setX₂Zero_eq_C_of_no_inl hr]
      simp
  have hmap : setX₂Zero p ∈ Submodule.map (setX₂Zero (F := F) (X₁ := X₁) (X₂ := X₂)).toLinearMap
      (Submodule.span F (affineActive F E X₂ ∪ R_subring F X₁ X₂)) :=
    Submodule.mem_map_of_mem hp
  rw [Submodule.map_span] at hmap
  refine totalDegree_le_one_of_mem_span_affine_const ?_ hmap
  rintro y ⟨g, hg, rfl⟩
  exact himg g hg

private lemma divAlg_elim_subspace_properties_concrete {F X₂ : Type*} [Field F] [DecidableEq X₂]
    {d m : ℕ} (_hd : 1 ≤ d) (D : FinDivAlg F d)
    {S : CircuitSeq F ((Fin d ⊕ Fin d) ⊕ X₂) m}
    {target : List (MvPolynomial ((Fin d ⊕ Fin d) ⊕ X₂) F)}
    (htarg : ∀ p ∈ divAlgPolys D, MvPolynomial.rename Sum.inl p ∈ target)
    (res : ElimLoopResult F (Fin d ⊕ Fin d) X₂ S target)
    (hdone : ∀ k ∈ res.st.A, ∀ x : Fin d ⊕ Fin d, Sum.inl x ∉ (res.st.q_cur k).vars) :
    ∃ Φ : ((Fin d ⊕ Fin d) → F) →ₗ[F] (Fin d → F) × (Fin d → F),
      (∀ z : Fin d ⊕ Fin d → F, (∀ e ∈ res.st.E, z e = 0) → Φ z = 0 → z = 0) ∧
      (∀ z : Fin d ⊕ Fin d → F, D.mul (Φ z).1 (Φ z).2 = 0) ∧
      ((∀ w ∈ LinearMap.range Φ, w.1 = 0) →
        ∀ a : Fin d, Sum.inl a ∈ res.st.E) ∧
      ((∀ w ∈ LinearMap.range Φ, w.2 = 0) →
        ∀ b : Fin d, Sum.inr b ∈ res.st.E) ∧
      d ≤ res.st.E.card ∧
      (res.st.E.card = d →
        ((∀ p ∈ LinearMap.range Φ, p.1 = 0) ∧ res.st.E = Finset.image Sum.inl Finset.univ) ∨
        ((∀ p ∈ LinearMap.range Φ, p.2 = 0) ∧ res.st.E = Finset.image Sum.inr Finset.univ)) ∧
      (∀ a b : Fin d,
        (Φ (Pi.single (Sum.inr b) 1)).1 a =
          (setX₂Zero (res.σ (MvPolynomial.X (Sum.inl (Sum.inl a))))).coeff
            (Finsupp.single (Sum.inr b : Fin d ⊕ Fin d) 1)) ∧
      (∀ a b : Fin d,
        (Φ (Pi.single (Sum.inl b) 1)).2 a =
          (setX₂Zero (res.σ (MvPolynomial.X (Sum.inl (Sum.inr a))))).coeff
            (Finsupp.single (Sum.inl b : Fin d ⊕ Fin d) 1)) := by
  classical
  let p_v : (Fin d ⊕ Fin d) → MvPolynomial (Fin d ⊕ Fin d) F :=
    fun v => setX₂Zero (res.σ (MvPolynomial.X (Sum.inl v)))
  have hp_deg : ∀ v, (p_v v).totalDegree ≤ 1 := fun v =>
    setX₂Zero_totalDegree_le_one_of_R res.st.E (res.inl_mem_span v)
  let c_v : (Fin d ⊕ Fin d) → F := fun v => (p_v v).coeff 0
  let M_v : (Fin d ⊕ Fin d) → (Fin d ⊕ Fin d) → F :=
    fun v x => (p_v v).coeff (Finsupp.single x 1)
  have hp_decomp : ∀ v, p_v v = MvPolynomial.C (c_v v) +
      ∑ x : Fin d ⊕ Fin d, MvPolynomial.C (M_v v x) * MvPolynomial.X x :=
    fun v => eq_C_add_sum_X_of_totalDegree_le_one (hp_deg v)
  have hp_free : ∀ v ∉ res.st.E, p_v v = MvPolynomial.X v := by
    intro v hv
    simp [p_v, res.fixes_compl v hv, setX₂Zero]
  let Φ : ((Fin d ⊕ Fin d) → F) →ₗ[F] (Fin d → F) × (Fin d → F) :=
    { toFun := fun z =>
        (fun a => ∑ x : Fin d ⊕ Fin d, M_v (Sum.inl a) x * z x,
         fun b => ∑ x : Fin d ⊕ Fin d, M_v (Sum.inr b) x * z x)
      map_add' := fun z₁ z₂ => by
        ext a <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r z => by
        ext a <;>
        · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
            RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          ring }
  have hΦ_inj_on_U : ∀ z : Fin d ⊕ Fin d → F, (∀ e ∈ res.st.E, z e = 0) → Φ z = 0 → z = 0 := by
    intro z hzU hz0
    ext v
    by_cases hvE : v ∈ res.st.E
    · simpa using hzU v hvE
    · have hMv : ∀ x, M_v v x = if x = v then 1 else 0 := by
        intro x
        simp only [M_v, hp_free v hvE, MvPolynomial.coeff_X]
        by_cases hxv : x = v
        · subst hxv; simp
        · have hne : Finsupp.single v (1 : ℕ) ≠ Finsupp.single x 1 := by
            intro h
            have hx1 := congrArg (fun f => f x) h
            simp [Ne.symm hxv] at hx1
          rw [ite_eq_right hne, ite_eq_right hxv]
      have hcoord : ∑ x : Fin d ⊕ Fin d, M_v v x * z x = 0 := by
        cases v with
        | inl a => exact congrFun (congrArg Prod.fst hz0) a
        | inr b => exact congrFun (congrArg Prod.snd hz0) b
      simp_rw [hMv] at hcoord
      simpa using hcoord
  have hmul_zero : ∀ z : Fin d ⊕ Fin d → F, D.mul (Φ z).1 (Φ z).2 = 0 := by
    intro z
    ext s
    let p_s := ∑ a : Fin d, ∑ b : Fin d,
      MvPolynomial.C (D.c a b s) * MvPolynomial.X (Sum.inl a) * MvPolynomial.X (Sum.inr b)
    have hp_s_mem : p_s ∈ divAlgPolys D := by
      simp only [divAlgPolys, List.mem_ofFn]
      exact ⟨s, rfl⟩
    have hσ_mem := res.target_mem (MvPolynomial.rename Sum.inl p_s) (htarg p_s hp_s_mem)
    have hzero_span : setX₂Zero (res.σ (MvPolynomial.rename Sum.inl p_s)) ∈
        Submodule.span F (setX₂Zero '' (affineActive F res.st.E X₂ ∪ res.st.q_cur '' ↑res.st.A)) := by
      have hmap : setX₂Zero (res.σ (MvPolynomial.rename Sum.inl p_s)) ∈
          Submodule.map (setX₂Zero (F := F) (X₁ := Fin d ⊕ Fin d) (X₂ := X₂)).toLinearMap
            (Submodule.span F (affineActive F res.st.E X₂ ∪ res.st.q_cur '' ↑res.st.A)) :=
        Submodule.mem_map_of_mem hσ_mem
      rw [Submodule.map_span] at hmap
      exact hmap
    have hdeg1 : (setX₂Zero (res.σ (MvPolynomial.rename Sum.inl p_s))).totalDegree ≤ 1 := by
      refine totalDegree_le_one_of_mem_span_affine_const ?_ hzero_span
      rintro y ⟨g, hg, rfl⟩
      rcases hg with (rfl | ⟨v, _, rfl⟩) | ⟨k, hkA, rfl⟩
      · simp
      · cases v with
        | inl x => simp [setX₂Zero]
        | inr y => simp [setX₂Zero]
      · rw [setX₂Zero_eq_C_of_no_inl (hdone k hkA)]
        simp
    have hhom2_zero : MvPolynomial.homogeneousComponent 2
        (setX₂Zero (res.σ (MvPolynomial.rename Sum.inl p_s))) = 0 :=
      MvPolynomial.homogeneousComponent_eq_zero 2 _ (Nat.lt_succ_of_le hdeg1)
    have hexpand : setX₂Zero (res.σ (MvPolynomial.rename Sum.inl p_s)) =
        ∑ a : Fin d, ∑ b : Fin d,
          MvPolynomial.C (D.c a b s) * p_v (Sum.inl a) * p_v (Sum.inr b) := by
      simp only [p_s, map_sum, map_mul, MvPolynomial.rename_X, algHom_map_C]
      rfl
    let ℓ : (Fin d ⊕ Fin d) → MvPolynomial (Fin d ⊕ Fin d) F := fun v =>
      ∑ x : Fin d ⊕ Fin d, MvPolynomial.C (M_v v x) * MvPolynomial.X x
    have hℓ_hom : ∀ v, (ℓ v).IsHomogeneous 1 := fun v =>
      MvPolynomial.IsHomogeneous.sum _ _ 1 fun x _ => MvPolynomial.isHomogeneous_C_mul_X _ _
    have hhom_mul : ∀ a b, MvPolynomial.homogeneousComponent 2
        (MvPolynomial.C (D.c a b s) * p_v (Sum.inl a) * p_v (Sum.inr b)) =
        MvPolynomial.C (D.c a b s) * ℓ (Sum.inl a) * ℓ (Sum.inr b) := by
      intro a b
      rw [hp_decomp (Sum.inl a), hp_decomp (Sum.inr b)]
      change MvPolynomial.homogeneousComponent 2
        (MvPolynomial.C (D.c a b s) * (MvPolynomial.C (c_v (Sum.inl a)) + ℓ (Sum.inl a)) *
          (MvPolynomial.C (c_v (Sum.inr b)) + ℓ (Sum.inr b))) = _
      have hexp : MvPolynomial.C (D.c a b s) * (MvPolynomial.C (c_v (Sum.inl a)) + ℓ (Sum.inl a)) *
          (MvPolynomial.C (c_v (Sum.inr b)) + ℓ (Sum.inr b)) =
          MvPolynomial.C (D.c a b s * c_v (Sum.inl a) * c_v (Sum.inr b)) +
          (MvPolynomial.C (D.c a b s * c_v (Sum.inl a)) * ℓ (Sum.inr b) +
           MvPolynomial.C (D.c a b s * c_v (Sum.inr b)) * ℓ (Sum.inl a)) +
          MvPolynomial.C (D.c a b s) * ℓ (Sum.inl a) * ℓ (Sum.inr b) := by
        simp only [map_mul]
        ring
      rw [hexp, map_add, map_add, map_add]
      have h0 : MvPolynomial.homogeneousComponent 2
          (MvPolynomial.C (D.c a b s * c_v (Sum.inl a) * c_v (Sum.inr b)) :
            MvPolynomial (Fin d ⊕ Fin d) F) = 0 := by
        exact MvPolynomial.homogeneousComponent_eq_zero 2 _ (by rw [MvPolynomial.totalDegree_C]; omega)
      have h1a : MvPolynomial.homogeneousComponent 2
          (MvPolynomial.C (D.c a b s * c_v (Sum.inl a)) * ℓ (Sum.inr b)) = 0 := by
        rw [MvPolynomial.homogeneousComponent_of_mem (m := 2) (n := 1) ((hℓ_hom (Sum.inr b)).C_mul _)]
        simp
      have h1b : MvPolynomial.homogeneousComponent 2
          (MvPolynomial.C (D.c a b s * c_v (Sum.inr b)) * ℓ (Sum.inl a)) = 0 := by
        rw [MvPolynomial.homogeneousComponent_of_mem (m := 2) (n := 1) ((hℓ_hom (Sum.inl a)).C_mul _)]
        simp
      have h2 : MvPolynomial.homogeneousComponent 2
          (MvPolynomial.C (D.c a b s) * ℓ (Sum.inl a) * ℓ (Sum.inr b)) =
          MvPolynomial.C (D.c a b s) * ℓ (Sum.inl a) * ℓ (Sum.inr b) := by
        rw [mul_assoc]
        exact MvPolynomial.homogeneousComponent_eq_self
          (((hℓ_hom (Sum.inl a)).mul (hℓ_hom (Sum.inr b))).C_mul _)
      rw [h0, h1a, h1b, h2, zero_add, zero_add, zero_add]
    rw [hexpand, map_sum] at hhom2_zero
    simp_rw [map_sum, hhom_mul] at hhom2_zero
    have heval0 := congrArg (MvPolynomial.eval z) hhom2_zero
    simp only [MvPolynomial.eval_sum, MvPolynomial.eval_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X, map_zero, ℓ] at heval0
    simpa [FinDivAlg.mul, Φ] using heval0
  have hrange_zero : ∀ p ∈ LinearMap.range Φ, D.mul p.1 p.2 = 0 := by
    rintro p ⟨z, rfl⟩
    exact hmul_zero z
  let U : Submodule F ((Fin d ⊕ Fin d) → F) :=
    { carrier := {z | ∀ e ∈ res.st.E, z e = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun hz₁ hz₂ e he => by simp [hz₁ e he, hz₂ e he]
      smul_mem' := fun c z hz e he => by simp [hz e he] }
  have hinjU : Function.Injective (Φ.comp U.subtype) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨z, hzU⟩ hz0
    ext v
    exact congrFun (hΦ_inj_on_U z hzU hz0) v
  let eU : U ≃ₗ[F] ({x : Fin d ⊕ Fin d // x ∉ res.st.E} → F) :=
    { toFun := fun z x => z.1 x.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f => ⟨fun x => if hx : x ∈ res.st.E then 0 else f ⟨x, hx⟩,
        fun e he => dite_eq_left he⟩
      left_inv := fun ⟨z, hz⟩ => by
        ext x
        by_cases hx : x ∈ res.st.E
        · simp [hx, hz x hx]
        · simp [hx]
      right_inv := fun f => by
        ext ⟨x, hx⟩
        simp [hx] }
  have hfinU : Module.finrank F U = Fintype.card (Fin d ⊕ Fin d) - res.st.E.card := by
    rw [eU.finrank_eq, Module.finrank_pi]
    have hcard_compl : Fintype.card {x : Fin d ⊕ Fin d // x ∉ res.st.E} =
        (Finset.univ \ res.st.E).card := by
      refine Fintype.card_of_subtype (Finset.univ \ res.st.E) ?_
      intro x; simp
    rw [hcard_compl, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  have hU_le_range : Module.finrank F U ≤ Module.finrank F (LinearMap.range Φ) := by
    rw [← LinearMap.finrank_range_of_inj hinjU]
    refine Submodule.finrank_mono ?_
    rintro y ⟨⟨z, _⟩, rfl⟩
    exact ⟨z, rfl⟩
  have hrange_le_d : Module.finrank F (LinearMap.range Φ) ≤ d := by
    rcases zero_locus_subspace_dichotomy D (LinearMap.range Φ) hrange_zero with h1 | h2
    · have hinj2 : Function.Injective ((LinearMap.snd F (Fin d → F) (Fin d → F)).comp
          (LinearMap.range Φ).subtype) := by
        rw [injective_iff_map_eq_zero]
        rintro ⟨⟨p1, p2⟩, hpR⟩ h0
        have hp1 : p1 = 0 := h1 ⟨p1, p2⟩ hpR
        have hp2 : p2 = 0 := h0
        ext i <;> [exact congrFun hp1 i; exact congrFun hp2 i]
      rw [← LinearMap.finrank_range_of_inj hinj2]
      exact (Submodule.finrank_le _).trans (by simp)
    · have hinj1 : Function.Injective ((LinearMap.fst F (Fin d → F) (Fin d → F)).comp
          (LinearMap.range Φ).subtype) := by
        rw [injective_iff_map_eq_zero]
        rintro ⟨⟨p1, p2⟩, hpR⟩ h0
        have hp2 : p2 = 0 := h2 ⟨p1, p2⟩ hpR
        have hp1 : p1 = 0 := h0
        ext i <;> [exact congrFun hp1 i; exact congrFun hp2 i]
      rw [← LinearMap.finrank_range_of_inj hinj1]
      exact (Submodule.finrank_le _).trans (by simp)
  have hE_ge_d : d ≤ res.st.E.card := by
    have hcard_sum : Fintype.card (Fin d ⊕ Fin d) = 2 * d := by
      simp [Fintype.card_sum]; omega
    omega
  have h1_mem_E : (∀ p ∈ LinearMap.range Φ, p.1 = 0) → ∀ a : Fin d, Sum.inl a ∈ res.st.E := by
    intro h1 a
    by_contra ha
    let z0 : Fin d ⊕ Fin d → F := Pi.single (Sum.inl a) 1
    have hz1 := h1 (Φ z0) ⟨z0, rfl⟩
    have hMa : ∀ x, M_v (Sum.inl a) x = if x = Sum.inl a then 1 else 0 := by
      intro x
      simp only [M_v, hp_free (Sum.inl a) ha, MvPolynomial.coeff_X]
      by_cases hxa : x = Sum.inl a
      · subst hxa; simp
      · have hne : Finsupp.single (Sum.inl a : Fin d ⊕ Fin d) (1 : ℕ) ≠ Finsupp.single x 1 := by
          intro h
          have hx1 := congrArg (fun f => f x) h
          simp [Ne.symm hxa] at hx1
        rw [ite_eq_right hne, ite_eq_right hxa]
    have hcoord := congrFun hz1 a
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hcoord
    rw [Finset.sum_eq_single (Sum.inl a)] at hcoord
    · simp [z0, hMa] at hcoord
    · intro x _ hx
      simp [z0, hx]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have h2_mem_E : (∀ p ∈ LinearMap.range Φ, p.2 = 0) → ∀ b : Fin d, Sum.inr b ∈ res.st.E := by
    intro h2 b
    by_contra hb
    let z0 : Fin d ⊕ Fin d → F := Pi.single (Sum.inr b) 1
    have hz2 := h2 (Φ z0) ⟨z0, rfl⟩
    have hMb : ∀ x, M_v (Sum.inr b) x = if x = Sum.inr b then 1 else 0 := by
      intro x
      simp only [M_v, hp_free (Sum.inr b) hb, MvPolynomial.coeff_X]
      by_cases hxb : x = Sum.inr b
      · subst hxb; simp
      · have hne : Finsupp.single (Sum.inr b : Fin d ⊕ Fin d) (1 : ℕ) ≠ Finsupp.single x 1 := by
          intro h
          have hx1 := congrArg (fun f => f x) h
          simp [Ne.symm hxb] at hx1
        rw [ite_eq_right hne, ite_eq_right hxb]
    have hcoord := congrFun hz2 b
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hcoord
    rw [Finset.sum_eq_single (Sum.inr b)] at hcoord
    · simp [z0, hMb] at hcoord
    · intro x _ hx
      simp [z0, hx]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hΦ_coord1 : ∀ a b : Fin d,
      (Φ (Pi.single (Sum.inr b) 1)).1 a =
        (setX₂Zero (res.σ (MvPolynomial.X (Sum.inl (Sum.inl a))))).coeff
          (Finsupp.single (Sum.inr b : Fin d ⊕ Fin d) 1) := by
    intro a b
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single (Sum.inr b)]
    · simp [M_v, p_v]
    · intro x _ hx; simp [hx]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hΦ_coord2 : ∀ a b : Fin d,
      (Φ (Pi.single (Sum.inl b) 1)).2 a =
        (setX₂Zero (res.σ (MvPolynomial.X (Sum.inl (Sum.inr a))))).coeff
          (Finsupp.single (Sum.inl b : Fin d ⊕ Fin d) 1) := by
    intro a b
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single (Sum.inl b)]
    · simp [M_v, p_v]
    · intro x _ hx; simp [hx]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  refine ⟨Φ, hΦ_inj_on_U, hmul_zero, h1_mem_E, h2_mem_E, hE_ge_d, ?_,
    hΦ_coord1, hΦ_coord2⟩
  intro hEd
  rcases zero_locus_subspace_dichotomy D (LinearMap.range Φ) hrange_zero with h1 | h2
  · left
    refine ⟨h1, (Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
    · intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨a, _, rfl⟩ := hx
      exact h1_mem_E h1 a
    · rw [hEd, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
  · right
    refine ⟨h2, (Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
    · intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨b, _, rfl⟩ := hx
      exact h2_mem_E h2 b
    · rw [hEd, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]

theorem divAlg_elim_subspace_properties {F X₂ : Type*} [Field F] [DecidableEq X₂]
    {d m : ℕ} (hd : 1 ≤ d) (D : FinDivAlg F d)
    {S : CircuitSeq F ((Fin d ⊕ Fin d) ⊕ X₂) m}
    {target : List (MvPolynomial ((Fin d ⊕ Fin d) ⊕ X₂) F)}
    (htarg : ∀ p ∈ divAlgPolys D, MvPolynomial.rename Sum.inl p ∈ target)
    (res : ElimLoopResult F (Fin d ⊕ Fin d) X₂ S target)
    (hdone : ∀ k ∈ res.st.A, ∀ x : Fin d ⊕ Fin d, Sum.inl x ∉ (res.st.q_cur k).vars) :
    ∃ Φ : ((Fin d ⊕ Fin d) → F) →ₗ[F] (Fin d → F) × (Fin d → F),
      (∀ z : Fin d ⊕ Fin d → F, (∀ e ∈ res.st.E, z e = 0) → Φ z = 0 → z = 0) ∧
      (∀ z : Fin d ⊕ Fin d → F, D.mul (Φ z).1 (Φ z).2 = 0) ∧
      ((∀ w ∈ LinearMap.range Φ, w.1 = 0) →
        ∀ a : Fin d, Sum.inl a ∈ res.st.E) ∧
      ((∀ w ∈ LinearMap.range Φ, w.2 = 0) →
        ∀ b : Fin d, Sum.inr b ∈ res.st.E) ∧
      d ≤ res.st.E.card ∧
      (res.st.E.card = d →
        ((∀ p ∈ LinearMap.range Φ, p.1 = 0) ∧ res.st.E = Finset.image Sum.inl Finset.univ) ∨
        ((∀ p ∈ LinearMap.range Φ, p.2 = 0) ∧ res.st.E = Finset.image Sum.inr Finset.univ)) := by
  obtain ⟨Φ, h1, h2, h3, h4, h5, h6, _, _⟩ :=
    divAlg_elim_subspace_properties_concrete hd D htarg res hdone
  exact ⟨Φ, h1, h2, h3, h4, h5, h6⟩

section BilinProjCore

private noncomputable def c0Part {F : Type*} [CommRing F] {d : ℕ} (p : MvPolynomial (Fin d ⊕ Fin d) F) : F :=
  p.coeff 0

private noncomputable def xLinPart {F : Type*} [CommRing F] {d : ℕ} (p : MvPolynomial (Fin d ⊕ Fin d) F) : Fin d → F :=
  fun a => p.coeff (Finsupp.single (Sum.inl a) 1)

private noncomputable def yLinPart {F : Type*} [CommRing F] {d : ℕ} (p : MvPolynomial (Fin d ⊕ Fin d) F) : Fin d → F :=
  fun b => p.coeff (Finsupp.single (Sum.inr b) 1)

private noncomputable def bilinProj {F : Type*} [CommRing F] (d : ℕ) :
    MvPolynomial (Fin d ⊕ Fin d) F →ₗ[F] Matrix (Fin d) (Fin d) F where
  toFun p := Matrix.of fun a b => p.coeff (Finsupp.single (Sum.inl a) 1 + Finsupp.single (Sum.inr b) 1)
  map_add' p q := by ext a b; simp
  map_smul' r p := by ext a b; simp

private lemma coeff_zero_mul {F σ : Type*} [CommRing F] (f g : MvPolynomial σ F) :
    (f * g).coeff 0 = f.coeff 0 * g.coeff 0 := by
  rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.constantCoeff_eq,
    ← MvPolynomial.constantCoeff_eq, map_mul]

private lemma single_add_eq_zero_or_single {σ : Type*} [DecidableEq σ]
    {x : σ} {μ ν : σ →₀ ℕ} (h : μ + ν = Finsupp.single x 1) :
    (μ = 0 ∧ ν = Finsupp.single x 1) ∨ (μ = Finsupp.single x 1 ∧ ν = 0) := by
  have hx := congrArg (fun f => f x) h
  simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hx
  have hcases : (μ x = 0 ∧ ν x = 1) ∨ (μ x = 1 ∧ ν x = 0) := by omega
  rcases hcases with ⟨hμx, hνx⟩ | ⟨hμx, hνx⟩
  · left
    have hμ0 : μ = 0 := by
      ext y
      by_cases hy : y = x
      · subst hy; exact hμx
      · have hy' := congrArg (fun f => f y) h
        simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hy] at hy'
        simp only [Finsupp.zero_apply]
        omega
    exact ⟨hμ0, by simpa [hμ0] using h⟩
  · right
    have hν0 : ν = 0 := by
      ext y
      by_cases hy : y = x
      · subst hy; exact hνx
      · have hy' := congrArg (fun f => f y) h
        simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hy] at hy'
        simp only [Finsupp.zero_apply]
        omega
    exact ⟨by simpa [hν0] using h, hν0⟩

private lemma pair_add_eq_single_inl_add_inr {d : ℕ} {a b : Fin d}
    {μ ν : (Fin d ⊕ Fin d) →₀ ℕ}
    (h : μ + ν = Finsupp.single (Sum.inl a) 1 + Finsupp.single (Sum.inr b) 1) :
    (μ = 0 ∧ ν = Finsupp.single (Sum.inl a) 1 + Finsupp.single (Sum.inr b) 1) ∨
    (μ = Finsupp.single (Sum.inl a) 1 + Finsupp.single (Sum.inr b) 1 ∧ ν = 0) ∨
    (μ = Finsupp.single (Sum.inl a) 1 ∧ ν = Finsupp.single (Sum.inr b) 1) ∨
    (μ = Finsupp.single (Sum.inr b) 1 ∧ ν = Finsupp.single (Sum.inl a) 1) := by
  have ha := congrArg (fun f => f (Sum.inl a)) h
  have hb := congrArg (fun f => f (Sum.inr b)) h
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (Sum.inl_ne_inr),
    Finsupp.single_eq_of_ne (Sum.inr_ne_inl), add_zero, zero_add] at ha hb
  have hother : ∀ z, z ≠ Sum.inl a → z ≠ Sum.inr b → μ z = 0 ∧ ν z = 0 := by
    intro z hza hzb
    have hz := congrArg (fun f => f z) h
    simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hza, Finsupp.single_eq_of_ne hzb, add_zero] at hz
    omega
  have ha_cases : (μ (Sum.inl a) = 0 ∧ ν (Sum.inl a) = 1) ∨
      (μ (Sum.inl a) = 1 ∧ ν (Sum.inl a) = 0) := by omega
  have hb_cases : (μ (Sum.inr b) = 0 ∧ ν (Sum.inr b) = 1) ∨
      (μ (Sum.inr b) = 1 ∧ ν (Sum.inr b) = 0) := by omega
  rcases ha_cases with ⟨hμa, hνa⟩ | ⟨hμa, hνa⟩ <;> rcases hb_cases with ⟨hμb, hνb⟩ | ⟨hμb, hνb⟩
  · left
    have hμ0 : μ = 0 := by
      ext z
      by_cases hza : z = Sum.inl a
      · subst hza; exact hμa
      · by_cases hzb : z = Sum.inr b
        · subst hzb; exact hμb
        · exact (hother z hza hzb).1
    exact ⟨hμ0, by simpa [hμ0] using h⟩
  · right; right; right
    have hμeq : μ = Finsupp.single (Sum.inr b) 1 := by
      ext z
      by_cases hza : z = Sum.inl a
      · subst hza; simp [hμa]
      · by_cases hzb : z = Sum.inr b
        · subst hzb; simp [hμb]
        · simp [Finsupp.single_eq_of_ne hzb, (hother z hza hzb).1]
    exact ⟨hμeq, by
      ext z; have := congrArg (fun f => f z) h; simp [hμeq] at this ⊢; omega⟩
  · right; right; left
    have hμeq : μ = Finsupp.single (Sum.inl a) 1 := by
      ext z
      by_cases hza : z = Sum.inl a
      · subst hza; simp [hμa]
      · by_cases hzb : z = Sum.inr b
        · subst hzb; simp [hμb]
        · simp [Finsupp.single_eq_of_ne hza, (hother z hza hzb).1]
    exact ⟨hμeq, by
      ext z; have := congrArg (fun f => f z) h; simp [hμeq] at this ⊢; omega⟩
  · right; left
    have hν0 : ν = 0 := by
      ext z
      by_cases hza : z = Sum.inl a
      · subst hza; exact hνa
      · by_cases hzb : z = Sum.inr b
        · subst hzb; exact hνb
        · exact (hother z hza hzb).2
    exact ⟨by simpa [hν0] using h, hν0⟩

private lemma yLinPart_mul {F : Type*} [CommRing F] {d : ℕ}
    (f g : MvPolynomial (Fin d ⊕ Fin d) F) :
    yLinPart (f * g) = c0Part f • yLinPart g + c0Part g • yLinPart f := by
  classical
  ext b
  simp only [yLinPart, c0Part, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    MvPolynomial.coeff_mul]
  let tgt := Finsupp.single (Sum.inr b : Fin d ⊕ Fin d) 1
  have hsum : (∑ p ∈ Finset.antidiagonal tgt, f.coeff p.1 * g.coeff p.2) =
      f.coeff 0 * g.coeff tgt + f.coeff tgt * g.coeff 0 := by
    have hsub : {((0 : (Fin d ⊕ Fin d) →₀ ℕ), tgt), (tgt, 0)} ⊆ Finset.antidiagonal tgt := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> simp [Finset.mem_antidiagonal]
    have hne : ((0 : (Fin d ⊕ Fin d) →₀ ℕ), tgt) ≠ (tgt, 0) := by
      intro h
      have := congrArg (fun p => p.1 (Sum.inr b)) h
      simp [tgt] at this
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair hne]
    · intro ⟨μ, ν⟩ hp hnot
      rw [Finset.mem_antidiagonal] at hp
      dsimp only at hp
      rcases single_add_eq_zero_or_single hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exfalso; apply hnot; simp [h1, h2, tgt]
      · exfalso; apply hnot; simp [h1, h2, tgt]
  rw [hsum]
  ring

private lemma bilinProj_mul {F : Type*} [CommRing F] {d : ℕ}
    (f g : MvPolynomial (Fin d ⊕ Fin d) F) :
    bilinProj d (f * g) =
      c0Part f • bilinProj d g + c0Part g • bilinProj d f +
      Matrix.vecMulVec (xLinPart f) (yLinPart g) +
      Matrix.vecMulVec (xLinPart g) (yLinPart f) := by
  classical
  ext a b
  simp only [bilinProj, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, MvPolynomial.coeff_mul, c0Part,
    xLinPart, yLinPart]
  let sa : (Fin d ⊕ Fin d) →₀ ℕ := Finsupp.single (Sum.inl a) 1
  let sb : (Fin d ⊕ Fin d) →₀ ℕ := Finsupp.single (Sum.inr b) 1
  let tgt := sa + sb
  have hsub : {(0, tgt), (tgt, 0), (sa, sb), (sb, sa)} ⊆ Finset.antidiagonal tgt := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp [Finset.mem_antidiagonal, tgt, add_comm]
  rw [← Finset.sum_subset hsub]
  · have h0_tgt : (0, tgt) ≠ (tgt, (0 : (Fin d ⊕ Fin d) →₀ ℕ)) := by
      intro h; have := congrArg (fun p => p.1 (Sum.inl a)) h; simp [tgt, sa, sb] at this
    have h0_sa : (0, tgt) ≠ (sa, sb) := by
      intro h; have := congrArg (fun p => p.1 (Sum.inl a)) h; simp [sa] at this
    have h0_sb : (0, tgt) ≠ (sb, sa) := by
      intro h; have := congrArg (fun p => p.1 (Sum.inr b)) h; simp [sb] at this
    have htgt_sa : (tgt, (0 : (Fin d ⊕ Fin d) →₀ ℕ)) ≠ (sa, sb) := by
      intro h; have := congrArg (fun p => p.2 (Sum.inr b)) h; simp [sb] at this
    have htgt_sb : (tgt, (0 : (Fin d ⊕ Fin d) →₀ ℕ)) ≠ (sb, sa) := by
      intro h; have := congrArg (fun p => p.2 (Sum.inl a)) h; simp [sa] at this
    have hsa_sb : (sa, sb) ≠ (sb, sa) := by
      intro h; have := congrArg (fun p => p.1 (Sum.inl a)) h; simp [sa, sb] at this
    rw [Finset.sum_insert (by simp [h0_tgt, h0_sa, h0_sb]),
      Finset.sum_insert (by simp [htgt_sa, htgt_sb]),
      Finset.sum_insert (by simp [hsa_sb]),
      Finset.sum_singleton]
    ring
  · intro ⟨μ, ν⟩ hp hnot
    rw [Finset.mem_antidiagonal] at hp
    dsimp only at hp
    rcases pair_add_eq_single_inl_add_inr hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    · exfalso; apply hnot; simp [h1, h2, sa, sb, tgt]

private lemma bilinProj_affine_zero {F : Type*} [CommRing F] {d : ℕ}
    {u : MvPolynomial (Fin d ⊕ Fin d) F} (hu : u ∈ Submodule.span F (affineSet F (Fin d ⊕ Fin d))) :
    bilinProj d u = 0 := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨v, rfl⟩
    · ext a b
      have hne : Finsupp.single (Sum.inl a : Fin d ⊕ Fin d) 1 + Finsupp.single (Sum.inr b) 1 ≠ 0 := by
        intro h
        have := congrArg (fun f => f (Sum.inl a)) h
        simp at this
      simp [bilinProj, MvPolynomial.coeff_one, hne.symm]
    · ext a b
      have hne : Finsupp.single (Sum.inl a : Fin d ⊕ Fin d) 1 + Finsupp.single (Sum.inr b) 1 ≠
          Finsupp.single v 1 := by
        intro h
        cases v with
        | inl x =>
          have := congrArg (fun f => f (Sum.inr b)) h
          simp at this
        | inr y =>
          have := congrArg (fun f => f (Sum.inl a)) h
          simp at this
      simp [bilinProj, MvPolynomial.coeff_X, hne.symm]
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx => simp [hx]

end BilinProjCore

/-- Closes the remaining `|A_d| = m - d` case when `st.E = image Sum.inl univ` (`2 ≤ d`). -/
theorem divAlg_normal_form_contradiction_left {F X₂ : Type*} [Field F] [DecidableEq X₂]
    {d m : ℕ} (hd : 2 ≤ d) (D : FinDivAlg F d)
    {S : CircuitSeq F ((Fin d ⊕ Fin d) ⊕ X₂) m}
    {target : List (MvPolynomial ((Fin d ⊕ Fin d) ⊕ X₂) F)}
    (hS_comp : S.computes target)
    (htarg : ∀ p ∈ divAlgPolys D, MvPolynomial.rename Sum.inl p ∈ target)
    (res : ElimLoopResult F (Fin d ⊕ Fin d) X₂ S target)
    (hdone : ∀ k ∈ res.st.A, ∀ x : Fin d ⊕ Fin d, Sum.inl x ∉ (res.st.q_cur k).vars)
    (hAm : res.st.A.card + d = m)
    (hE_inl : res.st.E = Finset.image Sum.inl Finset.univ)
    (hΦ_fst : ∀ a b : Fin d,
      (setX₂Zero (res.σ (MvPolynomial.X (Sum.inl (Sum.inl a))))).coeff
        (Finsupp.single (Sum.inr b : Fin d ⊕ Fin d) 1) = 0) :
    False := by
  classical
  have ha_in_E : ∀ a : Fin d, Sum.inl a ∈ res.st.E := by
    intro a; rw [hE_inl]; exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
  have hb_notin_E : ∀ b : Fin d, Sum.inr b ∉ res.st.E := by
    intro b hb
    rw [hE_inl, Finset.mem_image] at hb
    obtain ⟨a, _, ha⟩ := hb
    cases ha
  have hσ_y : ∀ b : Fin d,
      res.σ (MvPolynomial.X (Sum.inl (Sum.inr b))) = MvPolynomial.X (Sum.inl (Sum.inr b)) :=
    fun b => res.fixes_compl (Sum.inr b) (hb_notin_E b)
  have hσ_x_R : ∀ a : Fin d, res.σ (MvPolynomial.X (Sum.inl (Sum.inl a))) ∈
      R_subring F (Fin d ⊕ Fin d) X₂ := by
    intro a
    have hsp := res.inl_mem_span (Sum.inl a)
    rw [Submodule.span_union, Submodule.mem_sup] at hsp
    obtain ⟨aff, haff, r_part, hr_part, har_eq⟩ := hsp
    have haff_coeff_gen : ∀ (p : MvPolynomial ((Fin d ⊕ Fin d) ⊕ X₂) F),
        p ∈ Submodule.span F (affineActive F res.st.E X₂) → ∀ b : Fin d,
        (setX₂Zero p).coeff (Finsupp.single (Sum.inr b : Fin d ⊕ Fin d) 1) =
          p.coeff (Finsupp.single (Sum.inl (Sum.inr b) : (Fin d ⊕ Fin d) ⊕ X₂) 1) := by
      intro p hp b
      induction hp using Submodule.span_induction with
      | mem g hg =>
        rcases hg with rfl | ⟨v, hv, rfl⟩
        · simp [setX₂Zero, MvPolynomial.coeff_one]
          have h1 : (Finsupp.single (Sum.inr b : Fin d ⊕ Fin d) 1) ≠ 0 := by
            intro h; have := congrArg (fun f => f (Sum.inr b)) h; simp at this
          have h2 : (Finsupp.single (Sum.inl (Sum.inr b) : (Fin d ⊕ Fin d) ⊕ X₂) 1) ≠ 0 := by
            intro h; have := congrArg (fun f => f (Sum.inl (Sum.inr b))) h; simp at this
          simp [h1.symm, h2.symm]
        · cases v with
          | inl x =>
            cases x with
            | inl a' => exact absurd (ha_in_E a') hv
            | inr b' =>
              simp only [setX₂Zero, MvPolynomial.aeval_X, MvPolynomial.coeff_X]
              by_cases hbb : b' = b
              · subst hbb; simp
              · have h1 : Finsupp.single (Sum.inr b : Fin d ⊕ Fin d) 1 ≠ Finsupp.single (Sum.inr b') 1 := by
                  intro h; have := congrArg (fun f => f (Sum.inr b)) h; simp [Ne.symm hbb] at this
                have h2 : Finsupp.single (Sum.inl (Sum.inr b) : (Fin d ⊕ Fin d) ⊕ X₂) 1 ≠
                    Finsupp.single (Sum.inl (Sum.inr b')) 1 := by
                  intro h; have := congrArg (fun f => f (Sum.inl (Sum.inr b))) h; simp [Ne.symm hbb] at this
                simp [h1.symm, h2.symm]
          | inr y =>
            simp only [setX₂Zero, MvPolynomial.aeval_X, AddMonoidAlgebra.coeff_zero,
              Finsupp.zero_apply, MvPolynomial.coeff_X]
            have h2 : Finsupp.single (Sum.inl (Sum.inr b) : (Fin d ⊕ Fin d) ⊕ X₂) 1 ≠
                Finsupp.single (Sum.inr y) 1 := by
              intro h; have := congrArg (fun f => f (Sum.inl (Sum.inr b))) h; simp at this
            simp [h2.symm]
      | zero => simp
      | add _ _ _ _ h1 h2 =>
        simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h1, h2]
      | smul _ _ _ h1 =>
        simp only [map_smul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, h1]
    have haff_coeff : ∀ b : Fin d,
        (setX₂Zero aff).coeff (Finsupp.single (Sum.inr b : Fin d ⊕ Fin d) 1) =
          aff.coeff (Finsupp.single (Sum.inl (Sum.inr b) : (Fin d ⊕ Fin d) ⊕ X₂) 1) :=
      fun b => haff_coeff_gen aff haff b
    have hr_const : ∀ b : Fin d,
        (setX₂Zero r_part).coeff (Finsupp.single (Sum.inr b : Fin d ⊕ Fin d) 1) = 0 := by
      intro b
      have hr_R : ∀ x, Sum.inl x ∉ r_part.vars := fun x =>
        vars_mem_span_disjoint (s := R_subring F (Fin d ⊕ Fin d) X₂) (fun g hg => hg x) hr_part
      have hc := setX₂Zero_eq_C_of_no_inl hr_R
      rw [hc, MvPolynomial.coeff_C]
      have hne : Finsupp.single (Sum.inr b : Fin d ⊕ Fin d) 1 ≠ 0 := by
        intro h; have := congrArg (fun f => f (Sum.inr b)) h; simp at this
      simp [Ne.symm hne]
    have haff_b0 : ∀ b : Fin d,
        aff.coeff (Finsupp.single (Sum.inl (Sum.inr b) : (Fin d ⊕ Fin d) ⊕ X₂) 1) = 0 := by
      intro b
      have h0 := hΦ_fst a b
      rw [← har_eq, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        hr_const b, add_zero, haff_coeff b] at h0
      exact h0
    have haff_no_y : ∀ b : Fin d, Sum.inl (Sum.inr b) ∉ aff.vars := by
      intro b hmem
      have hex : ∃ g ∈ affineActive F res.st.E X₂, True := ⟨1, Set.mem_insert _ _, trivial⟩
      -- Every element of span (affineActive F E X₂) with zero X(inl (inr b)) coeff has no Sum.inl (inr b) var
      have hdecomp : ∀ p ∈ Submodule.span F (affineActive F res.st.E X₂),
          (∀ x : Fin d ⊕ Fin d, x ∈ res.st.E → Sum.inl x ∉ p.vars) ∧
          (p.coeff (Finsupp.single (Sum.inl (Sum.inr b) : (Fin d ⊕ Fin d) ⊕ X₂) 1) = 0 →
            Sum.inl (Sum.inr b) ∉ p.vars) := by
        intro p hp
        refine ⟨fun x hx => vars_mem_span_disjoint (affineActive_vars_disjoint res.st.E hx) hp, ?_⟩
        intro hcoeff
        -- Represent p as c0 + ∑_x c_x X(inl (inr x)) + r_X2
        have hlin : p = p - p.coeff (Finsupp.single (Sum.inl (Sum.inr b)) 1) •
            MvPolynomial.X (Sum.inl (Sum.inr b)) := by simp [hcoeff]
        -- Even simpler: by span_induction, every p ∈ span(affineActive) has p = c_b • X(inl (inr b)) + rest without inl (inr b)!
        have hp_ins : p ∈ Submodule.span F
            (insert (MvPolynomial.X (Sum.inl (Sum.inr b) : (Fin d ⊕ Fin d) ⊕ X₂))
              (affineActive F (insert (Sum.inr b) res.st.E) X₂)) := by
          refine Submodule.span_mono ?_ hp
          intro g hg
          rcases hg with rfl | ⟨v, hv, rfl⟩
          · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
          · cases v with
            | inl x =>
              simp only [activeVars, Set.mem_ofPred_eq] at hv
              by_cases hxb : x = Sum.inr b
              · subst hxb; exact Set.mem_insert _ _
              · refine Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨Sum.inl x, ?_, rfl⟩)
                simp [activeVars, hv, hxb]
            | inr y => exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨Sum.inr y, trivial, rfl⟩)
        obtain ⟨cb, y_rest, hy_rest, hpy⟩ := Submodule.mem_span_insert.mp hp_ins
        have hy_notin : Sum.inl (Sum.inr b) ∉ y_rest.vars :=
          vars_mem_span_disjoint (affineActive_vars_disjoint _ (Finset.mem_insert_self _ _)) hy_rest
        have hy_coeff0 : y_rest.coeff (Finsupp.single (Sum.inl (Sum.inr b)) 1) = 0 := by
          by_contra hne
          have hsupp : Finsupp.single (Sum.inl (Sum.inr b) : (Fin d ⊕ Fin d) ⊕ X₂) 1 ∈ y_rest.support :=
            Finsupp.mem_support_iff.mpr hne
          exact hy_notin (MvPolynomial.support_subset_vars_of_mem_support hsupp (by simp))
        have hcb0 : cb = 0 := by
          have := congrArg (fun f : MvPolynomial ((Fin d ⊕ Fin d) ⊕ X₂) F =>
            f.coeff (Finsupp.single (Sum.inl (Sum.inr b)) 1)) hpy
          simpa [hcoeff, hy_coeff0] using this.symm
        rw [hpy, hcb0, zero_smul, zero_add]
        exact hy_notin
      exact (hdecomp aff haff).2 (haff_b0 b) hmem
    intro x
    rw [← har_eq]
    intro hx
    rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset aff r_part hx) with ha' | hr'
    · cases x with
      | inl a' => exact vars_mem_span_disjoint (affineActive_vars_disjoint res.st.E (ha_in_E a')) haff ha'
      | inr b' => exact haff_no_y b' ha'
    · exact vars_mem_span_disjoint (s := R_subring F (Fin d ⊕ Fin d) X₂) (fun g hg => hg x) hr_part hr'
  let Q : Fin d → MvPolynomial ((Fin d ⊕ Fin d) ⊕ X₂) F :=
    fun a => res.σ (MvPolynomial.X (Sum.inl (Sum.inl a)))
  have hQ_const : ∀ a : Fin d, ∃ α : F, Q a = MvPolynomial.C α := by
    intro a
    refine ⟨(Q a).coeff 0, ?_⟩
    have hcoeff_nz : ∀ μ : ((Fin d ⊕ Fin d) ⊕ X₂) →₀ ℕ, μ ≠ 0 → (Q a).coeff μ = 0 := by
      intro μ hμ0
      by_cases hμ_inl : ∃ x : Fin d ⊕ Fin d, μ (Sum.inl x) ≠ 0
      · obtain ⟨x, hx⟩ := hμ_inl
        by_contra hne
        have hsupp : μ ∈ (Q a).support := Finsupp.mem_support_iff.mpr hne
        have hvar : Sum.inl x ∈ (Q a).vars :=
          MvPolynomial.support_subset_vars_of_mem_support hsupp (Finsupp.mem_support_iff.mpr hx)
        exact hσ_x_R a x hvar
      · push Not at hμ_inl
        let v_μ : Fin d → F := fun a' => (Q a').coeff μ
        have hmul0 : D.mul v_μ (Pi.single ⟨0, by omega⟩ 1) = 0 := by
          ext s
          let p_s := ∑ a' : Fin d, ∑ b' : Fin d,
            MvPolynomial.C (D.c a' b' s) * MvPolynomial.X (Sum.inl a') * MvPolynomial.X (Sum.inr b')
          have hp_s_mem : p_s ∈ divAlgPolys D := by
            simp only [divAlgPolys, List.mem_ofFn]; exact ⟨s, rfl⟩
          have hσ_mem := res.target_mem (MvPolynomial.rename Sum.inl p_s) (htarg p_s hp_s_mem)
          have hσ_eq : res.σ (MvPolynomial.rename Sum.inl p_s) =
              ∑ a' : Fin d, ∑ b' : Fin d,
                MvPolynomial.C (D.c a' b' s) * Q a' * MvPolynomial.X (Sum.inl (Sum.inr b')) := by
            simp only [p_s, map_sum, map_mul, MvPolynomial.rename_X,
              algHom_map_C, Q, hσ_y]
          let b0 : Fin d := ⟨0, by omega⟩
          let tgt : ((Fin d ⊕ Fin d) ⊕ X₂) →₀ ℕ := μ + Finsupp.single (Sum.inl (Sum.inr b0)) 1
          have hspan_coeff0 : (res.σ (MvPolynomial.rename Sum.inl p_s)).coeff tgt = 0 := by
            refine Submodule.span_induction (p := fun f _ => f.coeff tgt = 0) ?_ (by simp)
              (fun _ _ _ _ h1 h2 => by simp [AddMonoidAlgebra.coeff_add, h1, h2])
              (fun _ _ _ h1 => by simp [AddMonoidAlgebra.coeff_smul, h1]) hσ_mem
            intro g hg
            rcases hg with (rfl | ⟨v, hv, rfl⟩) | ⟨k, hkA, rfl⟩
            · have htgt0 : tgt ≠ 0 := by
                intro h; have := congrArg (fun f => f (Sum.inl (Sum.inr b0))) h
                simp [tgt] at this
              simp [MvPolynomial.coeff_one, htgt0.symm]
            · cases v with
              | inl x =>
                cases x with
                | inl a' => exact absurd (ha_in_E a') hv
                | inr b' =>
                  have htgt_ne : tgt ≠ Finsupp.single (Sum.inl (Sum.inr b')) 1 := by
                    intro h
                    apply hμ0
                    ext z
                    cases z with
                    | inl x => simp [hμ_inl x]
                    | inr y =>
                      have hz := congrArg (fun f => f (Sum.inr y)) h
                      simpa [tgt] using hz
                  simp [MvPolynomial.coeff_X, htgt_ne.symm]
              | inr y =>
                have htgt_ne : tgt ≠ Finsupp.single (Sum.inr y) 1 := by
                  intro h
                  have := congrArg (fun f => f (Sum.inl (Sum.inr b0))) h
                  simp [tgt] at this
                simp [MvPolynomial.coeff_X, htgt_ne.symm]
            · by_contra hne
              have hsupp : tgt ∈ (res.st.q_cur k).support := Finsupp.mem_support_iff.mpr hne
              have hvar : Sum.inl (Sum.inr b0) ∈ (res.st.q_cur k).vars :=
                MvPolynomial.support_subset_vars_of_mem_support hsupp
                  (Finsupp.mem_support_iff.mpr (by simp [tgt]))
              exact hdone k hkA (Sum.inr b0) hvar
          rw [hσ_eq, MvPolynomial.coeff_sum] at hspan_coeff0
          have hterm : ∀ a' b', (MvPolynomial.C (D.c a' b' s) * Q a' *
              MvPolynomial.X (Sum.inl (Sum.inr b'))).coeff tgt =
              if b' = b0 then D.c a' b0 s * (Q a').coeff μ else 0 := by
            intro a' b'
            rw [mul_assoc, MvPolynomial.coeff_C_mul]
            by_cases hbb : b' = b0
            · subst hbb
              simp only [↓reduceIte, tgt]
              rw [MvPolynomial.coeff_mul_X]
            · have hnot : ¬ (Finsupp.single (Sum.inl (Sum.inr b') : (Fin d ⊕ Fin d) ⊕ X₂) 1 ≤ tgt) := by
                intro hle
                have := hle (Sum.inl (Sum.inr b'))
                have hne_idx : (Sum.inl (Sum.inr b0) : (Fin d ⊕ Fin d) ⊕ X₂) ≠ Sum.inl (Sum.inr b') :=
                  fun heq => hbb (Sum.inr.inj (Sum.inl.inj heq).symm)
                simp [tgt, hμ_inl (Sum.inr b'), hne_idx] at this
              have hcoeff_0 : (Q a' * MvPolynomial.X (Sum.inl (Sum.inr b'))).coeff tgt = 0 := by
                rw [MvPolynomial.X, MvPolynomial.coeff_mul]
                apply Finset.sum_eq_zero
                intro p hp
                rw [Finset.mem_antidiagonal] at hp
                by_cases hp2 : p.2 = Finsupp.single (Sum.inl (Sum.inr b')) 1
                · exfalso; apply hnot; rw [← hp, hp2]; exact le_add_self
                · simp [MvPolynomial.coeff_monomial, Ne.symm hp2]
              simp [hbb, hcoeff_0]
          simp_rw [MvPolynomial.coeff_sum, hterm] at hspan_coeff0
          have hb0_sum : ∀ a', (∑ b' : Fin d, if b' = b0 then D.c a' b0 s * (Q a').coeff μ else 0) =
              D.c a' b0 s * v_μ a' := fun a' => by simp [v_μ]
          simp_rw [hb0_sum] at hspan_coeff0
          simp only [FinDivAlg.mul, Pi.zero_apply]
          have hsum_single :
              (∑ a' : Fin d, ∑ b' : Fin d, D.c a' b' s * v_μ a' * (Pi.single b0 (1 : F) : Fin d → F) b') =
              ∑ a' : Fin d, D.c a' b0 s * v_μ a' := by
            refine Finset.sum_congr rfl fun a' _ => ?_
            rw [Finset.sum_eq_single b0]
            · simp
            · intro b' _ hb'; simp [hb']
            · intro h; exact absurd (Finset.mem_univ b0) h
          rw [hsum_single]
          exact hspan_coeff0
        have hy_ne : (Pi.single ⟨0, by omega⟩ (1 : F) : Fin d → F) ≠ 0 := by
          intro h; have := congrFun h ⟨0, by omega⟩; simp at this
        have hv0 : v_μ = 0 := (D.no_zero_divisors v_μ _ (fun s => congrFun hmul0 s)).resolve_right hy_ne
        exact congrFun hv0 a
    ext μ
    by_cases hμ0 : μ = 0
    · subst hμ0; simp
    · simp [MvPolynomial.coeff_C, Ne.symm hμ0, hcoeff_nz μ hμ0]
  choose α hα using hQ_const
  let ψ_loc : MvPolynomial ((Fin d ⊕ Fin d) ⊕ X₂) F →ₐ[F] MvPolynomial (Fin d ⊕ Fin d) F :=
    MvPolynomial.aeval (fun v => match v with
      | Sum.inl (Sum.inl a) => MvPolynomial.X (Sum.inl a) + MvPolynomial.C (α a)
      | Sum.inl (Sum.inr b) => MvPolynomial.X (Sum.inr b)
      | Sum.inr _ => 0)
  let setXZero : MvPolynomial (Fin d ⊕ Fin d) F →ₐ[F] MvPolynomial (Fin d ⊕ Fin d) F :=
    MvPolynomial.aeval (fun v => match v with | Sum.inl _ => 0 | Sum.inr b => MvPolynomial.X (Sum.inr b))
  have hcomm : setXZero.comp ψ_loc = setX₂Zero.comp res.σ := by
    ext v
    cases v with
    | inl x =>
      cases x with
      | inl a =>
        simp only [AlgHom.coe_comp, Function.comp_apply, ψ_loc, MvPolynomial.aeval_X,
          map_add, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, setXZero, zero_add]
        have hQa : res.σ (MvPolynomial.X (Sum.inl (Sum.inl a))) = MvPolynomial.C (α a) := hα a
        rw [hQa, algHom_map_C]
      | inr b =>
        simp [ψ_loc, setXZero, hσ_y b, setX₂Zero]
    | inr y =>
      simp [ψ_loc, setXZero, res.fixes_X₂ y, setX₂Zero]
  have hsetXZero_coeff_inr : ∀ (p : MvPolynomial (Fin d ⊕ Fin d) F) (b : Fin d),
      (setXZero p).coeff (Finsupp.single (Sum.inr b) 1) =
        p.coeff (Finsupp.single (Sum.inr b) 1) := by
    intro p b
    dsimp only [setXZero]
    rw [MvPolynomial.as_sum p, map_sum]
    simp_rw [MvPolynomial.coeff_sum, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
      MvPolynomial.coeff_C_mul]
    refine Finset.sum_congr rfl fun μ _ => ?_
    by_cases hμ_inl : ∃ a : Fin d, μ (Sum.inl a) ≠ 0
    · obtain ⟨a, ha⟩ := hμ_inl
      have hprod0 : (μ.prod fun v e =>
          (match v with
            | Sum.inl _ => (0 : MvPolynomial (Fin d ⊕ Fin d) F)
            | Sum.inr b' => MvPolynomial.X (Sum.inr b')) ^ e) = 0 := by
        rw [Finsupp.prod]
        exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr ha) (by simp [zero_pow ha])
      have hμ_ne : μ ≠ Finsupp.single (Sum.inr b) 1 := by
        intro h; have := congrArg (fun f => f (Sum.inl a)) h; simp at this; exact ha this
      simp [hprod0, MvPolynomial.coeff_monomial, hμ_ne]
    · push Not at hμ_inl
      have hprod_eq : (μ.prod fun v e =>
          (match v with
            | Sum.inl _ => (0 : MvPolynomial (Fin d ⊕ Fin d) F)
            | Sum.inr b' => MvPolynomial.X (Sum.inr b')) ^ e) =
          MvPolynomial.monomial μ 1 := by
        have hsupp : ∀ v ∈ μ.support,
            (match v with
              | Sum.inl _ => (0 : MvPolynomial (Fin d ⊕ Fin d) F)
              | Sum.inr b' => MvPolynomial.X (Sum.inr b')) ^ μ v =
            MvPolynomial.X v ^ μ v := by
          intro v hv
          cases v with
          | inl a => exact absurd (hμ_inl a) (Finsupp.mem_support_iff.mp hv)
          | inr b' => rfl
        rw [Finsupp.prod, Finset.prod_congr rfl hsupp]
        exact MvPolynomial.prod_X_pow_eq_monomial
      rw [hprod_eq, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      by_cases hμb : μ = Finsupp.single (Sum.inr b) 1 <;> simp [hμb]
  have h_killed_zero : ∀ k ∉ res.st.A, ∃ u ∈ S.factors k,
      c0Part (ψ_loc u) = 0 ∧ yLinPart (ψ_loc u) = 0 := by
    intro k hk
    obtain ⟨u, hu_mem, hσu⟩ := res.killed_factor k hk
    have hsetX0 : setXZero (ψ_loc u) = 0 := by
      have h1 := AlgHom.congr_fun hcomm u
      simp only [AlgHom.coe_comp, Function.comp_apply, hσu, map_zero] at h1
      exact h1
    refine ⟨u, hu_mem, ?_, ?_⟩
    · have hc0 := congrArg (fun f : MvPolynomial (Fin d ⊕ Fin d) F => f.coeff 0) hsetX0
      have hconst : (setXZero (ψ_loc u)).coeff 0 = (ψ_loc u).coeff 0 := by
        have h_eval0 : MvPolynomial.eval (0 : Fin d ⊕ Fin d → F) (setXZero (ψ_loc u)) =
            MvPolynomial.eval 0 (ψ_loc u) := by
          rw [← MvPolynomial.aeval_eq_eval]
          dsimp only [setXZero]
          rw [MvPolynomial.comp_aeval_apply]
          congr 1; ext v; rcases v with a | b <;> simp
        simpa [MvPolynomial.eval_zero', MvPolynomial.constantCoeff_eq] using h_eval0
      simpa [c0Part, hconst] using hc0
    · ext b
      have hb := congrArg (fun f : MvPolynomial (Fin d ⊕ Fin d) F =>
        f.coeff (Finsupp.single (Sum.inr b : Fin d ⊕ Fin d) 1)) hsetX0
      have hy_coeff := hsetXZero_coeff_inr (ψ_loc u) b
      rw [hy_coeff, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hb
      exact hb
  have h_active_yLin : ∀ k ∈ res.st.A, yLinPart (ψ_loc (S.q k)) = 0 ∧
      ∀ u ∈ S.factors k, yLinPart (ψ_loc u) = 0 := by
    intro k hkA
    have hu_y : ∀ u ∈ S.factors k, yLinPart (ψ_loc u) = 0 := by
      intro u hu
      have hq_ne : res.st.q_cur k ≠ 0 := res.valid.2.1 k hkA
      rw [res.valid.1 k hkA] at hq_ne
      have hu_cur : res.σ u ∈ res.st.factors_cur k := by
        rw [res.fac_eq k, List.mem_map]; exact ⟨u, hu, rfl⟩
      have hsub := mem_vars_of_mem_list_prod hq_ne hu_cur
      rw [← res.valid.1 k hkA] at hsub
      have hσu_no_inl : ∀ x : Fin d ⊕ Fin d, Sum.inl x ∉ (res.σ u).vars := fun x hx =>
        hdone k hkA x (hsub hx)
      have hsetX0_const : setXZero (ψ_loc u) =
          MvPolynomial.C (MvPolynomial.constantCoeff (res.σ u)) := by
        have h1 := AlgHom.congr_fun hcomm u
        simp only [AlgHom.coe_comp, Function.comp_apply] at h1
        rw [h1, setX₂Zero_eq_C_of_no_inl hσu_no_inl]
      ext b
      have hb := congrArg (fun f : MvPolynomial (Fin d ⊕ Fin d) F =>
        f.coeff (Finsupp.single (Sum.inr b : Fin d ⊕ Fin d) 1)) hsetX0_const
      have hy_coeff := hsetXZero_coeff_inr (ψ_loc u) b
      have hne : Finsupp.single (Sum.inr b : Fin d ⊕ Fin d) 1 ≠ 0 := by
        intro h; have := congrArg (fun f => f (Sum.inr b)) h; simp at this
      dsimp only [yLinPart]
      rw [← hy_coeff, hb, MvPolynomial.coeff_C, ite_eq_right (Ne.symm hne)]
      rfl
    refine ⟨?_, hu_y⟩
    rw [S.q_eq k, map_list_prod]
    have hprod_y : ∀ l : List (MvPolynomial (Fin d ⊕ Fin d) F),
        (∀ u ∈ l, yLinPart u = 0) → yLinPart l.prod = 0 := by
      intro l hl
      induction l with
      | nil =>
        ext b
        have hne : Finsupp.single (Sum.inr b : Fin d ⊕ Fin d) 1 ≠ 0 := by
          intro h; have := congrArg (fun f => f (Sum.inr b)) h; simp at this
        simp [yLinPart, MvPolynomial.coeff_one, hne.symm]
      | cons v vs ih =>
        rw [List.prod_cons, yLinPart_mul, hl v (by simp), ih (fun u hu => hl u (by simp [hu]))]
        simp
    exact hprod_y _ (fun v hv => by
      rw [List.mem_map] at hv
      obtain ⟨u, hu, rfl⟩ := hv
      exact hu_y u hu)
  -- For each killed gate k ∉ A, pick u_kill and compute outer product ℓ_k ⊗ m_k
  let K : Finset (Fin m) := Finset.univ \ res.st.A
  have hK_card : K.card = d := by
    have hsub := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ res.st.A)
    change K.card + res.st.A.card = Fintype.card (Fin m) at hsub
    rw [Fintype.card_fin] at hsub
    omega
  -- Build the actual family `R : K → Matrix (Fin d) (Fin d) F` of rank-1 matrices!
  have h_killed_rank1 : ∀ k : Fin m, k ∉ res.st.A →
      ∃ (ℓ m_vec : Fin d → F) (u_kill : MvPolynomial ((Fin d ⊕ Fin d) ⊕ X₂) F)
        (p_rest : MvPolynomial (Fin d ⊕ Fin d) F),
        u_kill ∈ S.factors k ∧
        c0Part (ψ_loc u_kill) = 0 ∧ yLinPart (ψ_loc u_kill) = 0 ∧
        ψ_loc (S.q k) = ψ_loc u_kill * p_rest ∧
        bilinProj d (ψ_loc (S.q k)) =
          c0Part p_rest • bilinProj d (ψ_loc u_kill) + Matrix.vecMulVec ℓ m_vec := by
    intro k hk
    obtain ⟨u_kill, hu_mem, hc0, hy0⟩ := h_killed_zero k hk
    have hsplit : ∀ (l : List (MvPolynomial ((Fin d ⊕ Fin d) ⊕ X₂) F)), u_kill ∈ l →
        ∃ l_rest : List (MvPolynomial ((Fin d ⊕ Fin d) ⊕ X₂) F),
          (l.map ψ_loc).prod = ψ_loc u_kill * (l_rest.map ψ_loc).prod := by
      intro l hl
      induction l with
      | nil => cases hl
      | cons x xs ih =>
        rcases List.mem_cons.mp hl with rfl | hxs
        · exact ⟨xs, by simp⟩
        · obtain ⟨lr, hlr⟩ := ih hxs
          refine ⟨x :: lr, ?_⟩
          simp only [List.map_cons, List.prod_cons, hlr]
          ring
    obtain ⟨l_rest, hl_rest⟩ := hsplit (S.factors k) hu_mem
    let p_rest := (l_rest.map ψ_loc).prod
    refine ⟨xLinPart (ψ_loc u_kill), yLinPart p_rest, u_kill, p_rest, hu_mem, hc0, hy0, ?_, ?_⟩
    · rw [S.q_eq k, map_list_prod, hl_rest]
    · rw [S.q_eq k, map_list_prod, hl_rest, bilinProj_mul, hc0, hy0]
      simp [p_rest, Matrix.vecMulVec_zero]
  choose ℓ_k m_k u_k p_k hu_k hc0_k hy0_k hq_split_k hbilin_k using
    fun k : {k : Fin m // k ∉ res.st.A} => h_killed_rank1 k.1 k.2
  let R : {k : Fin m // k ∉ res.st.A} → Matrix (Fin d) (Fin d) F :=
    fun k => Matrix.vecMulVec (ℓ_k k) (m_k k)
  let V_R : Submodule F (Matrix (Fin d) (Fin d) F) := Submodule.span F (Set.range R)
  have hbilin_mem_V_R : ∀ i : Fin m, bilinProj d (ψ_loc (S.q i)) ∈ V_R := by
    intro i
    obtain ⟨iv, hiv⟩ := i
    induction iv using Nat.strong_induction_on with
    | ind iv ih =>
      have hlt_span : ∀ u ∈ S.factors ⟨iv, hiv⟩, bilinProj d (ψ_loc u) ∈ V_R := by
        intro u hu
        have hus := S.factors_mem ⟨iv, hiv⟩ u hu
        have hmap : ψ_loc u ∈ Submodule.map ψ_loc.toLinearMap
            (Submodule.span F (affineSet F ((Fin d ⊕ Fin d) ⊕ X₂) ∪
              {S.q j | j < ⟨iv, hiv⟩})) :=
          Submodule.mem_map_of_mem hus
        rw [Submodule.map_span] at hmap
        have hmap2 : bilinProj d (ψ_loc u) ∈ Submodule.map (bilinProj d)
            (Submodule.span F (ψ_loc '' (affineSet F ((Fin d ⊕ Fin d) ⊕ X₂) ∪
              {S.q j | j < ⟨iv, hiv⟩}))) :=
          Submodule.mem_map_of_mem hmap
        rw [Submodule.map_span] at hmap2
        refine Submodule.span_le.mpr ?_ hmap2
        rintro mat ⟨_, ⟨g, hg, rfl⟩, rfl⟩
        rcases hg with (rfl | ⟨v, rfl⟩) | ⟨j, hj, rfl⟩
        · simp only [map_one]
          rw [bilinProj_affine_zero (Submodule.subset_span (Set.mem_insert _ _))]
          exact Submodule.zero_mem V_R
        · cases v with
          | inl x =>
            cases x with
            | inl a =>
              have hmem : MvPolynomial.X (Sum.inl a : Fin d ⊕ Fin d) + MvPolynomial.C (α a) ∈
                  Submodule.span F (affineSet F (Fin d ⊕ Fin d)) :=
                Submodule.add_mem _ (X_mem_span_affineSet _) (C_mem_span_affineSet _)
              simp only [ψ_loc, MvPolynomial.aeval_X]
              rw [bilinProj_affine_zero hmem]
              exact Submodule.zero_mem V_R
            | inr b =>
              simp only [ψ_loc, MvPolynomial.aeval_X]
              rw [bilinProj_affine_zero (X_mem_span_affineSet (Sum.inr b))]
              exact Submodule.zero_mem V_R
          | inr y =>
            simp only [ψ_loc, MvPolynomial.aeval_X, map_zero]
            exact Submodule.zero_mem V_R
        · exact ih j.val hj j.isLt
      by_cases hiA : (⟨iv, hiv⟩ : Fin m) ∈ res.st.A
      · obtain ⟨_, hu_y⟩ := h_active_yLin ⟨iv, hiv⟩ hiA
        have hprod_bilin : ∀ l : List (MvPolynomial ((Fin d ⊕ Fin d) ⊕ X₂) F),
            (∀ u ∈ l, yLinPart (ψ_loc u) = 0 ∧ bilinProj d (ψ_loc u) ∈ V_R) →
            yLinPart (l.map ψ_loc).prod = 0 ∧
            bilinProj d (l.map ψ_loc).prod ∈ V_R := by
          intro l hl
          induction l with
          | nil =>
            refine ⟨?_, ?_⟩
            · ext b
              have hne : Finsupp.single (Sum.inr b : Fin d ⊕ Fin d) 1 ≠ 0 := by
                intro h; have := congrArg (fun f => f (Sum.inr b)) h; simp at this
              simp [yLinPart, MvPolynomial.coeff_one, hne.symm]
            · simp only [List.map_nil, List.prod_nil]
              rw [bilinProj_affine_zero (Submodule.subset_span (Set.mem_insert _ _))]
              exact Submodule.zero_mem V_R
          | cons v vs ih_l =>
            obtain ⟨hyv, hbv⟩ := hl v (by simp)
            obtain ⟨hyvs, hbvs⟩ := ih_l (fun u hu => hl u (by simp [hu]))
            simp only [List.map_cons, List.prod_cons]
            refine ⟨?_, ?_⟩
            · rw [yLinPart_mul, hyv, hyvs]; simp
            · rw [bilinProj_mul, hyv, hyvs]
              simp only [Matrix.vecMulVec_zero, add_zero]
              exact V_R.add_mem (V_R.smul_mem _ hbvs) (V_R.smul_mem _ hbv)
        rw [S.q_eq ⟨iv, hiv⟩, map_list_prod]
        exact (hprod_bilin _ (fun u hu => ⟨hu_y u hu, hlt_span u hu⟩)).2
      · let ksub : {k : Fin m // k ∉ res.st.A} := ⟨⟨iv, hiv⟩, hiA⟩
        rw [hbilin_k ksub]
        apply V_R.add_mem
        · exact V_R.smul_mem _ (hlt_span (u_k ksub) (hu_k ksub))
        · exact Submodule.subset_span ⟨ksub, rfl⟩
  let M_s : Fin d → Matrix (Fin d) (Fin d) F := fun s => Matrix.of fun a b => D.c a b s
  have hMs_mem : ∀ s : Fin d, M_s s ∈ V_R := by
    intro s
    let p_s := ∑ a : Fin d, ∑ b : Fin d,
      MvPolynomial.C (D.c a b s) * MvPolynomial.X (Sum.inl a) * MvPolynomial.X (Sum.inr b)
    have hp_s_mem : p_s ∈ divAlgPolys D := by
      simp only [divAlgPolys, List.mem_ofFn]; exact ⟨s, rfl⟩
    have hps_span : MvPolynomial.rename Sum.inl p_s ∈
        Submodule.span F (affineSet F ((Fin d ⊕ Fin d) ⊕ X₂) ∪ Set.range S.q) :=
      hS_comp _ (htarg p_s hp_s_mem)
    have hmap : ψ_loc (MvPolynomial.rename Sum.inl p_s) ∈ Submodule.map ψ_loc.toLinearMap
        (Submodule.span F (affineSet F ((Fin d ⊕ Fin d) ⊕ X₂) ∪ Set.range S.q)) :=
      Submodule.mem_map_of_mem hps_span
    rw [Submodule.map_span] at hmap
    have hmap2 : bilinProj d (ψ_loc (MvPolynomial.rename Sum.inl p_s)) ∈ Submodule.map (bilinProj d)
        (Submodule.span F (ψ_loc '' (affineSet F ((Fin d ⊕ Fin d) ⊕ X₂) ∪ Set.range S.q))) :=
      Submodule.mem_map_of_mem hmap
    rw [Submodule.map_span] at hmap2
    have hmem_VR : bilinProj d (ψ_loc (MvPolynomial.rename Sum.inl p_s)) ∈ V_R := by
      refine Submodule.span_le.mpr ?_ hmap2
      rintro mat ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      rcases hg with (rfl | ⟨v, rfl⟩) | ⟨j, rfl⟩
      · simp only [map_one]
        rw [bilinProj_affine_zero (Submodule.subset_span (Set.mem_insert _ _))]
        exact Submodule.zero_mem V_R
      · cases v with
        | inl x =>
          cases x with
          | inl a =>
            have hmem : MvPolynomial.X (Sum.inl a : Fin d ⊕ Fin d) + MvPolynomial.C (α a) ∈
                Submodule.span F (affineSet F (Fin d ⊕ Fin d)) :=
              Submodule.add_mem _ (X_mem_span_affineSet _) (C_mem_span_affineSet _)
            simp only [ψ_loc, MvPolynomial.aeval_X]
            rw [bilinProj_affine_zero hmem]
            exact Submodule.zero_mem V_R
          | inr b =>
            simp only [ψ_loc, MvPolynomial.aeval_X]
            rw [bilinProj_affine_zero (X_mem_span_affineSet (Sum.inr b))]
            exact Submodule.zero_mem V_R
        | inr y =>
          simp only [ψ_loc, MvPolynomial.aeval_X, map_zero]
          exact Submodule.zero_mem V_R
      · exact hbilin_mem_V_R j
    have hbilin_ps : bilinProj d (ψ_loc (MvPolynomial.rename Sum.inl p_s)) = M_s s := by
      have hψ_ps : ψ_loc (MvPolynomial.rename Sum.inl p_s) =
          ∑ a : Fin d, ∑ b : Fin d,
            MvPolynomial.C (D.c a b s) * (MvPolynomial.X (Sum.inl a) + MvPolynomial.C (α a)) *
              MvPolynomial.X (Sum.inr b) := by
        simp [p_s, ψ_loc, MvPolynomial.algebraMap_eq]
      have hbilin_term : ∀ (c r : F) (a b a0 b0 : Fin d),
          bilinProj d (MvPolynomial.C c * (MvPolynomial.X (Sum.inl a) + MvPolynomial.C r) *
            MvPolynomial.X (Sum.inr b)) a0 b0 = if a = a0 ∧ b = b0 then c else 0 := by
        intro c r a b a0 b0
        have hexp : MvPolynomial.C c * (MvPolynomial.X (Sum.inl a : Fin d ⊕ Fin d) + MvPolynomial.C r) *
            MvPolynomial.X (Sum.inr b) =
            MvPolynomial.C c * (MvPolynomial.X (Sum.inl a) * MvPolynomial.X (Sum.inr b)) +
            MvPolynomial.C (c * r) * MvPolynomial.X (Sum.inr b) := by
          simp only [map_mul]; ring
        simp only [bilinProj, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
        rw [hexp, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
          MvPolynomial.coeff_X_mul', MvPolynomial.coeff_X, MvPolynomial.coeff_X]
        have hne2 : Finsupp.single (Sum.inr b : Fin d ⊕ Fin d) 1 ≠
            Finsupp.single (Sum.inl a0) 1 + Finsupp.single (Sum.inr b0) 1 := by
          intro h; have := congrArg (fun f => f (Sum.inl a0)) h; simp at this
        rw [ite_eq_right hne2, mul_zero, add_zero]
        by_cases ha : a = a0
        · subst ha
          have hmem : Sum.inl a ∈
              (Finsupp.single (Sum.inl a : Fin d ⊕ Fin d) 1 + Finsupp.single (Sum.inr b0) 1).support := by
            rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne' (fun h => by cases h)]
            omega
          have hsub_eq : Finsupp.single (Sum.inl a : Fin d ⊕ Fin d) 1 + Finsupp.single (Sum.inr b0) 1 -
              Finsupp.single (Sum.inl a) 1 = Finsupp.single (Sum.inr b0) 1 := by
            ext z; rcases z with a' | b' <;> simp [Finsupp.single_apply]
          rw [ite_eq_left hmem, hsub_eq]
          by_cases hb : b = b0
          · subst hb; simp
          · have hne : (Finsupp.single (Sum.inr b : Fin d ⊕ Fin d) 1) ≠ Finsupp.single (Sum.inr b0) 1 := by
              intro h; have hx := congrArg (fun f => f (Sum.inr b)) h
              simp [Ne.symm hb] at hx
            rw [ite_eq_right hne, mul_zero, ite_eq_right (fun h : a = a ∧ b = b0 => hb h.2)]
        · have hnot : Sum.inl a ∉
              (Finsupp.single (Sum.inl a0 : Fin d ⊕ Fin d) 1 + Finsupp.single (Sum.inr b0) 1).support := by
            rw [Finsupp.mem_support_iff, Finsupp.add_apply,
              Finsupp.single_eq_of_ne' (fun h => ha (Sum.inl.inj h).symm),
              Finsupp.single_eq_of_ne' (fun h => by cases h)]
            simp
          rw [ite_eq_right hnot, mul_zero, ite_eq_right (fun h : a = a0 ∧ b = b0 => ha h.1)]
      rw [hψ_ps, map_sum]
      ext a0 b0
      simp only [Matrix.sum_apply, M_s, Matrix.of_apply]
      rw [Finset.sum_eq_single a0]
      · rw [map_sum, Matrix.sum_apply, Finset.sum_eq_single b0]
        · simpa using hbilin_term (D.c a0 b0 s) (α a0) a0 b0 a0 b0
        · intro b _ hb
          simp [hbilin_term (D.c a0 b s) (α a0) a0 b a0 b0, hb]
        · intro hb; exact absurd (Finset.mem_univ b0) hb
      · intro a _ ha
        rw [map_sum, Matrix.sum_apply]
        exact Finset.sum_eq_zero fun b _ => by
          simp [hbilin_term (D.c a b s) (α a) a b a0 b0, ha]
      · intro ha; exact absurd (Finset.mem_univ a0) ha
    rwa [← hbilin_ps]
  have hcard_Ksub : Fintype.card {k : Fin m // k ∉ res.st.A} = d := by
    have heq : Fintype.card {k : Fin m // k ∉ res.st.A} = K.card := by
      refine Fintype.card_of_subtype K ?_
      intro k; simp [K]
    rw [heq, hK_card]
  have hex_comb : ∃ (lam ℓ m_v : Fin d → F), lam ≠ 0 ∧
      ∑ s, lam s • M_s s = Matrix.vecMulVec ℓ m_v := by
    by_cases hli : LinearIndependent F M_s
    · have hfin_Ms : Module.finrank F (Submodule.span F (Set.range M_s)) = d := by
        rw [finrank_span_eq_card hli, Fintype.card_fin]
      have hfin_VR : Module.finrank F V_R ≤ d := by
        calc Module.finrank F V_R ≤ Fintype.card {k : Fin m // k ∉ res.st.A} := finrank_range_le_card R
          _ = d := hcard_Ksub
      have hle_sub : Submodule.span F (Set.range M_s) ≤ V_R :=
        Submodule.span_le.mpr (Set.range_subset_iff.mpr hMs_mem)
      have heq_sub : Submodule.span F (Set.range M_s) = V_R :=
        Submodule.eq_of_le_of_finrank_le hle_sub (by omega)
      have hne_K : Nonempty {k : Fin m // k ∉ res.st.A} := by
        rw [← Fintype.card_pos_iff, hcard_Ksub]
        omega
      let k0 := Classical.arbitrary {k : Fin m // k ∉ res.st.A}
      by_cases hRk0 : R k0 = 0
      · have hVR_le : Module.finrank F V_R ≤ d - 1 := by
          let R' : {k : {k : Fin m // k ∉ res.st.A} // k ≠ k0} → Matrix (Fin d) (Fin d) F :=
            fun x => R x.1
          have hV_eq : V_R ≤ Submodule.span F (Set.range R') := by
            refine Submodule.span_le.mpr ?_
            rintro _ ⟨k, rfl⟩
            by_cases hk0 : k = k0
            · subst hk0; rw [hRk0]; exact Submodule.zero_mem _
            · exact Submodule.subset_span ⟨⟨k, hk0⟩, rfl⟩
          have hcard' : Fintype.card {k : {k : Fin m // k ∉ res.st.A} // k ≠ k0} = d - 1 := by
            have := Fintype.card_subtype_compl (fun k : {k : Fin m // k ∉ res.st.A} => k = k0)
            simp [hcard_Ksub]
          calc Module.finrank F V_R
              ≤ Module.finrank F (Submodule.span F (Set.range R')) := Submodule.finrank_mono hV_eq
            _ ≤ Fintype.card {k : {k : Fin m // k ∉ res.st.A} // k ≠ k0} := finrank_range_le_card R'
            _ = d - 1 := hcard'
        have hMs_le : Module.finrank F (Submodule.span F (Set.range M_s)) ≤ d - 1 :=
          (Submodule.finrank_mono hle_sub).trans hVR_le
        omega
      · have hRk0_mem : R k0 ∈ Submodule.span F (Set.range M_s) := by
          rw [heq_sub]; exact Submodule.subset_span ⟨k0, rfl⟩
        rw [Submodule.mem_span_range_iff_exists_fun] at hRk0_mem
        obtain ⟨lam, hlam_eq⟩ := hRk0_mem
        have hlam_ne : lam ≠ 0 := by
          intro h0
          rw [h0] at hlam_eq
          simp at hlam_eq
          exact hRk0 hlam_eq.symm
        exact ⟨lam, ℓ_k k0, m_k k0, hlam_ne, hlam_eq⟩
    · rw [Fintype.not_linearIndependent_iff] at hli
      obtain ⟨lam, hsum0, hne0⟩ := hli
      have hlam_ne : lam ≠ 0 := by
        intro h0
        obtain ⟨s, hs⟩ := hne0
        exact hs (congrFun h0 s)
      exact ⟨lam, 0, 0, hlam_ne, by simpa [Matrix.vecMulVec_zero] using hsum0⟩
  obtain ⟨lam, ℓ, m_v, hlam_ne, hcomb⟩ := hex_comb
  refine divAlg_no_rank1_combination hd D lam ℓ m_v hlam_ne ?_
  intro x y
  have hmat : ∀ a b, ∑ s : Fin d, lam s * D.c a b s = ℓ a * m_v b := by
    intro a b
    have h1 := congrArg (fun M : Matrix (Fin d) (Fin d) F => M a b) hcomb
    simpa [M_s, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply] using h1
  calc ∑ s : Fin d, lam s * D.mul x y s
      = ∑ s : Fin d, ∑ a : Fin d, ∑ b : Fin d, lam s * D.c a b s * x a * y b := by
          refine Finset.sum_congr rfl fun s _ => ?_
          simp only [FinDivAlg.mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          ring
    _ = ∑ a : Fin d, ∑ b : Fin d, (∑ s : Fin d, lam s * D.c a b s) * x a * y b := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          simp only [Finset.sum_mul]
    _ = ∑ a : Fin d, ∑ b : Fin d, (ℓ a * x a) * (m_v b * y b) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [hmat a b]; ring
    _ = (∑ a : Fin d, ℓ a * x a) * (∑ b : Fin d, m_v b * y b) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]

private def swapVars {d : ℕ} {X₂ : Type*} : ((Fin d ⊕ Fin d) ⊕ X₂) → ((Fin d ⊕ Fin d) ⊕ X₂) :=
  Sum.map Sum.swap id

private lemma swapVars_involutive {d : ℕ} {X₂ : Type*} :
    Function.Involutive (swapVars (d := d) (X₂ := X₂)) := by
  intro v
  rcases v with ⟨a | b⟩ | y <;> rfl

theorem divAlg_normal_form_contradiction {F X₂ : Type*} [Field F] [DecidableEq X₂]
    {d m : ℕ} (hd : 2 ≤ d) (D : FinDivAlg F d)
    {S : CircuitSeq F ((Fin d ⊕ Fin d) ⊕ X₂) m}
    {target : List (MvPolynomial ((Fin d ⊕ Fin d) ⊕ X₂) F)}
    (hS_comp : S.computes target)
    (htarg : ∀ p ∈ divAlgPolys D, MvPolynomial.rename Sum.inl p ∈ target)
    (res : ElimLoopResult F (Fin d ⊕ Fin d) X₂ S target)
    (hdone : ∀ k ∈ res.st.A, ∀ x : Fin d ⊕ Fin d, Sum.inl x ∉ (res.st.q_cur k).vars)
    (hAm : res.st.A.card + d = m) :
    False := by
  classical
  obtain ⟨Φ, _, _, _, _, hE_ge, hsplit, hΦ_coord1, hΦ_coord2⟩ :=
    divAlg_elim_subspace_properties_concrete (by omega) D htarg res hdone
  have hE_d : res.st.E.card = d := by
    have := res.card_add
    omega
  rcases hsplit hE_d with ⟨hΦ1, hEinl⟩ | ⟨hΦ2, hEinr⟩
  · refine divAlg_normal_form_contradiction_left hd D hS_comp htarg res hdone hAm hEinl ?_
    intro a b
    have h1 := congrFun (hΦ1 (Φ (Pi.single (Sum.inr b) 1)) ⟨Pi.single (Sum.inr b) 1, rfl⟩) a
    rwa [hΦ_coord1 a b] at h1
  · -- Transport `(S, target, res)` along `swapVars` to reduce `D` to `D.op` and `image Sum.inr` to `image Sum.inl`!
    let ren : MvPolynomial ((Fin d ⊕ Fin d) ⊕ X₂) F →ₐ[F] MvPolynomial ((Fin d ⊕ Fin d) ⊕ X₂) F :=
      MvPolynomial.rename (swapVars (d := d) (X₂ := X₂))
    have hren_idem : ∀ p, ren (ren p) = p := fun p => by
      have hcomp : (swapVars (d := d) (X₂ := X₂)) ∘ swapVars = id := funext swapVars_involutive
      dsimp only [ren]
      rw [MvPolynomial.rename_rename, hcomp, MvPolynomial.rename_id_apply]
    let S' : CircuitSeq F ((Fin d ⊕ Fin d) ⊕ X₂) m :=
      { q := fun i => ren (S.q i)
        factors := fun i => (S.factors i).map ren
        q_eq := fun i => by rw [S.q_eq i, map_list_prod]
        factors_mem := fun i u' hu' => by
          simp only [List.mem_map] at hu'
          obtain ⟨u, hu, rfl⟩ := hu'
          have hmem := S.factors_mem i u hu
          have hmap := Submodule.mem_map_of_mem (f := ren.toLinearMap) hmem
          rw [Submodule.map_span] at hmap
          refine Submodule.span_le.mpr ?_ hmap
          rintro _ ⟨g, hg, rfl⟩
          rcases hg with (rfl | ⟨v, rfl⟩) | ⟨j, hj, rfl⟩
          · simp only [AlgHom.toLinearMap_apply, map_one]
            exact Submodule.subset_span (Or.inl (Set.mem_insert _ _))
          · exact Submodule.subset_span (Or.inl (Set.mem_insert_of_mem _ ⟨swapVars v, by simp [ren]⟩))
          · exact Submodule.subset_span (Or.inr ⟨j, hj, rfl⟩) }
    let target' := target.map ren
    have hS'_comp : S'.computes target' := by
      intro f' hf'
      rw [List.mem_map] at hf'
      obtain ⟨f, hf, rfl⟩ := hf'
      have hmap := Submodule.mem_map_of_mem (f := ren.toLinearMap) (hS_comp f hf)
      rw [Submodule.map_span] at hmap
      refine Submodule.span_le.mpr ?_ hmap
      rintro _ ⟨g, hg, rfl⟩
      rcases hg with (rfl | ⟨v, rfl⟩) | ⟨j, rfl⟩
      · simp only [AlgHom.toLinearMap_apply, map_one]
        exact Submodule.subset_span (Or.inl (Set.mem_insert _ _))
      · exact Submodule.subset_span (Or.inl (Set.mem_insert_of_mem _ ⟨swapVars v, by simp [ren]⟩))
      · exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)
    have htarg' : ∀ p ∈ divAlgPolys D.op, MvPolynomial.rename Sum.inl p ∈ target' := by
      intro p hp
      simp only [divAlgPolys, List.mem_ofFn] at hp
      obtain ⟨s, rfl⟩ := hp
      let p_orig := ∑ a : Fin d, ∑ b : Fin d,
        MvPolynomial.C (D.c a b s) * MvPolynomial.X (Sum.inl a) * MvPolynomial.X (Sum.inr b)
      have hp_orig : p_orig ∈ divAlgPolys D := by
        simp only [divAlgPolys, List.mem_ofFn]; exact ⟨s, rfl⟩
      refine List.mem_map.mpr ⟨MvPolynomial.rename Sum.inl p_orig, htarg p_orig hp_orig, ?_⟩
      simp only [ren, p_orig, map_sum, map_mul, MvPolynomial.rename_C,
        MvPolynomial.rename_X, swapVars, Sum.map_inl, Sum.swap_inl, Sum.swap_inr]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
      simp [FinDivAlg.op, mul_left_comm, mul_comm]
    let E' : Finset (Fin d ⊕ Fin d) := res.st.E.image Sum.swap
    have hE'_inl : E' = Finset.image Sum.inl Finset.univ := by
      dsimp only [E']
      rw [hEinr, Finset.image_image]
      rfl
    let σ' := ren.comp (res.σ.comp ren)
    let st' : ActiveSeqState F (X₁ := Fin d ⊕ Fin d) (X₂ := X₂) m :=
      { A := res.st.A
        E := E'
        q_cur := fun k => ren (res.st.q_cur k)
        factors_cur := fun k => (res.st.factors_cur k).map ren }
    have h_aff_map : ∀ g ∈ affineActive F res.st.E X₂, ren g ∈ affineActive F E' X₂ := by
      intro g hg
      rcases hg with rfl | ⟨v, hv, rfl⟩
      · simp [ren, affineActive]
      · refine Or.inr ⟨swapVars v, ?_, by simp [ren]⟩
        cases v with
        | inl x =>
          simp only [activeVars, swapVars, Sum.map_inl]
          intro hmem
          rw [Finset.mem_image] at hmem
          obtain ⟨y, hy, hyx⟩ := hmem
          have hxy : x = y := by
            have := congrArg Sum.swap hyx
            simpa using this.symm
          subst hxy
          exact hv hy
        | inr y => simp [activeVars, swapVars]
    have hval' : ValidActiveSeq st' := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro k hkA
        simpa [st', map_list_prod] using congrArg ren (res.valid.1 k hkA)
      · intro k hkA h0
        apply res.valid.2.1 k hkA
        have := congrArg ren h0
        simpa [st', hren_idem] using this
      · intro k hkA u' hu'
        simp only [st', List.mem_map] at hu'
        obtain ⟨u, hu, rfl⟩ := hu'
        have hus := res.valid.2.2.1 k hkA u hu
        have hmap := Submodule.mem_map_of_mem (f := ren.toLinearMap) hus
        rw [Submodule.map_span] at hmap
        refine Submodule.span_le.mpr ?_ hmap
        rintro _ ⟨g, hg, rfl⟩
        rcases hg with hg | ⟨j, hj, rfl⟩
        · exact Submodule.subset_span (Or.inl (h_aff_map g hg))
        · exact Submodule.subset_span (Or.inr ⟨j, hj, rfl⟩)
      · intro k hkA e heE' hmem
        rw [Finset.mem_image] at heE'
        obtain ⟨e0, he0, rfl⟩ := heE'
        change Sum.inl (Sum.swap e0) ∈ (MvPolynomial.rename swapVars (res.st.q_cur k)).vars at hmem
        have hv := MvPolynomial.mem_vars_rename swapVars (res.st.q_cur k) hmem
        obtain ⟨w, hw, hweq⟩ := hv
        have hw_eq : w = Sum.inl e0 := swapVars_involutive.injective (by
          rw [hweq]; simp [swapVars])
        subst hw_eq
        exact res.valid.2.2.2 k hkA e0 he0 hw
    let res' : ElimLoopResult F (Fin d ⊕ Fin d) X₂ S' target' :=
      { st := st'
        σ := σ'
        valid := hval'
        q_eq := fun k => by
          change ren (res.st.q_cur k) = ren (res.σ (ren (ren (S.q k))))
          rw [hren_idem, res.q_eq k]
        fac_eq := fun k => by
          change (res.st.factors_cur k).map ren = ((S.factors k).map ren).map (ren.comp (res.σ.comp ren))
          rw [res.fac_eq k, List.map_map, List.map_map]
          congr 1
          ext u
          simp [hren_idem]
        killed_factor := fun k hk => by
          obtain ⟨u, hu, h0⟩ := res.killed_factor k hk
          refine ⟨ren u, List.mem_map.mpr ⟨u, hu, rfl⟩, ?_⟩
          simp [σ', hren_idem, h0]
        fixes_X₂ := fun y => by
          change ren (res.σ (ren (MvPolynomial.X (Sum.inr y)))) = MvPolynomial.X (Sum.inr y)
          have h1 : ren (MvPolynomial.X (Sum.inr y)) = MvPolynomial.X (Sum.inr y) := by
            simp [ren, swapVars]
          rw [h1, res.fixes_X₂ y, h1]
        fixes_compl := fun x hx => by
          have hx0 : Sum.swap x ∉ res.st.E := fun h => hx (Finset.mem_image.mpr ⟨Sum.swap x, h, by simp⟩)
          change ren (res.σ (ren (MvPolynomial.X (Sum.inl x)))) = MvPolynomial.X (Sum.inl x)
          have h1 : ren (MvPolynomial.X (Sum.inl x)) = MvPolynomial.X (Sum.inl (Sum.swap x)) := by
            simp [ren, swapVars]
          rw [h1, res.fixes_compl (Sum.swap x) hx0]
          simp [ren, swapVars]
        vars_E_disj := fun e he v hmem => by
          rw [Finset.mem_image] at he
          obtain ⟨e0, he0, rfl⟩ := he
          change Sum.inl (Sum.swap e0) ∈ (MvPolynomial.rename swapVars
            (res.σ (ren (MvPolynomial.X v)))).vars at hmem
          obtain ⟨w, hw, hweq⟩ := MvPolynomial.mem_vars_rename swapVars _ hmem
          have hw_eq : w = Sum.inl e0 := swapVars_involutive.injective (by rw [hweq]; simp [swapVars])
          subst hw_eq
          have hv1 : ren (MvPolynomial.X v) = MvPolynomial.X (swapVars v) := by
            simp [ren]
          rw [hv1] at hw
          exact res.vars_E_disj e0 he0 (swapVars v) hw
        inl_mem_span := fun x => by
          have h1 : ren (MvPolynomial.X (Sum.inl x)) = MvPolynomial.X (Sum.inl (Sum.swap x)) := by
            simp [ren, swapVars]
          change ren (res.σ (ren (MvPolynomial.X (Sum.inl x)))) ∈ _
          rw [h1]
          have hmap := Submodule.mem_map_of_mem (f := ren.toLinearMap) (res.inl_mem_span (Sum.swap x))
          rw [Submodule.map_span] at hmap
          refine Submodule.span_le.mpr ?_ hmap
          rintro _ ⟨g, hg, rfl⟩
          rcases hg with hg | hr
          · exact Submodule.subset_span (Or.inl (h_aff_map g hg))
          · refine Submodule.subset_span (Or.inr fun z hz => ?_)
            change Sum.inl z ∈ (MvPolynomial.rename swapVars g).vars at hz
            obtain ⟨w, hw, hweq⟩ := MvPolynomial.mem_vars_rename swapVars g hz
            have hw_eq : w = Sum.inl (Sum.swap z) := swapVars_involutive.injective (by rw [hweq]; simp [swapVars])
            subst hw_eq
            exact hr (Sum.swap z) hw
        target_mem := fun f' hf' => by
          rw [List.mem_map] at hf'
          obtain ⟨f, hf, rfl⟩ := hf'
          change ren (res.σ (ren (ren f))) ∈ _
          rw [hren_idem]
          have hmap := Submodule.mem_map_of_mem (f := ren.toLinearMap) (res.target_mem f hf)
          rw [Submodule.map_span] at hmap
          refine Submodule.span_le.mpr ?_ hmap
          rintro _ ⟨g, hg, rfl⟩
          rcases hg with hg | ⟨j, hj, rfl⟩
          · exact Submodule.subset_span (Or.inl (h_aff_map g hg))
          · exact Submodule.subset_span (Or.inr ⟨j, hj, rfl⟩)
        card_add := by
          change res.st.A.card + E'.card ≤ m
          have hswap_inj : Function.Injective (Sum.swap : Fin d ⊕ Fin d → Fin d ⊕ Fin d) :=
            Function.Involutive.injective fun x => by cases x <;> rfl
          rw [Finset.card_image_of_injective _ hswap_inj]
          exact res.card_add }
    have hdone' : ∀ k ∈ res'.st.A, ∀ x : Fin d ⊕ Fin d, Sum.inl x ∉ (res'.st.q_cur k).vars := by
      intro k hk x hmem
      change Sum.inl x ∈ (MvPolynomial.rename swapVars (res.st.q_cur k)).vars at hmem
      obtain ⟨w, hw, hweq⟩ := MvPolynomial.mem_vars_rename swapVars _ hmem
      have hw_eq : w = Sum.inl (Sum.swap x) := swapVars_involutive.injective (by rw [hweq]; simp [swapVars])
      subst hw_eq
      exact hdone k hk (Sum.swap x) hw
    refine divAlg_normal_form_contradiction_left hd D.op hS'_comp htarg' res' hdone' hAm hE'_inl ?_
    intro a b
    have hΦ := congrFun (hΦ2 (Φ (Pi.single (Sum.inl b) 1)) ⟨Pi.single (Sum.inl b) 1, rfl⟩) a
    have hcomm_z : setX₂Zero (X₁ := Fin d ⊕ Fin d) (X₂ := X₂) (ren (res.σ (MvPolynomial.X (Sum.inl (Sum.inr a))))) =
        MvPolynomial.rename Sum.swap (setX₂Zero (res.σ (MvPolynomial.X (Sum.inl (Sum.inr a))))) := by
      have halg : (setX₂Zero (F := F) (X₁ := Fin d ⊕ Fin d) (X₂ := X₂)).comp ren =
          (MvPolynomial.rename Sum.swap).comp setX₂Zero := by
        ext v
        rcases v with ⟨a' | b'⟩ | y <;> simp [setX₂Zero, ren, swapVars]
      exact AlgHom.congr_fun halg _
    have hσ'_a : res'.σ (MvPolynomial.X (Sum.inl (Sum.inl a))) =
        ren (res.σ (MvPolynomial.X (Sum.inl (Sum.inr a)))) := by
      simp [res', σ', ren, swapVars]
    rw [hσ'_a, hcomm_z]
    have hcoeff_swap : ∀ p : MvPolynomial (Fin d ⊕ Fin d) F,
        (MvPolynomial.rename Sum.swap p).coeff (Finsupp.single (Sum.inr b) 1) =
        p.coeff (Finsupp.single (Sum.inl b) 1) := by
      intro p
      rw [MvPolynomial.rename_eq_aeval]
      -- Use Finsupp.mapDomain_single
      have heq : MvPolynomial.rename (Sum.swap : Fin d ⊕ Fin d → Fin d ⊕ Fin d) p =
          MvPolynomial.rename Sum.swap p := rfl
      rw [← MvPolynomial.rename_eq_aeval]
      -- MvPolynomial.coeff_rename_eq_coeff? Use mapDomain Sum.swap
      have h_inj : Function.Injective (Sum.swap : Fin d ⊕ Fin d → Fin d ⊕ Fin d) :=
        Function.Involutive.injective fun x => by cases x <;> rfl
      have h_single : (Finsupp.single (Sum.inr b : Fin d ⊕ Fin d) 1) =
          Finsupp.mapDomain Sum.swap (Finsupp.single (Sum.inl b) 1) := by
        simp [Finsupp.mapDomain_single]
      rw [h_single, MvPolynomial.coeff_rename_mapDomain _ h_inj]
    rw [hcoeff_swap]
    rw [hΦ_coord2 a b] at hΦ
    exact hΦ

end BilinearProjection

end UnboundedFanIn
