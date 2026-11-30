module

public import SawinProp3.Specialize

/-! Proofs of the statements in `SawinProp3/Statement.lean`. -/

@[expose] public section

open LaurentPolynomial TensorProduct

namespace SawinProp3

theorem weylGeneric_holds : WeylGenericStatement := weylGeneric

theorem quantumBinomialSpec_holds : QuantumBinomialSpec := quantumBinomialSpec_proof

theorem wlatFree_holds : WlatFreeStatement := wlatFree

section M

variable {k : Type*} [Field k] [Algebra A k] (h2 : (2 : k) ≠ 0)
  (hq : algebraMap A k (T 1) ^ 2 = -1) (h : WlatStable)

include hq h2 in
theorem M_fix (x : k ⊗[A] Wlat) (h1 : ρM k h (.E 1) x = 0) (h2' : ρM k h (.E 2) x = 0)
    (hK : ρM k h .K x = x) : x = 0 := by
  apply (eM k).injective
  rw [map_zero]
  apply ρc_fix hq _ h2
  · rw [← eM_comm h, h1, map_zero]
  · rw [← eM_comm h, h2', map_zero]
  · rw [← eM_comm h, hK]

include hq h2 in
theorem M_noWeylFiltration : ¬ HasWeylFiltration k (ρM k h) := by
  have : FiniteDimensional k (k ⊗[A] Wlat) := LinearEquiv.finiteDimensional (eM k).symm
  apply no_weyl_filtration_of h2 hq (V := k ⊗[A] Wlat)
  · rw [(eM k).finrank_eq, Module.finrank_fin_fun]
  · intro x
    apply (eM k).injective
    rw [eM_comm, eM_comm, ρc_K_K hq]
  · show u₀M k ≠ 0
    intro h0
    have := eM_u₀M (k := k)
    rw [h0, map_zero] at this
    simpa using congrFun this 0
  · apply (eM k).injective
    rw [eM_comm, eM_comm, eM_u₀M, ρc_E2_F2]
  · exact M_fix h2 hq h

include hq h2 in
theorem M_not_iso_weyl_two : ¬ IsIsomorphic (ρM k h) (weyl k 2) := by
  rintro ⟨f, hf⟩
  have hz : f.symm (Pi.single 1 1) ≠ 0 := by
    intro h0
    have := congrArg f h0
    rw [f.apply_symm_apply, map_zero] at this
    simpa using congrFun this 1
  apply hz
  apply M_fix h2 hq h
  · apply f.injective; rw [hf, f.apply_symm_apply, weyl_two_E1_v1 hq, map_zero]
  · apply f.injective; rw [hf, f.apply_symm_apply, weyl_two_E2_v1, map_zero]
  · apply f.injective; rw [hf, f.apply_symm_apply, weyl_two_K_v1]

include hq in
theorem M_generated_finrank : Module.finrank k (generated (ρM k h) (u₀M k)) = 2 := by
  have hcomm : ∀ g x, (eM k).symm (ρc k g x) = ρM k h g ((eM k).symm x) := by
    intro g x
    apply (eM k).injective
    rw [eM_comm, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  have hu : (eM k).symm (Pi.single 0 1) = u₀M k := by
    rw [← eM_u₀M, LinearEquiv.symm_apply_apply]
  rw [← hu, generated_map (ρc k) (ρM k h) (eM k).symm hcomm, generated_ρc hq,
    LinearEquiv.finrank_map_eq, finrank_S02]

end M

/-- **Main theorem**: the counterexample to Sawin's Proposition 3. -/
theorem main : MainStatement :=
  ⟨wlatStable, fun _ _ _ h2 hq h => M_noWeylFiltration h2 hq h⟩

theorem intermediate : IntermediateStatement :=
  fun _ _ _ h2 hq h => ⟨M_not_iso_weyl_two h2 hq h, M_generated_finrank hq h⟩

theorem weylFormulaConsistency_holds : WeylFormulaConsistency := weylFormulaConsistency

theorem weylLadderConsistency_holds : WeylLadderConsistency := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Emat, Fmat, Kmat, algebraMap_laurentQuantumInteger, algebraMap_T_two,
      algebraMap_T_neg_two]

theorem wlatGenericFiber_holds : WlatGenericFiber := wlatGenericFiber

/-! ## Sawin's field `ℚ[q̂] = ℚ(i)`

The hypotheses of `MainStatement` are satisfiable: here is Sawin's own specialisation, the
cyclotomic field `ℚ(ζ₄)` with `q ↦ ζ₄`. -/

instance : NeZero ((4 : ℕ) : ℚ) := ⟨by norm_num⟩

instance : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
  CyclotomicField.isCyclotomicExtension 4 ℚ

/-- `q̂ = ζ₄`, a primitive 4th root of unity. -/
noncomputable def ζ₄ : CyclotomicField 4 ℚ := IsCyclotomicExtension.zeta 4 ℚ (CyclotomicField 4 ℚ)

theorem ζ₄_sq : ζ₄ ^ 2 = -1 :=
  ((IsCyclotomicExtension.zeta_spec 4 ℚ (CyclotomicField 4 ℚ)).pow (by norm_num)
    (show 4 = 2 * 2 by norm_num)).eq_neg_one_of_two_right

theorem ζ₄_ne_zero : ζ₄ ≠ 0 := by
  intro h; have := ζ₄_sq; rw [h] at this; norm_num at this

/-- The specialisation `A → ℚ(ζ₄)`, `q ↦ ζ₄`. -/
noncomputable instance algebraQi : Algebra A (CyclotomicField 4 ℚ) :=
  (eval₂ (Int.castRingHom _) (Units.mk0 ζ₄ ζ₄_ne_zero)).toAlgebra

theorem algebraQi_q : algebraMap A (CyclotomicField 4 ℚ) (T 1) = ζ₄ := by
  change eval₂ _ _ (T 1) = ζ₄
  simp [eval₂_T]

/-- Over Sawin's `ℚ[q̂] = ℚ(i)`, `W ⊗_A ℚ[q̂]` has no Weyl filtration. -/
theorem sawin_field : ¬ HasWeylFiltration (CyclotomicField 4 ℚ) (ρM _ wlatStable) :=
  main.2 _ two_ne_zero (by rw [algebraQi_q, ζ₄_sq]) wlatStable

end SawinProp3

#print axioms SawinProp3.main
#print axioms SawinProp3.intermediate
#print axioms SawinProp3.wlatFree_holds
#print axioms SawinProp3.weylGeneric_holds
#print axioms SawinProp3.quantumBinomialSpec_holds
#print axioms SawinProp3.weylFormulaConsistency_holds
#print axioms SawinProp3.weylLadderConsistency_holds
#print axioms SawinProp3.wlatGenericFiber_holds
#print axioms SawinProp3.sawin_field
