module

public import SawinProp3.Specialize

/-! Proofs of the statements in `SawinProp3/Statement.lean`. -/

@[expose] public section

open LaurentPolynomial Matrix TensorProduct TauCeti TauCeti.QuantizedEnvelopingAlgebra

namespace SawinProp3

theorem weylGeneric_holds : WeylGenericStatement := weylGeneric

theorem weylLatticeSpec_holds : WeylLatticeSpec := weylLatticeSpec

theorem quantumIntegerSpec_holds : QuantumIntegerSpec := quantumIntegerSpec_proof

theorem wlatFree_holds : WlatFreeStatement := wlatFree

theorem wlatGenericFiber_holds : WlatGenericFiber := by
  intro h
  refine ⟨?_, fun x y => ?_⟩
  · let b' := Algebra.TensorProduct.basis Kf (bWm h)
    have : LinearMap.liftBaseChange Kf ((Wmod h).subtype.restrictScalars A) =
        (b'.equiv bKf (Equiv.refl _)).toLinearMap := by
      apply b'.ext
      intro i
      rw [LinearEquiv.coe_toLinearMap, Module.Basis.equiv_apply, Algebra.TensorProduct.basis_apply,
        LinearMap.liftBaseChange_tmul, one_smul]
      simp only [LinearMap.coe_restrictScalars, Submodule.subtype_apply, bWm_apply, bKf,
        Equiv.refl_apply, Module.Basis.coe_mk]
    rw [this]
    exact (b'.equiv bKf (Equiv.refl _)).bijective
  · induction y using TensorProduct.inductionOn with
    | tmul c w =>
      rw [one_tmul_smul_tmul, LinearMap.liftBaseChange_tmul, LinearMap.liftBaseChange_tmul]
      simp only [LinearMap.coe_restrictScalars, Submodule.subtype_apply]
      change c • ((x : Uv) • (w : WeylQ 2)) = (x : Uv) • (c • (w : WeylQ 2))
      rw [← algebraMap_smul Uv c (w : WeylQ 2), smul_smul, ← Algebra.commutes, ← smul_smul,
        algebraMap_smul]
    | add y z hy hz => rw [smul_add, map_add, map_add, hy, hz, smul_add]

section M

variable {k : Type*} [Field k] [Algebra A k] (h2 : (2 : k) ≠ 0)
  (hq : algebraMap A k (T 1) ^ 2 = -1) (h : WlatStable)

instance (n : ℕ) : IsScalarTower k (Ures k) (WeylK k n) := Subalgebra.isScalarTower_mid _

instance : IsScalarTower k (Ures k) (k ⊗[A] Wmod h) := Subalgebra.isScalarTower_mid _

theorem u₀M_ne_zero : u₀M k h ≠ 0 := by
  intro h0
  have := eM_u₀M h (k := k)
  rw [h0, map_zero] at this
  simpa using congrFun this 0

include h2 hq in
/-- `M` has no Weyl filtration as a `U_k`-module. -/
theorem M_noWeylFiltration : ¬ HasWeylFiltration (Uk k) (k ⊗[A] Wmod h) (WeylK k) :=
  no_weyl_filtration_of hq h2 (finrank_M h) _ _ _ _ (M_K_K h hq) (u₀M k h) (u₀M_ne_zero h)
    (M_E2_F2 h) (fun x => M_fix h hq h2 x) (finrank_weylK k)
    (fun n => ⟨bWk k n 0, (bWk k n).ne_zero 0, weylK_K_v0 n⟩) weylK_F2_zero
    ⟨bWk k 2 1, (bWk k 2).ne_zero 1, weylK_two hq⟩

theorem E1_mem_Ures : ((1 : k) ⊗ₜ[A] Ediv 1 : Uk k) ∈ Ures k :=
  Algebra.subset_adjoin (Set.mem_union_left _ (Set.mem_union_left _ ⟨1, rfl⟩))

theorem E2_mem_Ures : ((1 : k) ⊗ₜ[A] Ediv 2 : Uk k) ∈ Ures k :=
  Algebra.subset_adjoin (Set.mem_union_left _ (Set.mem_union_left _ ⟨2, rfl⟩))

theorem F2_mem_Ures : ((1 : k) ⊗ₜ[A] Fdiv 2 : Uk k) ∈ Ures k :=
  Algebra.subset_adjoin (Set.mem_union_left _ (Set.mem_union_right _ ⟨2, rfl⟩))

theorem K_mem_Ures : ((1 : k) ⊗ₜ[A] Kgen : Uk k) ∈ Ures k :=
  Algebra.subset_adjoin (Set.mem_union_right _ (Set.mem_insert _ _))

include h2 hq in
/-- `M` has no Weyl filtration even as a `U_k^res`-module. -/
theorem M_noWeylFiltration_res : ¬ HasWeylFiltration (Ures k) (k ⊗[A] Wmod h) (WeylK k) :=
  no_weyl_filtration_of hq h2 (finrank_M h) ⟨_, E1_mem_Ures⟩ ⟨_, E2_mem_Ures⟩ ⟨_, F2_mem_Ures⟩
    ⟨_, K_mem_Ures⟩ (M_K_K h hq) (u₀M k h) (u₀M_ne_zero h) (M_E2_F2 h)
    (fun x => M_fix h hq h2 x) (finrank_weylK k)
    (fun n => ⟨bWk k n 0, (bWk k n).ne_zero 0, weylK_K_v0 n⟩) weylK_F2_zero
    ⟨bWk k 2 1, (bWk k 2).ne_zero 1, weylK_two hq⟩

include h2 hq in
theorem M_not_iso_weyl_two : IsEmpty ((k ⊗[A] Wmod h) ≃ₗ[Uk k] WeylK k 2) := by
  refine ⟨fun f => ?_⟩
  obtain ⟨hE1, hE2, hK⟩ := weylK_two (k := k) hq
  apply (bWk k 2).ne_zero 1
  have h0 := M_fix h hq h2 (f.symm (bWk k 2 1)) (by rw [← map_smul, hE1, map_zero])
    (by rw [← map_smul, hE2, map_zero]) (by rw [← map_smul, hK])
  rw [← f.apply_symm_apply (bWk k 2 1), h0, map_zero]

include hq in
theorem span_u₀M : Submodule.span (Uk k) {u₀M k h} = S02 h hq := by
  apply le_antisymm
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    change eM h k (u₀M k h) 1 = 0
    rw [eM_u₀M]; rfl
  · intro m hm
    change eM h k m 1 = 0 at hm
    have hu₀ := Submodule.mem_span_singleton_self (R := Uk k) (u₀M k h)
    have hu₂ := Submodule.smul_mem _ ((1 : k) ⊗ₜ[A] Fdiv 2 : Uk k) hu₀
    have : m = eM h k m 0 • u₀M k h + eM h k m 2 • (((1 : k) ⊗ₜ[A] Fdiv 2 : Uk k) • u₀M k h) := by
      apply (eM h k).injective
      rw [map_add, map_smul, map_smul, eM_F2, eM_u₀M]
      ext j; fin_cases j <;> simp [hm]
    rw [this]
    exact add_mem (Submodule.smul_of_tower_mem _ _ hu₀) (Submodule.smul_of_tower_mem _ _ hu₂)

include hq in
theorem finrank_S02 : Module.finrank k (S02 h hq) = 2 := by
  let K : Submodule k (Fin 3 → k) := LinearMap.ker (LinearMap.proj (R := k) (φ := fun _ => k) 1)
  let e : S02 h hq ≃ₗ[k] K :=
    { toFun := fun m => ⟨eM h k m, m.2⟩
      invFun := fun x => ⟨(eM h k).symm x, by
        change eM h k ((eM h k).symm x) 1 = 0
        rw [LinearEquiv.apply_symm_apply]; exact x.2⟩
      map_add' := fun x y => Subtype.ext (map_add (eM h k) _ _)
      map_smul' := fun c x => Subtype.ext (map_smul (eM h k) c _)
      left_inv := fun m => Subtype.ext ((eM h k).symm_apply_apply _)
      right_inv := fun x => Subtype.ext ((eM h k).apply_symm_apply _) }
  rw [e.finrank_eq]
  have hr := LinearMap.finrank_range_add_finrank_ker (LinearMap.proj (R := k)
    (φ := fun _ : Fin 3 => k) 1)
  have hsurj : LinearMap.range (LinearMap.proj (R := k) (φ := fun _ : Fin 3 => k) 1) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro c
    exact ⟨Pi.single 1 c, by simp⟩
  rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hr
  exact (by omega : Module.finrank k (LinearMap.ker (LinearMap.proj (R := k)
    (φ := fun _ : Fin 3 => k) 1)) = 2)

include hq in
theorem M_generated_finrank : Module.finrank k (Submodule.span (Uk k) {u₀M k h}) = 2 := by
  rw [span_u₀M hq h, finrank_S02 hq h]

end M

/-- **Main theorem**: the counterexample to Sawin's Proposition 3. -/
theorem main : MainStatement :=
  ⟨wlatStable, fun _ _ _ h2 hq h => ⟨M_noWeylFiltration h2 hq h, M_noWeylFiltration_res h2 hq h⟩⟩

theorem restriction : RestrictionStatement :=
  fun k _ _ _ _ _ h => h.restrict (Ures k)

theorem intermediate : IntermediateStatement :=
  fun _ _ _ h2 hq h => ⟨M_not_iso_weyl_two h2 hq h, M_generated_finrank hq h⟩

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

/-- Over Sawin's `ℚ[q̂] = ℚ(i)`, `W ⊗_A ℚ[q̂]` has no Weyl filtration, as a `U_k`-module or as a
`U_k^res`-module. -/
theorem sawin_field :
    ¬ HasWeylFiltration (Uk (CyclotomicField 4 ℚ)) (CyclotomicField 4 ℚ ⊗[A] Wmod wlatStable)
        (WeylK (CyclotomicField 4 ℚ)) ∧
      ¬ HasWeylFiltration (Ures (CyclotomicField 4 ℚ)) (CyclotomicField 4 ℚ ⊗[A] Wmod wlatStable)
        (WeylK (CyclotomicField 4 ℚ)) :=
  main.2 _ two_ne_zero (by rw [algebraQi_q, ζ₄_sq]) wlatStable

end SawinProp3

#print axioms SawinProp3.main
#print axioms SawinProp3.intermediate
#print axioms SawinProp3.restriction
#print axioms SawinProp3.wlatFree_holds
#print axioms SawinProp3.wlatGenericFiber_holds
#print axioms SawinProp3.weylGeneric_holds
#print axioms SawinProp3.weylLatticeSpec_holds
#print axioms SawinProp3.quantumIntegerSpec_holds
#print axioms SawinProp3.sawin_field
