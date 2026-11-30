module

public import SawinProp3.Generic
public import SawinProp3.Abstract

/-! The specialisation `M = k ⊗_A W` and its concrete model `k^3`. -/

@[expose] public section

open LaurentPolynomial Matrix TensorProduct

namespace SawinProp3

/-! ## Generated submodules and isomorphisms -/

section General

variable {k : Type*} [Field k] {V V' : Type*} [AddCommGroup V] [Module k V]
  [AddCommGroup V'] [Module k V']

theorem generated_isSubmod (ρ : Gen → Module.End k V) (x : V) :
    IsSubmod ρ (generated ρ x) := by
  intro g y hy
  rw [generated, Submodule.mem_sInf] at hy ⊢
  intro S hS
  exact hS.1 g y (hy S hS)

theorem mem_generated (ρ : Gen → Module.End k V) (x : V) : x ∈ generated ρ x := by
  rw [generated, Submodule.mem_sInf]
  exact fun S hS => hS.2

theorem generated_le (ρ : Gen → Module.End k V) {x : V} {S : Submodule k V}
    (hS : IsSubmod ρ S) (hx : x ∈ S) : generated ρ x ≤ S :=
  sInf_le ⟨hS, hx⟩

theorem generated_map (ρ : Gen → Module.End k V) (σ : Gen → Module.End k V') (e : V ≃ₗ[k] V')
    (he : ∀ g x, e (ρ g x) = σ g (e x)) (x : V) :
    generated σ (e x) = (generated ρ x).map e.toLinearMap := by
  apply le_antisymm
  · apply generated_le
    · rintro g _ ⟨y, hy, rfl⟩
      exact ⟨ρ g y, generated_isSubmod ρ x g y hy, he g y⟩
    · exact ⟨x, mem_generated ρ x, rfl⟩
  · rw [Submodule.map_le_iff_le_comap]
    apply generated_le
    · intro g y hy
      simp only [Submodule.mem_comap, LinearEquiv.coe_coe] at hy ⊢
      rw [he]
      exact generated_isSubmod σ _ g _ hy
    · exact mem_generated σ (e x)

end General

variable (k : Type*) [Field k] [Algebra A k]

/-! ## The concrete model `k^3` -/

/-- The generators on `k^3`, by the matrices `AMat` specialised along `A → k`. -/
noncomputable def ρc (g : Gen) : Module.End k (Fin 3 → k) :=
  Matrix.toLin' ((AMat g).map (algebraMap A k))

variable {k}

section Concrete

variable (hq : algebraMap A k (T 1) ^ 2 = -1)
include hq

theorem alg_T_two : algebraMap A k (T 2) = -1 := by
  rw [algebraMap_T, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, hq]

theorem alg_T_neg_two : algebraMap A k (T (-2)) = -1 := by
  rw [algebraMap_T, show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, _root_.zpow_neg, zpow_natCast, hq]
  norm_num

theorem alg_q2A : algebraMap A k q2A = 0 := algebraMap_q2_eq_zero hq

theorem ρc_K_K (x : Fin 3 → k) : ρc k .K (ρc k .K x) = x := by
  ext j; fin_cases j <;>
    simp [ρc, AMat, Matrix.mulVec_diagonal, alg_T_two hq, alg_T_neg_two hq]

omit hq in
theorem ρc_E2_F2 : ρc k (.E 2) (ρc k (.F 2) (Pi.single 0 1)) = Pi.single 0 1 := by
  ext j; fin_cases j <;>
    simp [ρc, AMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem ρc_fix (x : Fin 3 → k) (h2 : (2 : k) ≠ 0) (h1 : ρc k (.E 1) x = 0)
    (h2' : ρc k (.E 2) x = 0) (hK : ρc k .K x = x) : x = 0 := by
  have e1 := congrFun h1 0
  have e2 := congrFun h2' 0
  have e3 := congrFun hK 0
  simp [ρc, AMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, alg_T_two hq] at e1 e2 e3
  have e3' : x 0 = 0 := by
    have : (2 : k) * x 0 = 0 := by linear_combination -e3
    simpa [h2] using this
  ext j; fin_cases j <;> simp [e1, e2, e3']

/-- The subspace `x₁ = 0`, i.e. the span of `u₀` and `u₂`. -/
noncomputable def S02 : Submodule k (Fin 3 → k) := LinearMap.ker (LinearMap.proj 1)

theorem S02_isSubmod : IsSubmod (ρc k) S02 := by
  intro g x hx
  simp only [S02, LinearMap.mem_ker, LinearMap.proj_apply] at hx ⊢
  rcases g with r | r | _ | _
  · rcases r with _ | _ | _ | r <;>
      simp [ρc, AMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hx, alg_q2A hq]
  · rcases r with _ | _ | _ | r <;>
      simp [ρc, AMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hx, alg_q2A hq]
  · simp [ρc, AMat, Matrix.mulVec_diagonal, hx]
  · simp [ρc, AMat, Matrix.mulVec_diagonal, hx]

theorem generated_ρc : generated (ρc k) (Pi.single 0 1) = S02 := by
  apply le_antisymm
  · exact generated_le _ (S02_isSubmod hq) (by simp [S02])
  · intro x hx
    simp only [S02, LinearMap.mem_ker, LinearMap.proj_apply] at hx
    have h0 := mem_generated (ρc k) (Pi.single 0 1)
    have h2 : (Pi.single 2 1 : Fin 3 → k) ∈ generated (ρc k) (Pi.single 0 1) := by
      have := generated_isSubmod (ρc k) (Pi.single 0 1) (.F 2) _ h0
      convert this using 1
      ext j; fin_cases j <;> simp [ρc, AMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have : x = x 0 • Pi.single 0 1 + x 2 • Pi.single 2 1 := by
      ext j; fin_cases j <;> simp [hx]
    rw [this]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h2)

omit hq [Algebra A k] in
theorem finrank_S02 : Module.finrank k (S02 (k := k)) = 2 := by
  have h := LinearMap.finrank_range_add_finrank_ker (LinearMap.proj (R := k)
    (φ := fun _ : Fin 3 => k) 1)
  have hr : LinearMap.range (LinearMap.proj (R := k) (φ := fun _ : Fin 3 => k) 1) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro c
    exact ⟨Pi.single 1 c, by simp⟩
  rw [hr, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h
  rw [S02]
  omega

end Concrete

/-! ## The isomorphism `k ⊗_A W ≅ k^3` -/

theorem ι_eq (c : Fin 3 → A) : ι c = (bW.equivFun.symm c : Fin 3 → Kf) := by
  simp [ι, Fintype.linearCombination_apply, Module.Basis.equivFun_symm_apply, bW_apply]

theorem bW_equivFun_ρW (h : WlatStable) (g : Gen) (w : Wlat) :
    bW.equivFun (ρW h g w) = AMat g *ᵥ bW.equivFun w := by
  apply ι_injective
  rw [← ρq_ι, ι_eq, ι_eq]
  simp only [LinearEquiv.symm_apply_apply]
  rfl

variable (k) in
/-- The `k`-linear identification `k ⊗_A W ≅ k^3` from the basis `u`. -/
noncomputable def eM : (k ⊗[A] Wlat) ≃ₗ[k] (Fin 3 → k) :=
  (Algebra.TensorProduct.basis k bW).equivFun

theorem eM_tmul (a : k) (w : Wlat) :
    eM k (a ⊗ₜ w) = a • fun j => algebraMap A k (bW.equivFun w j) := by
  ext j
  simp [eM, Module.Basis.equivFun_apply, Algebra.TensorProduct.basis_repr_tmul]

theorem eM_comm (h : WlatStable) (g : Gen) (x : k ⊗[A] Wlat) :
    eM k (ρM k h g x) = ρc k g (eM k x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a w =>
    rw [ρM, LinearMap.baseChange_tmul, eM_tmul, eM_tmul, map_smul, bW_equivFun_ρW]
    congr 1
    ext j
    rw [RingHom.map_mulVec]
    simp [ρc, Function.comp_def]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem eM_u₀M : eM k (u₀M k) = Pi.single 0 1 := by
  have : u₀M k = Algebra.TensorProduct.basis k bW 0 := by
    rw [Algebra.TensorProduct.basis_apply, u₀M]
    congr 1
    exact Subtype.ext (bW_apply 0).symm
  rw [this, eM]
  ext j
  rw [Module.Basis.equivFun_self]
  fin_cases j <;> simp

end SawinProp3

namespace SawinProp3

theorem weylFormulaConsistency : WeylFormulaConsistency := by
  have h2 := qint_two_ne_zero
  have hq := q_ne_zero
  have hq2A : algebraMap A Kf (T 1 + T (-1)) = qint 2 := algebraMap_q2A
  intro g
  rcases g with r | r | _ | _
  · rcases r with _ | _ | _ | r
    · rw [ρq, genMat_E0]; simp only [weyl]; congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp
    · rw [ρq, genMat_E1]; simp only [weyl]; congr 1
      ext i j; fin_cases i <;> fin_cases j <;> simp [laurentQuantumInteger_two, Emat, hq2A]
    · rw [ρq, genMat_E2]; simp only [weyl]; congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp
    · rw [ρq, genMat_E3]; simp only [weyl, map_zero]
      ext i j; fin_cases i <;> fin_cases j <;> simp
  · rcases r with _ | _ | _ | r
    · rw [ρq, genMat_F0]; simp only [weyl]; congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp
    · rw [ρq, genMat_F1]; simp only [weyl]; congr 1
      ext i j; fin_cases i <;> fin_cases j <;> simp [laurentQuantumInteger_two, Fmat, hq2A]
    · rw [ρq, genMat_F2]; simp only [weyl]; congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp
    · rw [ρq, genMat_F3]; simp only [weyl, map_zero]
      ext i j; fin_cases i <;> fin_cases j <;> simp
  · rw [ρq, genMat, Kmat]; simp only [weyl]; congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [algebraMap_T_two, algebraMap_T_neg_two]
  · rw [ρq, genMat, Kinvmat]; simp only [weyl]; congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [algebraMap_T_two, algebraMap_T_neg_two]

theorem wlatGenericFiber : WlatGenericFiber := by
  intro h g x
  induction x using TensorProduct.inductionOn with
  | tmul a w =>
    simp only [LinearMap.baseChange_tmul, LinearMap.liftBaseChange_tmul, Submodule.subtype_apply,
      map_smul]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

end SawinProp3
