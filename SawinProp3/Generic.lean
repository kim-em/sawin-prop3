module

public import SawinProp3.Basic

/-! The generic Weyl module `W^2_q` and the lattice `W`. -/

@[expose] public section

open LaurentPolynomial Matrix

namespace SawinProp3

theorem algebraMap_T_two : algebraMap A Kf (T 2) = q ^ 2 := by
  rw [algebraMap_T_Kf]; norm_cast

theorem algebraMap_T_neg_two : algebraMap A Kf (T (-2)) = q⁻¹ ^ 2 := by
  rw [algebraMap_T_Kf, inv_pow, ← zpow_natCast, ← _root_.zpow_neg]; norm_cast

/-- `[2]` as an element of `A`. -/
noncomputable def q2A : A := T 1 + T (-1)

theorem algebraMap_q2A : algebraMap A Kf q2A = qint 2 := by
  rw [q2A, map_add, algebraMap_T_Kf, algebraMap_T_Kf, qint_two, zpow_one, _root_.zpow_neg_one]

theorem Emat_sq : Emat ^ 2 = !![0, 0, qint 2; 0, 0, 0; 0, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Emat, sq, Matrix.mul_apply, Fin.sum_univ_three]

theorem Fmat_sq : Fmat ^ 2 = !![0, 0, 0; 0, 0, 0; qint 2, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Fmat, sq, Matrix.mul_apply, Fin.sum_univ_three]

theorem Emat_cube : Emat ^ 3 = 0 := by
  rw [pow_succ, Emat_sq]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Emat, Matrix.mul_apply, Fin.sum_univ_three]

theorem Fmat_cube : Fmat ^ 3 = 0 := by
  rw [pow_succ, Fmat_sq]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Fmat, Matrix.mul_apply, Fin.sum_univ_three]

theorem genMat_E0 : genMat (.E 0) = 1 := by simp [genMat, qfact]
theorem genMat_F0 : genMat (.F 0) = 1 := by simp [genMat, qfact]
theorem genMat_E1 : genMat (.E 1) = Emat := by simp [genMat, qfact_one]
theorem genMat_F1 : genMat (.F 1) = Fmat := by simp [genMat, qfact_one]

theorem genMat_E2 : genMat (.E 2) = !![0, 0, 1; 0, 0, 0; 0, 0, 0] := by
  rw [genMat, Emat_sq, qfact_two]
  have := qint_two_ne_zero
  ext i j; fin_cases i <;> fin_cases j <;> simp [this]

theorem genMat_F2 : genMat (.F 2) = !![0, 0, 0; 0, 0, 0; 1, 0, 0] := by
  rw [genMat, Fmat_sq, qfact_two]
  have := qint_two_ne_zero
  ext i j; fin_cases i <;> fin_cases j <;> simp [this]

theorem genMat_E3 (r : ℕ) : genMat (.E (r + 3)) = 0 := by
  rw [genMat, pow_add, pow_three, ← pow_three, Emat_cube]; simp

theorem genMat_F3 (r : ℕ) : genMat (.F (r + 3)) = 0 := by
  rw [genMat, pow_add, pow_three, ← pow_three, Fmat_cube]; simp

theorem weylGeneric : WeylGenericStatement := by
  have hq := q_ne_zero
  have hs := q_sub_q_inv_ne_zero
  refine ⟨hs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Kmat, Kinvmat, hq]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Kmat, Kinvmat, hq]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Kmat, Kinvmat, Emat, Matrix.mul_apply, Fin.sum_univ_three]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Kmat, Kinvmat, Fmat, Matrix.mul_apply, Fin.sum_univ_three]
  · have hk : (q - q⁻¹)⁻¹ * (q ^ 2 - q⁻¹ ^ 2) = q + q⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul₀ hs]; ring
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Kmat, Kinvmat, Emat, Fmat, qint_two, mul_sub] <;>
      first
        | linear_combination hk
        | linear_combination -hk
  · ext i; fin_cases i <;> simp [ρq, genMat_E1, Emat, v, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
  · ext i; fin_cases i <;> simp [ρq, genMat, Kmat, v]
  · ext i; fin_cases i <;> simp [ρq, genMat_F1, Fmat, v, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
  · ext i; fin_cases i <;> simp [ρq, genMat_F2, v, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]

/-! ## The lattice -/

/-- The matrices of the generators on `W` in the basis `u`; all entries lie in `A`. -/
noncomputable def AMat : Gen → Matrix (Fin 3) (Fin 3) A
  | .E 0 => 1
  | .E 1 => !![0, 1, 0; 0, 0, q2A; 0, 0, 0]
  | .E 2 => !![0, 0, 1; 0, 0, 0; 0, 0, 0]
  | .E (_ + 3) => 0
  | .F 0 => 1
  | .F 1 => !![0, 0, 0; q2A, 0, 0; 0, 1, 0]
  | .F 2 => !![0, 0, 0; 0, 0, 0; 1, 0, 0]
  | .F (_ + 3) => 0
  | .K => Matrix.diagonal ![T 2, 1, T (-2)]
  | .Kinv => Matrix.diagonal ![T (-2), 1, T 2]

/-- Coordinates in the basis `u`. -/
noncomputable def ι : (Fin 3 → A) →ₗ[A] (Fin 3 → Kf) := Fintype.linearCombination A u

theorem ι_apply (a : Fin 3 → A) :
    ι a = ![algebraMap A Kf (a 0), algebraMap A Kf (a 1) * (qint 2)⁻¹, algebraMap A Kf (a 2)] := by
  ext j; fin_cases j <;>
    simp [ι, Fintype.linearCombination_apply, Fin.sum_univ_three, u, v, Algebra.smul_def]

theorem ρq_ι (g : Gen) (a : Fin 3 → A) : ρq g (ι a) = ι (AMat g *ᵥ a) := by
  have h2 := qint_two_ne_zero
  have hq := q_ne_zero
  rw [ι_apply, ι_apply, ρq, Matrix.toLin'_apply]
  rcases g with r | r | _ | _
  · rcases r with _ | _ | _ | r
    · rw [genMat_E0]; simp [AMat]
    · rw [genMat_E1]
      ext j; fin_cases j <;>
        simp [AMat, Emat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, algebraMap_q2A] <;> field_simp
    · rw [genMat_E2]
      ext j; fin_cases j <;> simp [AMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · rw [genMat_E3]; ext j; fin_cases j <;> simp [AMat]
  · rcases r with _ | _ | _ | r
    · rw [genMat_F0]; simp [AMat]
    · rw [genMat_F1]
      ext j; fin_cases j <;>
        simp [AMat, Fmat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, algebraMap_q2A] <;> field_simp
    · rw [genMat_F2]
      ext j; fin_cases j <;> simp [AMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · rw [genMat_F3]; ext j; fin_cases j <;> simp [AMat]
  · ext j; fin_cases j <;>
      simp [genMat, AMat, Kmat, Matrix.mulVec_diagonal, algebraMap_T_two, algebraMap_T_neg_two] <;> ring
  · ext j; fin_cases j <;>
      simp [genMat, AMat, Kinvmat, Matrix.mulVec_diagonal, algebraMap_T_two, algebraMap_T_neg_two] <;> ring

theorem Wlat_eq_range : Wlat = LinearMap.range ι := by
  rw [Wlat, ι, Fintype.range_linearCombination]

theorem wlatStable : WlatStable := by
  intro g x hx
  rw [Wlat_eq_range] at hx ⊢
  obtain ⟨a, rfl⟩ := hx
  exact ⟨AMat g *ᵥ a, (ρq_ι g a).symm⟩

theorem ι_injective : Function.Injective ι := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  rw [ι_apply] at ha
  have hinj := IsFractionRing.injective A Kf
  have h2 := qint_two_ne_zero
  have h0 := congrFun ha 0
  have h1 := congrFun ha 1
  have h2' := congrFun ha 2
  simp [h2] at h0 h1 h2'
  ext j; fin_cases j <;> simp [h0, h1, h2']

theorem u_linearIndependent_A : LinearIndependent A u := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have := ι_injective (a₁ := c) (a₂ := 0) (by
    rw [map_zero, ι, Fintype.linearCombination_apply]; exact hc)
  intro i; exact congrFun this i

theorem u_linearIndependent_Kf : LinearIndependent Kf u := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h2 := qint_two_ne_zero
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  have h2' := congrFun hc 2
  simp [Fin.sum_univ_three, u, v, h2] at h0 h1 h2'
  fin_cases i <;> simp [h0, h1, h2']

theorem u_span_Kf : Submodule.span Kf (Set.range u) = ⊤ := by
  have h2 := qint_two_ne_zero
  rw [eq_top_iff, ← (Pi.basisFun Kf (Fin 3)).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  have hv : ∀ j, v j ∈ Submodule.span Kf (Set.range u) := by
    intro j
    fin_cases j
    · exact Submodule.subset_span ⟨0, rfl⟩
    · have : v 1 = qint 2 • u 1 := by simp [u, smul_smul, h2]
      simp only [Fin.mk_one, Fin.isValue]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
    · exact Submodule.subset_span ⟨2, rfl⟩
  simpa [v] using hv i

/-- The `A`-basis of `W` given by `u`. -/
noncomputable def bW : Module.Basis (Fin 3) A Wlat := Module.Basis.span u_linearIndependent_A

theorem bW_apply (i : Fin 3) : (bW i : Fin 3 → Kf) = u i := congrArg Subtype.val (Module.Basis.span_apply _ i)

/-- The `ℚ(q)`-basis of `W^2_q` given by `u`. -/
noncomputable def bKf : Module.Basis (Fin 3) Kf (Fin 3 → Kf) :=
  Module.Basis.mk u_linearIndependent_Kf u_span_Kf.ge

theorem wlatFree : WlatFreeStatement := by
  refine ⟨⟨bW, bW_apply⟩, u_linearIndependent_Kf, u_span_Kf, ?_⟩
  let b' := Algebra.TensorProduct.basis Kf bW
  have : LinearMap.liftBaseChange Kf Wlat.subtype = (b'.equiv bKf (Equiv.refl _)).toLinearMap := by
    apply b'.ext
    intro i
    rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply]
    simp [b', Algebra.TensorProduct.basis_apply, bKf, bW_apply]
  rw [this]
  exact (b'.equiv bKf (Equiv.refl _)).bijective

end SawinProp3
