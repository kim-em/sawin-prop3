module

public import SawinProp3.Weyl

/-!
# The lattice `W ⊆ W^2_q`

Every element of `U_A` acts on `W`, in the coordinates of the basis `u`, by a matrix with entries
in `A` (`exists_hasMat`). This gives `WlatStable`, and the matrices of the generators used later.
-/

@[expose] public section

open LaurentPolynomial Matrix TauCeti TauCeti.QuantizedEnvelopingAlgebra

namespace SawinProp3

theorem algebraMap_T_two : algebraMap A Kf (T 2) = q ^ 2 := by
  rw [algebraMap_T_Kf]; norm_cast

theorem algebraMap_T_neg_two : algebraMap A Kf (T (-2)) = q⁻¹ ^ 2 := by
  rw [algebraMap_T_Kf, inv_pow, ← zpow_natCast, ← _root_.zpow_neg]; norm_cast

/-- `[2]` as an element of `A`. -/
noncomputable def q2A : A := T 1 + T (-1)

theorem algebraMap_q2A : algebraMap A Kf q2A = qint 2 := by
  rw [q2A, map_add, algebraMap_T_Kf, algebraMap_T_Kf, qint_two, zpow_one, _root_.zpow_neg_one]

/-! ### The matrices of `E` and `F` on `W^2_q` -/

/-- `E` on `W^2_q`: `E v₁ = [2] v₀`, `E v₂ = v₁`. -/
noncomputable def Emat : Matrix (Fin 3) (Fin 3) Kf := !![0, qint 2, 0; 0, 0, 1; 0, 0, 0]

/-- `F` on `W^2_q`: `F v₀ = v₁`, `F v₁ = [2] v₂`. -/
noncomputable def Fmat : Matrix (Fin 3) (Fin 3) Kf := !![0, 0, 0; 1, 0, 0; 0, qint 2, 0]

theorem ladderE_two : (UqSl2.ladderMatrixE 2).map (algebraMap A Kf) = Emat := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Emat, algebraMap_laurentQuantumInteger]

theorem ladderF_two : (UqSl2.ladderMatrixF 2).map (algebraMap A Kf) = Fmat := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Fmat, algebraMap_laurentQuantumInteger]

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

/-- `E^(r) = E^r / [r]!` on `W^2_q`. -/
noncomputable def EM (r : ℕ) : Matrix (Fin 3) (Fin 3) Kf := (qfact r)⁻¹ • Emat ^ r

/-- `F^(r) = F^r / [r]!` on `W^2_q`. -/
noncomputable def FM (r : ℕ) : Matrix (Fin 3) (Fin 3) Kf := (qfact r)⁻¹ • Fmat ^ r

theorem EM_zero : EM 0 = 1 := by simp [EM, qfact]
theorem FM_zero : FM 0 = 1 := by simp [FM, qfact]
theorem EM_one : EM 1 = Emat := by simp [EM, qfact_one]
theorem FM_one : FM 1 = Fmat := by simp [FM, qfact_one]

theorem EM_two : EM 2 = !![0, 0, 1; 0, 0, 0; 0, 0, 0] := by
  rw [EM, Emat_sq, qfact_two]
  have := qint_two_ne_zero
  ext i j; fin_cases i <;> fin_cases j <;> simp [this]

theorem FM_two : FM 2 = !![0, 0, 0; 0, 0, 0; 1, 0, 0] := by
  rw [FM, Fmat_sq, qfact_two]
  have := qint_two_ne_zero
  ext i j; fin_cases i <;> fin_cases j <;> simp [this]

theorem EM_three (r : ℕ) : EM (r + 3) = 0 := by
  rw [EM, pow_add, pow_three, ← pow_three, Emat_cube]; simp

theorem FM_three (r : ℕ) : FM (r + 3) = 0 := by
  rw [FM, pow_add, pow_three, ← pow_three, Fmat_cube]; simp

theorem Ediv_smul (r : ℕ) (w : WeylQ 2) : (Ediv r : Uv) • w = Matrix.toLin' (EM r) w := by
  rw [Ediv_coe, weylQ_smul_def, weylRep_quantumDividedPower, weylRep, lift_e, EM,
    map_smul, Matrix.toLin'_apply', Matrix.mulVecLin_pow, qfact_eq_quantumFactorial]
  simp only [weylTuple, GeneratorTuple.ofSerre_toGeneratorTuple]
  change ((quantumFactorial q r)⁻¹ • Matrix.toLin' ((UqSl2.ladderMatrixE 2).map _) ^ r) w = _
  rw [ladderE_two, Matrix.toLin'_apply']

theorem Fdiv_smul (r : ℕ) (w : WeylQ 2) : (Fdiv r : Uv) • w = Matrix.toLin' (FM r) w := by
  rw [Fdiv_coe, weylQ_smul_def, weylRep_quantumDividedPower, weylRep, lift_f, FM,
    map_smul, Matrix.toLin'_apply', Matrix.mulVecLin_pow, qfact_eq_quantumFactorial]
  simp only [weylTuple, GeneratorTuple.ofSerre_toGeneratorTuple]
  change ((quantumFactorial q r)⁻¹ • Matrix.toLin' ((UqSl2.ladderMatrixF 2).map _) ^ r) w = _
  rw [ladderF_two, Matrix.toLin'_apply']

/-! ### Coordinates in the basis `u` -/

/-- Coordinates in the basis `u`. -/
noncomputable def ι : (Fin 3 → A) →ₗ[A] WeylQ 2 := Fintype.linearCombination A u

theorem ι_apply (a : Fin 3 → A) :
    ι a = (![algebraMap A Kf (a 0), algebraMap A Kf (a 1) * (qint 2)⁻¹, algebraMap A Kf (a 2)] :
      Fin 3 → Kf) := by
  ext j; fin_cases j <;>
    simp [ι, Fintype.linearCombination_apply, Fin.sum_univ_three, u, v, vj, Algebra.smul_def]

theorem ι_coord (a : Fin 3 → A) (j : Fin 3) :
    (ι a : Fin 3 → Kf) j =
      ![algebraMap A Kf (a 0), algebraMap A Kf (a 1) * (qint 2)⁻¹, algebraMap A Kf (a 2)] j := by
  rw [ι_apply]

/-- `x ∈ U_q` acts on `W` in the coordinates `ι` by the `A`-matrix `P`. -/
def HasMat (x : Uv) (P : Matrix (Fin 3) (Fin 3) A) : Prop := ∀ a, x • ι a = ι (P *ᵥ a)

theorem hasMat_mul {x y : Uv} {P Q : Matrix (Fin 3) (Fin 3) A} (hx : HasMat x P)
    (hy : HasMat y Q) : HasMat (x * y) (P * Q) := fun a => by
  rw [mul_smul, hy, hx, mulVec_mulVec]

theorem hasMat_add {x y : Uv} {P Q : Matrix (Fin 3) (Fin 3) A} (hx : HasMat x P)
    (hy : HasMat y Q) : HasMat (x + y) (P + Q) := fun a => by
  rw [add_smul, hx, hy, add_mulVec, map_add]

theorem hasMat_algebraMap (c : A) : HasMat (algebraMap A Uv c) (Matrix.scalar (Fin 3) c) :=
  fun a => by
    have : Matrix.scalar (Fin 3) c *ᵥ a = c • a := by
      ext j; simp [Matrix.scalar_apply, mulVec_diagonal]
    rw [algebraMap_smul, this, map_smul]

/-- An element acting diagonally on the basis `v_j` with eigenvalues in `A`. -/
theorem hasMat_diag {x : Uv} (c : Fin 3 → A)
    (hx : ∀ j : Fin 3, x • vj 2 j = algebraMap A Kf (c j) • vj 2 j) :
    HasMat x (Matrix.diagonal c) := by
  have hrep : weylRep 2 x = Matrix.toLin' (Matrix.diagonal fun j => algebraMap A Kf (c j)) :=
    Ladder.end_ext 2 fun j => by
      change x • wv 2 j = _
      rw [wv_fin, hx, ← wv_fin, Ladder.toLin'_diagonal_vec]
  intro a
  ext j
  rw [weylQ_smul_def, hrep]
  simp only [Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVec_diagonal]
  rw [ι_coord, ι_coord]
  fin_cases j <;> simp [mulVec_diagonal, mul_assoc]

theorem hasMat_Ediv (r : ℕ) : HasMat (Ediv r)
    (match r with
      | 0 => 1
      | 1 => !![0, 1, 0; 0, 0, q2A; 0, 0, 0]
      | 2 => !![0, 0, 1; 0, 0, 0; 0, 0, 0]
      | _ + 3 => 0) := by
  have h2 := qint_two_ne_zero
  intro a
  rw [Ediv_smul, ι_apply, ι_apply, Matrix.toLin'_apply', Matrix.mulVecLin_apply]
  rcases r with _ | _ | _ | r
  · rw [EM_zero]; simp
  · rw [EM_one]
    ext j; fin_cases j <;>
      simp [Emat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, algebraMap_q2A] <;> field_simp
  · rw [EM_two]
    ext j; fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · rw [EM_three]; ext j; fin_cases j <;> simp

theorem hasMat_Fdiv (r : ℕ) : HasMat (Fdiv r)
    (match r with
      | 0 => 1
      | 1 => !![0, 0, 0; q2A, 0, 0; 0, 1, 0]
      | 2 => !![0, 0, 0; 0, 0, 0; 1, 0, 0]
      | _ + 3 => 0) := by
  have h2 := qint_two_ne_zero
  intro a
  rw [Fdiv_smul, ι_apply, ι_apply, Matrix.toLin'_apply', Matrix.mulVecLin_apply]
  rcases r with _ | _ | _ | r
  · rw [FM_zero]; simp
  · rw [FM_one]
    ext j; fin_cases j <;>
      simp [Fmat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, algebraMap_q2A] <;> field_simp
  · rw [FM_two]
    ext j; fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · rw [FM_three]; ext j; fin_cases j <;> simp

theorem hasMat_k (y : ℤ) :
    HasMat (k D q y) (Matrix.diagonal fun j : Fin 3 => T (y * (2 - 2 * j))) :=
  hasMat_diag _ fun j => by rw [← wv_fin, k_smul_wv, algebraMap_T_Kf]; rfl

theorem hasMat_toralBinomial (y c : ℤ) (m : ℕ) : HasMat (toralBinomial D q q y c m)
    (Matrix.diagonal fun j : Fin 3 => signedLaurentQuantumBinomial (y * (2 - 2 * j) + c) m) :=
  hasMat_diag _ fun j => by
    rw [← wv_fin, toralBinomial_smul_of_k_smul_zpow D (k_smul_wv 2 y j) c
      (quantumFactorial_q_ne_zero m)]
    rfl

/-- Row `1` of the matrix is divisible by `[2]` outside the diagonal. -/
def GoodMat (P : Matrix (Fin 3) (Fin 3) A) : Prop := q2A ∣ P 1 0 ∧ q2A ∣ P 1 2

theorem goodMat_mul {P Q : Matrix (Fin 3) (Fin 3) A} (hP : GoodMat P) (hQ : GoodMat Q) :
    GoodMat (P * Q) := by
  simp only [GoodMat, Matrix.mul_apply, Fin.sum_univ_three]
  exact ⟨dvd_add (dvd_add (dvd_mul_of_dvd_left hP.1 _) (dvd_mul_of_dvd_right hQ.1 _))
      (dvd_mul_of_dvd_left hP.2 _),
    dvd_add (dvd_add (dvd_mul_of_dvd_left hP.1 _) (dvd_mul_of_dvd_right hQ.2 _))
      (dvd_mul_of_dvd_left hP.2 _)⟩

theorem goodMat_diagonal (c : Fin 3 → A) : GoodMat (Matrix.diagonal c) := by
  simp [GoodMat]

/-- Every element of `U_A` acts on `W` by an `A`-matrix, whose row `1` is divisible by `[2]` off
the diagonal. -/
theorem exists_hasMat {x : Uv} (hx : x ∈ UA) : ∃ P, HasMat x P ∧ GoodMat P := by
  refine integralForm_induction (fun _ r => ?_) (fun _ r => ?_) (fun y => ?_) (fun _ m => ?_)
    (fun y c m => ?_) (fun c => ?_) (fun x y ⟨P, hP, gP⟩ ⟨Q, hQ, gQ⟩ => ?_)
    (fun x y ⟨P, hP, gP⟩ ⟨Q, hQ, gQ⟩ => ?_) hx
  · refine ⟨_, hasMat_Ediv r, ?_⟩
    rcases r with _ | _ | _ | r <;> simp [GoodMat]
  · refine ⟨_, hasMat_Fdiv r, ?_⟩
    rcases r with _ | _ | _ | r <;> simp [GoodMat]
  · exact ⟨_, hasMat_k y, goodMat_diagonal _⟩
  · rw [simpleToralBinomial_eq]
    exact ⟨_, hasMat_toralBinomial 1 0 m, goodMat_diagonal _⟩
  · exact ⟨_, hasMat_toralBinomial y c m, goodMat_diagonal _⟩
  · exact ⟨_, hasMat_algebraMap c, by simp [GoodMat, Matrix.scalar_apply]⟩
  · exact ⟨_, hasMat_add hP hQ, by
      simp only [GoodMat, Matrix.add_apply]; exact ⟨dvd_add gP.1 gQ.1, dvd_add gP.2 gQ.2⟩⟩
  · exact ⟨_, hasMat_mul hP hQ, goodMat_mul gP gQ⟩

theorem Wlat_eq_range : Wlat = LinearMap.range ι := by
  rw [Wlat, ι, Fintype.range_linearCombination]

theorem smul_mem_Wlat {x : Uv} (hx : x ∈ UA) {w : WeylQ 2} (hw : w ∈ Wlat) : x • w ∈ Wlat := by
  obtain ⟨P, hP, -⟩ := exists_hasMat hx
  rw [Wlat_eq_range] at hw ⊢
  obtain ⟨a, rfl⟩ := hw
  exact ⟨P *ᵥ a, (hP a).symm⟩

theorem wlatStable : WlatStable := fun _ hx _ hw =>
  smul_mem_Wlat (subset_integralForm D Kf hx) hw

/-! ### `W` is free -/

theorem ι_injective : Function.Injective ι := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  have h2 := qint_two_ne_zero
  have hc : ∀ j, (ι a) j = 0 := fun j => by rw [ha]; rfl
  have h0 := hc 0
  have h1 := hc 1
  have h2' := hc 2
  rw [ι_coord] at h0 h1 h2'
  simp [h2] at h0 h1 h2'
  funext j; fin_cases j
  · exact h0
  · exact h1
  · exact h2'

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
  have hc' : (∑ i, c i • u i : Fin 3 → Kf) = 0 := hc
  have h0 := congrFun hc' 0
  have h1 := congrFun hc' 1
  have h2' := congrFun hc' 2
  simp [Fin.sum_univ_three, u, v, vj, h2] at h0 h1 h2'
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
  simpa [v, vj] using hv i

/-- The `A`-basis of `W` given by `u`. -/
noncomputable def bW : Module.Basis (Fin 3) A Wlat := Module.Basis.span u_linearIndependent_A

theorem bW_apply (i : Fin 3) : (bW i : WeylQ 2) = u i :=
  congrArg Subtype.val (Module.Basis.span_apply _ i)

/-- The `ℚ(q)`-basis of `W^2_q` given by `u`. -/
noncomputable def bKf : Module.Basis (Fin 3) Kf (WeylQ 2) :=
  Module.Basis.mk u_linearIndependent_Kf u_span_Kf.ge

theorem wlatFree : WlatFreeStatement :=
  ⟨⟨bW, bW_apply⟩, u_linearIndependent_Kf, u_span_Kf⟩

end SawinProp3
