module

public import Mathlib
public import TauCeti.QuantumGroups.UqSl2.ClassicalSpecialization.Basic

/-!
# The ladder matrices over a field

Facts about Tau Ceti's integral ladder matrices `TauCeti.UqSl2.ladderMatrixE n`, `ladderMatrixF n`
and the diagonal matrices of `K_y`, mapped to a field `K` that is a `ℤ[v, v⁻¹]`-algebra. They are
used in `SawinProp3/Statement.lean` to check the defining relations of the generic Weyl module, so
this file does not depend on it.

The ladder vector `vec n j` is the `j`-th standard basis vector of `K^{n+1}` for `0 ≤ j ≤ n`, and
`0` otherwise; this makes the action formulas uniform in `j : ℤ`.
-/

@[expose] public section

open LaurentPolynomial Matrix TauCeti TauCeti.UqSl2

namespace SawinProp3.Ladder

variable {K : Type*} [Field K] [Algebra ℤ[T;T⁻¹] K] (n : ℕ)

/-- The matrix of `E` on `K^{n+1}`. -/
noncomputable abbrev matE : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  (ladderMatrixE n).map (algebraMap ℤ[T;T⁻¹] K)

/-- The matrix of `F` on `K^{n+1}`. -/
noncomputable abbrev matF : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  (ladderMatrixF n).map (algebraMap ℤ[T;T⁻¹] K)

/-- The matrix of `K_y` on `K^{n+1}`: `v_j ↦ v^{y(n-2j)} v_j`. -/
noncomputable abbrev matK (y : ℤ) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.diagonal fun j => algebraMap ℤ[T;T⁻¹] K (T (y * ((n : ℤ) - 2 * j)))

/-- The ladder vector `v_j`, zero unless `0 ≤ j ≤ n`. -/
noncomputable def vec (j : ℤ) : Fin (n + 1) → K := fun i => if (i : ℤ) = j then 1 else 0

omit [Algebra ℤ[T;T⁻¹] K] in
theorem vec_fin (j : Fin (n + 1)) : vec (K := K) n (j : ℤ) = Pi.single j 1 := by
  ext i
  simp only [vec, Pi.single_apply, Nat.cast_inj, Fin.val_inj]

omit [Algebra ℤ[T;T⁻¹] K] in
theorem vec_eq_zero {j : ℤ} (h : j < 0 ∨ n < j) : vec (K := K) n j = 0 := by
  ext i
  have := i.isLt
  simp only [vec, Pi.zero_apply, ite_eq_right_iff, one_ne_zero, imp_false]
  omega

omit [Algebra ℤ[T;T⁻¹] K] in
theorem mulVec_vec (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (j : ℤ) (i : Fin (n + 1)) :
    (M *ᵥ vec n j) i = if h : 0 ≤ j ∧ j ≤ n then M i ⟨j.toNat, by omega⟩ else 0 := by
  split_ifs with h
  · have : vec (K := K) n j = Pi.single ⟨j.toNat, by omega⟩ 1 := by
      rw [← vec_fin]; congr 1; simp; omega
    rw [this, Matrix.mulVec_single_one]
    rfl
  · rw [vec_eq_zero n (by omega), Matrix.mulVec_zero, Pi.zero_apply]

theorem matE_vec (j : ℤ) :
    matE (K := K) n *ᵥ vec n j =
      algebraMap ℤ[T;T⁻¹] K (laurentQuantumInteger (n - j + 1)) • vec n (j - 1) := by
  ext i
  rw [mulVec_vec, Pi.smul_apply, vec, smul_eq_mul]
  split_ifs with h h1 h1 <;> simp_all [Matrix.map_apply, ladderMatrixE_apply]
  · rw [ite_eq_left (by omega)]; congr 2; omega
  · rw [ite_eq_right (by omega), map_zero]
  · have : j = n + 1 := by omega
    subst this; simp [laurentQuantumInteger_zero]

theorem matF_vec (j : ℤ) :
    matF (K := K) n *ᵥ vec n j =
      algebraMap ℤ[T;T⁻¹] K (laurentQuantumInteger (j + 1)) • vec n (j + 1) := by
  ext i
  rw [mulVec_vec, Pi.smul_apply, vec, smul_eq_mul]
  split_ifs with h h1 h1 <;> simp_all [Matrix.map_apply, ladderMatrixF_apply]
  · rw [ite_eq_left (by omega)]
  · rw [ite_eq_right (by omega), map_zero]
  · have : j = -1 := by omega
    subst this; simp [laurentQuantumInteger_zero]

theorem matK_vec (y j : ℤ) :
    matK (K := K) n y *ᵥ vec n j = algebraMap ℤ[T;T⁻¹] K (T (y * ((n : ℤ) - 2 * j))) • vec n j := by
  ext i
  rw [Matrix.mulVec_diagonal, Pi.smul_apply, vec, smul_eq_mul]
  split_ifs with h
  · rw [h]
  · simp

omit [Algebra ℤ[T;T⁻¹] K] in
/-- Two endomorphisms of `K^{n+1}` agreeing on the ladder vectors `v_j`, `0 ≤ j ≤ n`, are equal. -/
theorem end_ext {f g : Module.End K (Fin (n + 1) → K)}
    (h : ∀ j : Fin (n + 1), f (vec n j) = g (vec n j)) : f = g :=
  (Pi.basisFun K (Fin (n + 1))).ext fun j => by
    simpa only [Pi.basisFun_apply, vec_fin] using h j

theorem toLin'_E (j : ℤ) :
    Matrix.toLin' (matE (K := K) n) (vec n j) =
      algebraMap ℤ[T;T⁻¹] K (laurentQuantumInteger (n - j + 1)) • vec n (j - 1) := by
  rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply, matE_vec]

theorem toLin'_F (j : ℤ) :
    Matrix.toLin' (matF (K := K) n) (vec n j) =
      algebraMap ℤ[T;T⁻¹] K (laurentQuantumInteger (j + 1)) • vec n (j + 1) := by
  rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply, matF_vec]

theorem toLin'_K (y j : ℤ) :
    Matrix.toLin' (matK (K := K) n y) (vec n j) =
      algebraMap ℤ[T;T⁻¹] K (T (y * ((n : ℤ) - 2 * j))) • vec n j := by
  rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply, matK_vec]

omit [Algebra ℤ[T;T⁻¹] K] in
theorem toLin'_diagonal_vec (d : Fin (n + 1) → K) (j : Fin (n + 1)) :
    Matrix.toLin' (Matrix.diagonal d) (vec n j) = d j • vec n j := by
  rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply]
  ext i
  simp only [Matrix.mulVec_diagonal, Pi.smul_apply, vec, smul_eq_mul]
  split_ifs with h
  · rw [Nat.cast_inj, Fin.val_inj] at h; rw [h]
  · simp

/-! ### The relations -/

omit [Algebra ℤ[T;T⁻¹] K] in
theorem T_mul_mul_T (c : ℤ[T;T⁻¹]) (a b : ℤ) : T a * (c * T b) = T (a + b) * c := by
  rw [mul_left_comm, ← T_add, mul_comm]

theorem matK_zero : Matrix.toLin' (matK (K := K) n 0) = 1 := by
  simp [matK]
  rfl

theorem matK_mul (y z : ℤ) :
    Matrix.toLin' (matK (K := K) n y) * Matrix.toLin' (matK n z) =
      Matrix.toLin' (matK n (y + z)) := by
  refine end_ext n fun j => ?_
  simp only [mul_apply_eq_comp, map_smul, toLin'_K, smul_smul, ← map_mul, ← T_add]
  congr 3
  ring_nf

theorem conj_E (y : ℤ) :
    Matrix.toLin' (matK (K := K) n y) * Matrix.toLin' (matE n) * Matrix.toLin' (matK n (-y)) =
      algebraMap ℤ[T;T⁻¹] K (T (2 * y)) • Matrix.toLin' (matE n) := by
  refine end_ext n fun j => ?_
  simp only [mul_apply_eq_comp, LinearMap.smul_apply, map_smul, toLin'_K, toLin'_E, smul_smul,
    ← map_mul, T_mul_mul_T]
  congr 3
  ring_nf

theorem conj_F (y : ℤ) :
    Matrix.toLin' (matK (K := K) n y) * Matrix.toLin' (matF n) * Matrix.toLin' (matK n (-y)) =
      algebraMap ℤ[T;T⁻¹] K (T (-(2 * y))) • Matrix.toLin' (matF n) := by
  refine end_ext n fun j => ?_
  simp only [mul_apply_eq_comp, LinearMap.smul_apply, map_smul, toLin'_K, toLin'_F, smul_smul,
    ← map_mul, T_mul_mul_T]
  congr 3
  ring_nf

/-- `E F - F E = (K - K⁻¹) / (v - v⁻¹)` on `K^{n+1}`, when `v - v⁻¹ ≠ 0`. -/
theorem comm_EF (hv : laurentParameter K - (laurentParameter K)⁻¹ ≠ 0) :
    Matrix.toLin' (matE (K := K) n) * Matrix.toLin' (matF n) -
        Matrix.toLin' (matF n) * Matrix.toLin' (matE n) =
      (laurentParameter K - (laurentParameter K)⁻¹)⁻¹ •
        (Matrix.toLin' (matK n 1) - Matrix.toLin' (matK n (-1))) := by
  let u : Kˣ := Units.mk0 (laurentParameter K) (laurentParameter_ne_zero K)
  have hev (p : ℤ[T;T⁻¹]) : algebraMap ℤ[T;T⁻¹] K p = laurentEval u p :=
    DFunLike.congr_fun (laurentEval_unique u (algebraMap ℤ[T;T⁻¹] K).toIntAlgHom
      (laurentParameter_def K).symm) p
  have hu : (u : K) - (u : K)⁻¹ ≠ 0 := hv
  have hq (r : ℤ) : algebraMap ℤ[T;T⁻¹] K (laurentQuantumInteger r) =
      quantumInteger (laurentParameter K) r := by
    rw [hev, laurentEval_laurentQuantumInteger hu]; rfl
  refine end_ext n fun j => ?_
  simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply, map_smul, toLin'_K,
    toLin'_E, toLin'_F, smul_smul, ← sub_smul, hq, algebraMap_T_eq_laurentParameter_zpow]
  have h := quantumInteger_sub (laurentParameter K) ((n : ℤ) - j) j
  rw [quantumInteger_def] at h
  rw [show (j : ℤ) + 1 - 1 = j by ring, show (j : ℤ) - 1 + 1 = j by ring, ← sub_smul]
  congr 1
  rw [show (n : ℤ) - (j + 1) + 1 = n - j by ring, mul_comm (quantumInteger _ ((j : ℤ) + 1)), ← h,
    div_eq_inv_mul]
  congr 2 <;> ring_nf

end SawinProp3.Ladder
