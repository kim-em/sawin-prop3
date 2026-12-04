module

public import SawinProp3.Generic
public import SawinProp3.Abstract

/-!
# The specialisations `M = k ⊗_A W` and `W^n_k = k ⊗_A W^n_A`

`M` is identified with `k^3` through the basis `1 ⊗ u_j`; an element of `U_A` acting on `W` by
the `A`-matrix `P` acts on `k^3` by `P` specialised along `A → k`.
-/

@[expose] public section

open LaurentPolynomial Matrix TensorProduct TauCeti TauCeti.QuantizedEnvelopingAlgebra

namespace SawinProp3

/-! ### The base-change action -/

section BaseChange

variable {k : Type*} [CommRing k] [Algebra A k] {B : Type*} [Semiring B] [Algebra A B]
  {N : Type*} [AddCommMonoid N] [Module A N] [Module B N] [IsScalarTower A B N]

theorem tmul_smul_tmul (a c : k) (x : B) (w : N) :
    (a ⊗ₜ[A] x : k ⊗[A] B) • (c ⊗ₜ[A] w : k ⊗[A] N) = (a * c) ⊗ₜ (x • w) := by
  rw [baseChange_smul_def, baseChangeRep, Algebra.TensorProduct.lift_tmul, mul_apply_eq_comp,
    Algebra.ofId_apply, Module.algebraMap_end_apply, AlgHom.comp_apply]
  change a • LinearMap.baseChange k (Algebra.lsmul A A N x) (c ⊗ₜ w) = _
  rw [LinearMap.baseChange_tmul, Algebra.lsmul_coe, smul_tmul', smul_eq_mul]

theorem one_tmul_smul_tmul (x : B) (c : k) (w : N) :
    ((1 : k) ⊗ₜ[A] x : k ⊗[A] B) • (c ⊗ₜ[A] w : k ⊗[A] N) = c ⊗ₜ (x • w) := by
  rw [tmul_smul_tmul, one_mul]

theorem tmul_uk_smul (c : k) (x : B) (m : k ⊗[A] N) :
    (c ⊗ₜ[A] x : k ⊗[A] B) • m = c • (((1 : k) ⊗ₜ[A] x : k ⊗[A] B) • m) := by
  induction m using TensorProduct.inductionOn with
  | tmul a w => rw [tmul_smul_tmul, one_tmul_smul_tmul, smul_tmul', smul_eq_mul]
  | add x y hx hy => simp only [smul_add, hx, hy]

end BaseChange

/-- A `U_k`-submodule is stable under a subset `S` of `U_A` generating `U_A` as soon as it is
stable under `1 ⊗ S`; here we only need the converse direction for single elements. -/
theorem uk_smul_mem {k : Type*} [Field k] [Algebra A k] (N : Type*) [AddCommGroup N] [Module A N]
    [Module UA N] [IsScalarTower A UA N] (S : Submodule k (k ⊗[A] N))
    (hS : ∀ x : UA, ∀ m ∈ S, ((1 : k) ⊗ₜ[A] x : Uk k) • m ∈ S) (z : Uk k) {m : k ⊗[A] N}
    (hm : m ∈ S) : z • m ∈ S := by
  induction z using TensorProduct.inductionOn with
  | tmul c x => rw [tmul_uk_smul]; exact S.smul_mem c (hS x m hm)
  | add x y hx hy => rw [add_smul]; exact add_mem hx hy

/-! ### Scalars -/

section Scalars

variable {k : Type*} [Field k] [Algebra A k]

theorem algebraMap_q2_eq_zero (hq : algebraMap A k (T 1) ^ 2 = -1) :
    algebraMap A k (T 1 + T (-1)) = 0 := by
  have h1 : algebraMap A k (T 1) * algebraMap A k (T (-1)) = 1 := by
    rw [← map_mul, ← T_add]; simp
  rw [map_add]
  linear_combination (algebraMap A k (T (-1))) * hq - (algebraMap A k (T 1)) * h1

theorem alg_T_two (hq : algebraMap A k (T 1) ^ 2 = -1) : algebraMap A k (T 2) = -1 := by
  rw [algebraMap_T, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, hq]

theorem alg_T_neg_two (hq : algebraMap A k (T 1) ^ 2 = -1) : algebraMap A k (T (-2)) = -1 := by
  rw [algebraMap_T, show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, _root_.zpow_neg, zpow_natCast, hq]
  norm_num

theorem alg_q2A (hq : algebraMap A k (T 1) ^ 2 = -1) : algebraMap A k q2A = 0 :=
  algebraMap_q2_eq_zero hq

end Scalars

/-! ### The module `M = k ⊗_A W` -/

section M

variable (h : WlatStable)

/-- `W` as an `A`-module is the same whether viewed as `Wlat` or as the `U_A`-module `Wmod h`. -/
noncomputable def wmodEquiv : Wlat ≃ₗ[A] Wmod h where
  toFun w := ⟨w, (mem_integralFormSubmodule _ _).mpr w.2⟩
  invFun w := ⟨w, (mem_integralFormSubmodule _ _).mp w.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The `A`-basis `u` of `W`. -/
noncomputable def bWm : Module.Basis (Fin 3) A (Wmod h) := bW.map (wmodEquiv h)

theorem bWm_apply (i : Fin 3) : (bWm h i : WeylQ 2) = u i := by
  rw [bWm, Module.Basis.map_apply]; exact bW_apply i

theorem ι_equivFun (w : Wmod h) : ι ((bWm h).equivFun w) = w := by
  conv_rhs => rw [← (bWm h).sum_equivFun w]
  rw [ι, Fintype.linearCombination_apply, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Submodule.coe_smul_of_tower, bWm_apply]

theorem equivFun_smul {x : Uv} (hx : x ∈ UA) {P : Matrix (Fin 3) (Fin 3) A} (hP : HasMat x P)
    (w : Wmod h) : (bWm h).equivFun ((⟨x, hx⟩ : UA) • w : Wmod h) = P *ᵥ (bWm h).equivFun w := by
  apply ι_injective
  rw [ι_equivFun, ← hP, ι_equivFun]
  rfl

variable (k : Type*) [Field k] [Algebra A k]

/-- The `k`-linear identification `M = k ⊗_A W ≅ k^3` from the basis `u`. -/
noncomputable def eM : (k ⊗[A] Wmod h) ≃ₗ[k] (Fin 3 → k) :=
  (Algebra.TensorProduct.basis k (bWm h)).equivFun

variable {k}

theorem eM_tmul (a : k) (w : Wmod h) :
    eM h k (a ⊗ₜ w) = a • fun j => algebraMap A k ((bWm h).equivFun w j) := by
  ext j
  simp [eM, Module.Basis.equivFun_apply, Algebra.TensorProduct.basis_repr_tmul]

/-- An element of `U_A` acting on `W` by the matrix `P` acts on `M ≅ k^3` by `P` specialised. -/
theorem eM_smul {x : Uv} (hx : x ∈ UA) {P : Matrix (Fin 3) (Fin 3) A} (hP : HasMat x P)
    (m : k ⊗[A] Wmod h) :
    eM h k (((1 : k) ⊗ₜ[A] (⟨x, hx⟩ : UA) : Uk k) • m) = (P.map (algebraMap A k)) *ᵥ eM h k m := by
  induction m using TensorProduct.inductionOn with
  | tmul a w =>
    rw [one_tmul_smul_tmul, eM_tmul, eM_tmul, mulVec_smul, equivFun_smul h hx hP]
    congr 1
    ext j
    rw [RingHom.map_mulVec]
    rfl
  | add x y hx' hy' => rw [smul_add, map_add, map_add, hx', hy', mulVec_add]

theorem eM_u₀M : eM h k (u₀M k h) = Pi.single 0 1 := by
  have : u₀M k h = Algebra.TensorProduct.basis k (bWm h) 0 := by
    rw [Algebra.TensorProduct.basis_apply, u₀M]
    congr 1
    exact Subtype.ext (bWm_apply h 0).symm
  rw [this, eM]
  ext j
  rw [Module.Basis.equivFun_self]
  fin_cases j <;> simp

theorem finrank_M : Module.finrank k (k ⊗[A] Wmod h) = 3 := by
  rw [(eM h k).finrank_eq, Module.finrank_fin_fun]

instance : FiniteDimensional k (k ⊗[A] Wmod h) :=
  LinearEquiv.finiteDimensional (eM h k).symm

/-! The four generators used in the obstruction, and their matrices on `k^3`. -/

theorem Ediv_mem (r : ℕ) : (Ediv r : Uv) ∈ UA := (Ediv r).2
theorem Fdiv_mem (r : ℕ) : (Fdiv r : Uv) ∈ UA := (Fdiv r).2
theorem Kgen_mem : (Kgen : Uv) ∈ UA := Kgen.2

theorem hasMat_E1 : HasMat (Ediv 1) !![0, 1, 0; 0, 0, q2A; 0, 0, 0] := hasMat_Ediv 1
theorem hasMat_E2 : HasMat (Ediv 2) !![0, 0, 1; 0, 0, 0; 0, 0, 0] := hasMat_Ediv 2
theorem hasMat_F2 : HasMat (Fdiv 2) !![0, 0, 0; 0, 0, 0; 1, 0, 0] := hasMat_Fdiv 2
theorem hasMat_K : HasMat Kgen (Matrix.diagonal fun j : Fin 3 => T (1 * (2 - 2 * j))) := hasMat_k 1

theorem eM_E1 (m : k ⊗[A] Wmod h) :
    eM h k (((1 : k) ⊗ₜ[A] Ediv 1 : Uk k) • m) =
      (!![0, 1, 0; 0, 0, q2A; 0, 0, 0] : Matrix (Fin 3) (Fin 3) A).map (algebraMap A k) *ᵥ
        eM h k m :=
  eM_smul h (Ediv_mem 1) hasMat_E1 m

theorem eM_E2 (m : k ⊗[A] Wmod h) :
    eM h k (((1 : k) ⊗ₜ[A] Ediv 2 : Uk k) • m) =
      (!![0, 0, 1; 0, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) A).map (algebraMap A k) *ᵥ
        eM h k m :=
  eM_smul h (Ediv_mem 2) hasMat_E2 m

theorem eM_F2 (m : k ⊗[A] Wmod h) :
    eM h k (((1 : k) ⊗ₜ[A] Fdiv 2 : Uk k) • m) =
      (!![0, 0, 0; 0, 0, 0; 1, 0, 0] : Matrix (Fin 3) (Fin 3) A).map (algebraMap A k) *ᵥ
        eM h k m :=
  eM_smul h (Fdiv_mem 2) hasMat_F2 m

theorem eM_K (m : k ⊗[A] Wmod h) :
    eM h k (((1 : k) ⊗ₜ[A] Kgen : Uk k) • m) =
      (Matrix.diagonal fun j : Fin 3 => T (1 * (2 - 2 * j))).map (algebraMap A k) *ᵥ eM h k m :=
  eM_smul h Kgen_mem hasMat_K m

variable (hq : algebraMap A k (T 1) ^ 2 = -1)
include hq

theorem M_K_K (m : k ⊗[A] Wmod h) :
    ((1 : k) ⊗ₜ[A] Kgen : Uk k) • ((1 : k) ⊗ₜ[A] Kgen : Uk k) • m = m := by
  apply (eM h k).injective
  rw [eM_K, eM_K]
  ext j; fin_cases j <;>
    simp [Matrix.mulVec_diagonal, -algebraMap_T_eq_laurentParameter_zpow, alg_T_two hq,
      alg_T_neg_two hq]

omit hq in
theorem M_E2_F2 :
    ((1 : k) ⊗ₜ[A] Ediv 2 : Uk k) • ((1 : k) ⊗ₜ[A] Fdiv 2 : Uk k) • u₀M k h = u₀M k h := by
  apply (eM h k).injective
  rw [eM_E2, eM_F2, eM_u₀M]
  ext j; fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem M_fix (h2 : (2 : k) ≠ 0) (m : k ⊗[A] Wmod h)
    (h1 : ((1 : k) ⊗ₜ[A] Ediv 1 : Uk k) • m = 0) (h2' : ((1 : k) ⊗ₜ[A] Ediv 2 : Uk k) • m = 0)
    (hK : ((1 : k) ⊗ₜ[A] Kgen : Uk k) • m = m) : m = 0 := by
  apply (eM h k).injective
  rw [map_zero]
  have e1 := congrFun (congrArg (eM h k) h1) 0
  have e2 := congrFun (congrArg (eM h k) h2') 0
  have e3 := congrFun (congrArg (eM h k) hK) 0
  rw [eM_E1] at e1
  rw [eM_E2] at e2
  rw [eM_K] at e3
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, -algebraMap_T_eq_laurentParameter_zpow,
    alg_T_two hq] at e1 e2 e3
  have e3' : eM h k m 0 = 0 := by
    have : (2 : k) * eM h k m 0 = 0 := by linear_combination -e3
    simpa [h2] using this
  ext j; fin_cases j <;> simp [e1, e2, e3']

/-- The subspace `x₁ = 0` of `M`, the span of `1 ⊗ u₀` and `1 ⊗ u₂`, is stable under `U_k`. -/
noncomputable def S02 : Submodule (Uk k) (k ⊗[A] Wmod h) where
  carrier := {m | eM h k m 1 = 0}
  add_mem' ha hb := by simp_all
  zero_mem' := by simp
  smul_mem' z m hm := by
    let S : Submodule k (k ⊗[A] Wmod h) :=
      LinearMap.ker ((LinearMap.proj (R := k) (φ := fun _ : Fin 3 => k) 1).comp
        (eM h k).toLinearMap)
    have hS : ∀ x : UA, ∀ m ∈ S, ((1 : k) ⊗ₜ[A] x : Uk k) • m ∈ S := fun x m hm => by
      obtain ⟨P, hP, ⟨a, ha⟩, ⟨b, hb⟩⟩ := exists_hasMat x.2
      simp only [S, LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearMap.proj_apply] at hm ⊢
      rw [eM_smul h x.2 hP]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hm, ha, hb, alg_q2A hq]
    have := uk_smul_mem (Wmod h) S hS z (show m ∈ S from hm)
    simpa [S] using this

end M

/-! ### The specialised Weyl modules `W^n_k` -/

section WeylK

variable (k : Type*) [Field k] [Algebra A k]

/-- The basis `1 ⊗ v_j` of `W^n_k`. -/
noncomputable def bWk (n : ℕ) : Module.Basis (Fin (n + 1)) k (WeylK k n) :=
  Algebra.TensorProduct.basis k (weylABasis n)

theorem finrank_weylK (n : ℕ) : Module.finrank k (WeylK k n) = n + 1 := by
  rw [Module.finrank_eq_card_basis (bWk k n), Fintype.card_fin]

variable {k}

theorem coe_UA_smul {n : ℕ} (x : UA) (w : WeylA n) : ((x • w : WeylA n) : WeylQ n) = (x : Uv) • w :=
  rfl

theorem Kgen_smul_v0 (n : ℕ) : Kgen • weylABasis n 0 = (T n : A) • weylABasis n 0 := by
  apply Subtype.ext
  rw [coe_UA_smul, Submodule.coe_smul_of_tower, weylABasis_apply, ← wv_fin]
  change QuantizedEnvelopingAlgebra.k D q 1 • _ = _
  rw [k_smul_wv, show (1 : ℤ) * ((n : ℤ) - 2 * ((0 : Fin (n + 1)) : ℕ)) = n by simp,
    ← algebraMap_T_Kf, algebraMap_smul]

theorem weylK_K_v0 (n : ℕ) :
    ((1 : k) ⊗ₜ[A] Kgen : Uk k) • bWk k n 0 = algebraMap A k (T 1) ^ n • bWk k n 0 := by
  rw [bWk, Algebra.TensorProduct.basis_apply, one_tmul_smul_tmul, Kgen_smul_v0,
    TensorProduct.tmul_smul,
    ← algebraMap_smul k, algebraMap_T, zpow_natCast]

theorem weylK_F2_zero (w : WeylK k 0) : ((1 : k) ⊗ₜ[A] Fdiv 2 : Uk k) • w = 0 := by
  have hF : ∀ v : WeylQ 0, (Fdiv 2 : Uv) • v = 0 := by
    have : weylRep 0 (Fdiv 2) = 0 := Ladder.end_ext 0 fun j => by
      fin_cases j
      change (Fdiv 2 : Uv) • wv 0 ((0 : ℕ) : ℤ) = 0
      rw [Fdiv_smul_wv]
      have : wv 0 ((0 : ℕ) + (2 : ℕ)) = 0 := Ladder.vec_eq_zero 0 (by omega)
      rw [this, smul_zero]
    intro v
    rw [weylQ_smul_def, this, LinearMap.zero_apply]
  induction w using TensorProduct.inductionOn with
  | tmul c x =>
    rw [one_tmul_smul_tmul, show Fdiv 2 • x = 0 from Subtype.ext (hF _), tmul_zero]
  | add x y hx hy => rw [smul_add, hx, hy, add_zero]

theorem weylK_two (hq : algebraMap A k (T 1) ^ 2 = -1) :
    ((1 : k) ⊗ₜ[A] Ediv 1 : Uk k) • bWk k 2 1 = 0 ∧ ((1 : k) ⊗ₜ[A] Ediv 2 : Uk k) • bWk k 2 1 = 0 ∧
      ((1 : k) ⊗ₜ[A] Kgen : Uk k) • bWk k 2 1 = bWk k 2 1 := by
  have hb1 : ((weylABasis 2 1 : WeylA 2) : WeylQ 2) = wv 2 (1 : ℕ) := by
    rw [weylABasis_apply, ← wv_fin]; rfl
  have hb0 : ((weylABasis 2 0 : WeylA 2) : WeylQ 2) = wv 2 (0 : ℕ) := by
    rw [weylABasis_apply, ← wv_fin]; rfl
  simp only [bWk, Algebra.TensorProduct.basis_apply, one_tmul_smul_tmul]
  refine ⟨?_, ?_, ?_⟩
  · have : Ediv 1 • weylABasis 2 1 = q2A • weylABasis 2 0 := Subtype.ext <| by
      rw [coe_UA_smul, Submodule.coe_smul_of_tower, hb1, hb0, Ediv_smul_wv 2 1 1 (by omega),
        algebraMap_smul, laurentQuantumBinomial_two_one, q2A]
      rfl
    rw [this, TensorProduct.tmul_smul, ← algebraMap_smul k, alg_q2A hq, zero_smul]
  · have : Ediv 2 • weylABasis 2 1 = 0 := Subtype.ext <| by
      rw [coe_UA_smul, hb1, Ediv_smul_wv 2 2 1 (by omega)]
      have : wv 2 ((1 : ℕ) - (2 : ℕ)) = 0 := Ladder.vec_eq_zero 2 (by omega)
      rw [this, smul_zero]
      rfl
    rw [this, tmul_zero]
  · have : Kgen • weylABasis 2 1 = weylABasis 2 1 := Subtype.ext <| by
      rw [coe_UA_smul, hb1]
      change QuantizedEnvelopingAlgebra.k D q 1 • _ = _
      rw [k_smul_wv]
      simp
    rw [this]

end WeylK

end SawinProp3
