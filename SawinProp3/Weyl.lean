module

public import SawinProp3.Basic

/-!
# The generic Weyl modules `W^n_q` and their lattices `W^n_A`

The action of the generators of `U_A` on the ladder basis `v_j` of `W^n_q`, the integrality of the
divided powers and of the toral binomials on it, and the description of `W^n_A = U_A · v₀` as the
`A`-span of the `v_j = F^(j) v₀`.
-/

@[expose] public section

open LaurentPolynomial TensorProduct TauCeti TauCeti.QuantizedEnvelopingAlgebra

namespace SawinProp3

/-! ### The toral part -/

theorem D_symmetrizer : D.symmetrizer () = 1 := by simp [D]

theorem D_simpleTorus : D.simpleTorus () = 1 := by simp [D, CartanDatum.simpleTorus_def]

theorem Ediv_coe (r : ℕ) : (Ediv r : Uv) = quantumDividedPower q (e D q ()) r := by
  show quantumDividedPower (q ^ D.symmetrizer ()) _ r = _
  rw [D_symmetrizer, pow_one]

theorem Fdiv_coe (r : ℕ) : (Fdiv r : Uv) = quantumDividedPower q (f D q ()) r := by
  show quantumDividedPower (q ^ D.symmetrizer ()) _ r = _
  rw [D_symmetrizer, pow_one]

theorem simpleToralBinomial_eq (m : ℕ) :
    simpleToralBinomial D q () m = toralBinomial D q q 1 0 m := by
  rw [simpleToralBinomial_def, D_symmetrizer, D_simpleTorus, pow_one]

theorem quantumFactorial_q_ne_zero (m : ℕ) : quantumFactorial q m ≠ 0 :=
  quantumFactorial_ne_zero (isGenericQuantumParameter_laurentParameter Kf) m

/-- The value of the toral binomial polynomial at `q^N` is the signed Gaussian `[c + N choose m]`,
an element of `A`. -/
theorem laurentEval_zpow_toralBinomialPolynomial (N c : ℤ) (m : ℕ) :
    laurentEval (Units.mk0 (q ^ N) (zpow_ne_zero _ q_ne_zero)) (toralBinomialPolynomial q c m) =
      algebraMap A Kf (signedLaurentQuantumBinomial (c + N) m) := by
  rw [← counitAlgHom_toralBinomial_laurentParameter (D := D) (K := Kf) (0 : ℤ) (c + N)
    (quantumFactorial_q_ne_zero m), counitAlgHom_toralBinomial, laurentEval_toralBinomialPolynomial]
  refine Finset.prod_congr rfl fun s _ => ?_
  have hq := q_ne_zero
  rw [Units.val_mk0, ← zpow_add₀ hq, ← zpow_neg, ← zpow_add₀ hq]
  congr 2 <;> ring_nf

/-- On a vector of `K`-weight `q^N` (in a `U_q`-module over `ℚ(q)`), the toral binomial
`[K_y; c choose m]` acts by the signed Gaussian `[c + N choose m] ∈ A`. -/
theorem toralBinomial_smul_of_weight {V : Type*} [AddCommMonoid V] [Module Kf V] [Module Uv V]
    [IsScalarTower Kf Uv V] {y N : ℤ} {w : V} (hw : k D q y • w = q ^ N • w) (c : ℤ) (m : ℕ) :
    toralBinomial D q q y c m • w =
      algebraMap A Kf (signedLaurentQuantumBinomial (c + N) m) • w := by
  rw [toralBinomial_smul_of_k_smul D q (a := Units.mk0 (q ^ N) (zpow_ne_zero _ q_ne_zero)) hw,
    laurentEval_zpow_toralBinomialPolynomial]

/-! ### `W^n_q` -/

instance (n : ℕ) : IsScalarTower Kf Uv (WeylQ n) where
  smul_assoc c x w := by
    rw [weylQ_smul_def, weylQ_smul_def, map_smul]
    rfl

/-- The ladder vector `v_j ∈ W^n_q`, zero unless `0 ≤ j ≤ n`. -/
noncomputable abbrev wv (n : ℕ) (j : ℤ) : WeylQ n := Ladder.vec n j

theorem wv_fin (n : ℕ) (j : Fin (n + 1)) : wv n j = vj n j :=
  Ladder.vec_fin n j

theorem v₀_eq (n : ℕ) : v₀ n = wv n 0 := by
  have := wv_fin n 0
  simp only [Fin.val_zero, Nat.cast_zero] at this
  exact this.symm

theorem e_smul_wv (n : ℕ) (j : ℤ) :
    e D q () • wv n j = algebraMap A Kf (laurentQuantumInteger (n - j + 1)) • wv n (j - 1) := by
  rw [weylQ_smul_def, weylRep, lift_e]
  exact Ladder.toLin'_E n j

theorem f_smul_wv (n : ℕ) (j : ℤ) :
    f D q () • wv n j = algebraMap A Kf (laurentQuantumInteger (j + 1)) • wv n (j + 1) := by
  rw [weylQ_smul_def, weylRep, lift_f]
  exact Ladder.toLin'_F n j

theorem k_smul_wv (n : ℕ) (y j : ℤ) :
    k D q y • wv n j = q ^ (y * ((n : ℤ) - 2 * j)) • wv n j := by
  rw [weylQ_smul_def, weylRep, lift_k, ← algebraMap_T_Kf]
  exact Ladder.toLin'_K n y j

theorem e_pow_smul_wv (n r : ℕ) (j : ℤ) :
    ((weylRep n (e D q ())) ^ r) (wv n j) =
      algebraMap A Kf (∏ s ∈ Finset.range r, laurentQuantumInteger (n - j + 1 + s)) •
        wv n (j - r) := by
  induction r generalizing j with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, mul_apply_eq_comp, ← weylQ_smul_def, e_smul_wv, map_smul, ih,
      smul_smul, ← map_mul, Finset.prod_range_succ', mul_comm]
    congr 2
    · congr 1
      · refine Finset.prod_congr rfl fun s _ => ?_
        congr 1; push_cast; ring
      · simp
    · push_cast; ring

theorem f_pow_smul_wv (n r : ℕ) (j : ℤ) :
    ((weylRep n (f D q ())) ^ r) (wv n j) =
      algebraMap A Kf (∏ s ∈ Finset.range r, laurentQuantumInteger (j + 1 + s)) •
        wv n (j + r) := by
  induction r generalizing j with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, mul_apply_eq_comp, ← weylQ_smul_def, f_smul_wv, map_smul, ih,
      smul_smul, ← map_mul, Finset.prod_range_succ', mul_comm]
    congr 2
    · congr 1
      · refine Finset.prod_congr rfl fun s _ => ?_
        congr 1; push_cast; ring
      · simp
    · push_cast; ring

theorem laurentQuantumFactorial_ne_zero (m : ℕ) : laurentQuantumFactorial m ≠ 0 := by
  intro h
  have := algebraMap_laurentQuantumFactorial m
  rw [h, map_zero, qfact_eq_quantumFactorial] at this
  exact quantumFactorial_q_ne_zero m this.symm

/-- `[m+1] [m+2] ⋯ [m+r] = [m+r choose r] [r]!` in `A`. -/
theorem prod_laurentQuantumInteger (m r : ℕ) :
    ∏ s ∈ Finset.range r, laurentQuantumInteger ((m : ℤ) + 1 + s) =
      laurentQuantumBinomial (m + r) r * laurentQuantumFactorial r := by
  have h1 : (∏ s ∈ Finset.range r, laurentQuantumInteger ((m : ℤ) + 1 + s)) *
      laurentQuantumFactorial m = laurentQuantumFactorial (m + r) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.prod_range_succ, mul_right_comm, ih, ← add_assoc, laurentQuantumFactorial_succ]
      congr 2; push_cast; ring
  have h2 := laurentQuantumBinomial_mul_laurentQuantumFactorial_mul_laurentQuantumFactorial
    (Nat.le_add_left r m)
  rw [Nat.add_sub_cancel] at h2
  exact mul_right_cancel₀ (laurentQuantumFactorial_ne_zero m) (h1.trans h2.symm)

theorem weylRep_quantumDividedPower (n r : ℕ) (x : Uv) :
    weylRep n (quantumDividedPower q x r) = (quantumFactorial q r)⁻¹ • weylRep n x ^ r := by
  rw [map_quantumDividedPower, quantumDividedPower_def]

theorem inv_quantumFactorial_mul (r : ℕ) (b : A) :
    (quantumFactorial q r)⁻¹ * algebraMap A Kf (b * laurentQuantumFactorial r) =
      algebraMap A Kf b := by
  rw [map_mul, algebraMap_laurentQuantumFactorial, qfact_eq_quantumFactorial, mul_comm,
    mul_assoc, mul_inv_cancel₀ (quantumFactorial_q_ne_zero r), mul_one]

/-- `E^(r) v_j = [n-j+r choose r] v_{j-r}`. -/
theorem Ediv_smul_wv (n r j : ℕ) (hj : j ≤ n) :
    (Ediv r : Uv) • wv n j =
      algebraMap A Kf (laurentQuantumBinomial (n - j + r) r) • wv n ((j : ℤ) - r) := by
  rw [Ediv_coe, weylQ_smul_def, weylRep_quantumDividedPower, LinearMap.smul_apply, e_pow_smul_wv,
    smul_smul]
  have := prod_laurentQuantumInteger (n - j) r
  push_cast [Nat.cast_sub hj] at this
  rw [this, inv_quantumFactorial_mul]

/-- `F^(r) v_j = [j+r choose r] v_{j+r}`. -/
theorem Fdiv_smul_wv (n r j : ℕ) :
    (Fdiv r : Uv) • wv n j =
      algebraMap A Kf (laurentQuantumBinomial (j + r) r) • wv n ((j : ℤ) + r) := by
  rw [Fdiv_coe, weylQ_smul_def, weylRep_quantumDividedPower, LinearMap.smul_apply, f_pow_smul_wv,
    smul_smul, prod_laurentQuantumInteger, inv_quantumFactorial_mul]

/-! ### Lattices spanned by weight vectors -/

section Lattice

variable {n : ℕ} {ι : Type*} (b : ι → WeylQ n)

theorem smul_mem_span {x : Uv} (hx : ∀ i, x • b i ∈ Submodule.span A (Set.range b)) {w : WeylQ n}
    (hw : w ∈ Submodule.span A (Set.range b)) : x • w ∈ Submodule.span A (Set.range b) := by
  induction hw using Submodule.span_induction with
  | mem _ h => obtain ⟨i, rfl⟩ := h; exact hx i
  | zero => rw [smul_zero]; exact zero_mem _
  | add _ _ _ _ h1 h2 => rw [smul_add]; exact add_mem h1 h2
  | smul a w _ h =>
    rw [← algebraMap_smul Uv a w, smul_smul, ← Algebra.commutes, ← smul_smul, algebraMap_smul]
    exact Submodule.smul_mem _ a h

/-- An `A`-lattice spanned by vectors on which the divided powers act integrally, and which are
`K`-weight vectors, is stable under the generators of `U_A`. -/
theorem span_stable (hE : ∀ r i, (Ediv r : Uv) • b i ∈ Submodule.span A (Set.range b))
    (hF : ∀ r i, (Fdiv r : Uv) • b i ∈ Submodule.span A (Set.range b))
    (hwt : ∀ i, ∃ N : ℤ, ∀ y : ℤ, k D q y • b i = q ^ (y * N) • b i) :
    integralFormGenerators D Kf ⊆
      {x | ∀ w ∈ Submodule.span A (Set.range b), x • w ∈ Submodule.span A (Set.range b)} := by
  have hK : ∀ y i, k D q y • b i ∈ Submodule.span A (Set.range b) := fun y i => by
    obtain ⟨N, hN⟩ := hwt i
    rw [hN, ← algebraMap_T_Kf, algebraMap_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hB : ∀ y c m i, toralBinomial D q q y c m • b i ∈ Submodule.span A (Set.range b) :=
    fun y c m i => by
      obtain ⟨N, hN⟩ := hwt i
      rw [toralBinomial_smul_of_weight (hN y), algebraMap_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [integralFormGenerators_subset_iff]
  refine ⟨fun _ r w hw => smul_mem_span b (hE r) hw, fun _ r w hw => smul_mem_span b (hF r) hw,
    fun y w hw => smul_mem_span b (hK y) hw, fun _ m w hw => ?_,
    fun y c m w hw => smul_mem_span b (hB y c m) hw⟩
  rw [simpleToralBinomial_eq]
  exact smul_mem_span b (hB 1 0 m) hw

end Lattice

/-! ### `W^n_A` -/

theorem wv_mem_span (n : ℕ) (j : ℤ) :
    wv n j ∈ Submodule.span A (Set.range (vj n)) := by
  by_cases h : 0 ≤ j ∧ j ≤ n
  · have : wv n j = vj n ⟨j.toNat, by omega⟩ := by rw [← wv_fin]; congr 1; simp; omega
    rw [this]
    exact Submodule.subset_span ⟨_, rfl⟩
  · have : wv n j = 0 := Ladder.vec_eq_zero n (by omega)
    rw [this]
    exact zero_mem _

theorem vj_stable (n : ℕ) :
    integralFormGenerators D Kf ⊆ {x | ∀ w ∈ Submodule.span A (Set.range (vj n)),
      x • w ∈ Submodule.span A (Set.range (vj n))} := by
  refine span_stable _ (fun r j => ?_) (fun r j => ?_) (fun j => ⟨(n : ℤ) - 2 * j, fun y => ?_⟩)
  · rw [← wv_fin, Ediv_smul_wv n r j (by omega), algebraMap_smul]
    exact Submodule.smul_mem _ _ (wv_mem_span n _)
  · rw [← wv_fin, Fdiv_smul_wv, algebraMap_smul]
    exact Submodule.smul_mem _ _ (wv_mem_span n _)
  · rw [← wv_fin]; exact k_smul_wv n y j

theorem Fdiv_smul_v₀ (n : ℕ) (j : Fin (n + 1)) : (Fdiv j : Uv) • v₀ n = vj n j := by
  rw [v₀_eq, ← Nat.cast_zero, Fdiv_smul_wv, zero_add, laurentQuantumBinomial_self, map_one,
    one_smul, Nat.cast_zero, zero_add, wv_fin]

theorem weylGeneric : WeylGenericStatement := by
  intro n
  refine ⟨?_, ?_, Fdiv_smul_v₀ n⟩
  · have : wv n (0 - 1) = 0 := Ladder.vec_eq_zero n (by omega)
    rw [v₀_eq, e_smul_wv, this, smul_zero]
  · rw [v₀_eq, k_smul_wv]
    simp

theorem weylLatticeSpec : WeylLatticeSpec := by
  intro n
  apply le_antisymm
  · intro w hw
    have : WeylA n ≤ integralFormSubmodule _ (vj_stable n) := by
      rw [WeylA, Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
        mem_integralFormSubmodule, v₀_eq]
      exact wv_mem_span n 0
    exact (mem_integralFormSubmodule _ _).mp (this hw)
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, Submodule.restrictScalars_mem, ← Fdiv_smul_v₀]
    exact Submodule.smul_mem _ (Fdiv j) (Submodule.mem_span_singleton_self _)

theorem vj_linearIndependent (n : ℕ) : LinearIndependent A (vj n) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have : (∑ j, c j • (Pi.single j 1 : Fin (n + 1) → Kf)) i = 0 := congrFun hc i
  rw [Finset.sum_apply] at this
  simp only [Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true] at this
  rw [Algebra.smul_def, mul_one] at this
  exact (IsFractionRing.injective A Kf) (by rw [this, map_zero])

theorem mem_WeylA_iff {n : ℕ} {w : WeylQ n} :
    w ∈ WeylA n ↔ w ∈ Submodule.span A (Set.range (vj n)) := by
  rw [← weylLatticeSpec n, Submodule.restrictScalars_mem]

/-- The `A`-linear identification of the `A`-span of the `v_j` with `W^n_A`. -/
noncomputable def vjSpanEquiv (n : ℕ) :
    Submodule.span A (Set.range (vj n)) ≃ₗ[A] WeylA n where
  toFun w := ⟨w, mem_WeylA_iff.mpr w.2⟩
  invFun w := ⟨w, mem_WeylA_iff.mp w.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The `A`-basis `v_j` of `W^n_A`. -/
noncomputable def weylABasis (n : ℕ) : Module.Basis (Fin (n + 1)) A (WeylA n) :=
  (Module.Basis.span (vj_linearIndependent n)).map (vjSpanEquiv n)

theorem weylABasis_apply (n : ℕ) (j : Fin (n + 1)) : (weylABasis n j : WeylQ n) = vj n j := by
  rw [weylABasis, Module.Basis.map_apply, Module.Basis.span_apply]
  rfl

end SawinProp3
