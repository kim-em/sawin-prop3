module

public import SawinProp3.Statement

/-! Basic facts about `q`, quantum integers and the Gaussian binomials. -/

@[expose] public section

open LaurentPolynomial

namespace SawinProp3

/-- In any field `k` that is an `A`-algebra, `T n ↦ q̂ ^ n`. -/
theorem algebraMap_T {k : Type*} [Field k] [Algebra A k] (n : ℤ) :
    algebraMap A k (T n) = algebraMap A k (T 1) ^ n := by
  have h1 : algebraMap A k (T 1) * algebraMap A k (T (-1)) = 1 := by
    rw [← map_mul, ← T_add]; simp
  rcases n with m | m
  · rw [Int.ofNat_eq_natCast, zpow_natCast, ← map_pow, T_pow, mul_one]
  · rw [zpow_negSucc, ← map_pow, T_pow, ← eq_inv_of_mul_eq_one_right (by
      rw [← map_mul, ← T_add, show ((↑(m + 1) : ℤ) * 1 + Int.negSucc m) = 0 by omega,
        T_zero, map_one] : algebraMap A k (T ((↑(m + 1) : ℤ) * 1)) *
        algebraMap A k (T (Int.negSucc m)) = 1)]

theorem algebraMap_T_neg_one {k : Type*} [Field k] [Algebra A k] :
    algebraMap A k (T (-1)) = (algebraMap A k (T 1))⁻¹ := by
  rw [algebraMap_T, zpow_neg_one]

/-- Evaluation of `A` at `q = 2` in `ℚ`. -/
noncomputable def ev2 : A →+* ℚ := eval₂ (Int.castRingHom ℚ) (Units.mk0 2 two_ne_zero)

theorem ev2_T (n : ℤ) : ev2 (T n) = 2 ^ n := by
  simp [ev2, eval₂_T]

theorem T_two_ne_one : (T 2 : A) ≠ 1 := by
  intro h
  have := congrArg ev2 h
  rw [ev2_T, map_one] at this
  norm_num at this

theorem T_two_ne_neg_one : (T 2 : A) ≠ -1 := by
  intro h
  have := congrArg ev2 h
  rw [ev2_T, map_neg, map_one] at this
  norm_num at this

theorem q_eq : q = algebraMap A Kf (T 1) := rfl

theorem q_ne_zero : q ≠ 0 := by
  intro h
  have h1 : algebraMap A Kf (T 1) * algebraMap A Kf (T (-1)) = 1 := by
    rw [← map_mul, ← T_add]; simp
  rw [← q_eq, h, zero_mul] at h1
  exact zero_ne_one h1

theorem algebraMap_T_Kf (n : ℤ) : algebraMap A Kf (T n) = q ^ n := algebraMap_T n

theorem q_sq_ne_one : q ^ 2 ≠ 1 := by
  intro h
  apply T_two_ne_one
  apply IsFractionRing.injective A Kf
  rw [algebraMap_T_Kf, map_one]
  exact_mod_cast h

theorem q_sq_ne_neg_one : q ^ 2 ≠ -1 := by
  intro h
  apply T_two_ne_neg_one
  apply IsFractionRing.injective A Kf
  rw [algebraMap_T_Kf, map_neg, map_one]
  exact_mod_cast h

theorem q_sub_q_inv_ne_zero : q - q⁻¹ ≠ 0 := by
  intro h
  apply q_sq_ne_one
  have hq := q_ne_zero
  have : q = q⁻¹ := sub_eq_zero.mp h
  calc q ^ 2 = q * q⁻¹ := by rw [sq]; nth_rw 2 [this]
    _ = 1 := mul_inv_cancel₀ hq

theorem q_add_q_inv_ne_zero : q + q⁻¹ ≠ 0 := by
  intro h
  apply q_sq_ne_neg_one
  have hq := q_ne_zero
  have : q⁻¹ = -q := eq_neg_of_add_eq_zero_right h
  calc q ^ 2 = -(q * q⁻¹) := by rw [this]; ring
    _ = -1 := by rw [mul_inv_cancel₀ hq]

theorem qint_two : qint 2 = q + q⁻¹ := by
  have hq := q_ne_zero
  have hs := q_sub_q_inv_ne_zero
  rw [qint, eq_comm, eq_div_iff hs]
  simp only [zpow_neg, zpow_two]
  field_simp
  ring

theorem qint_two_ne_zero : qint 2 ≠ 0 := qint_two ▸ q_add_q_inv_ne_zero

theorem qfact_one : qfact 1 = 1 := by
  have hq := q_ne_zero
  have hs := q_sub_q_inv_ne_zero
  simp only [qfact, Nat.cast_zero, zero_add, mul_one, qint, zpow_one, zpow_neg_one]
  exact div_self hs

theorem qfact_two : qfact 2 = qint 2 := by
  rw [qfact, qfact_one, mul_one]; norm_num

theorem qfact_succ (m : ℕ) : qfact (m + 1) = qint ((m : ℤ) + 1) * qfact m := by
  rw [qfact]

/-! ### Comparison with Tau Ceti's quantum integers -/

/-- `q` as a unit of `ℚ(q)`. -/
noncomputable def qUnit : Kfˣ := Units.mk0 q q_ne_zero

/-- A ring map `A → K` sending `q` to a unit `u` is Tau Ceti's evaluation of Laurent polynomials
at `u`. -/
theorem algebraMap_eq_laurentEval {K : Type*} [Field K] [Algebra A K] (u : Kˣ)
    (hu : algebraMap A K (T 1) = u) (p : A) :
    algebraMap A K p = TauCeti.laurentEval (R := ℤ) u p :=
  congrArg (fun f : A →ₐ[ℤ] K => f p)
    (TauCeti.laurentEval_unique u (algebraMap A K).toIntAlgHom hu)

theorem qUnit_sub_ne_zero : (qUnit : Kf) - (qUnit : Kf)⁻¹ ≠ 0 := q_sub_q_inv_ne_zero

/-- Sawin's `[n]_q` is Tau Ceti's field quantum integer at `q`. -/
theorem qint_eq_quantumInteger (n : ℤ) : qint n = TauCeti.quantumInteger q n :=
  (TauCeti.quantumInteger_def q n).symm

/-- Sawin's `[m]_q!` is Tau Ceti's field quantum factorial at `q`. -/
theorem qfact_eq_quantumFactorial : ∀ m : ℕ, qfact m = TauCeti.quantumFactorial q m
  | 0 => by simp [qfact]
  | m + 1 => by
    rw [qfact_succ, qfact_eq_quantumFactorial m, TauCeti.quantumFactorial_succ,
      qint_eq_quantumInteger, mul_comm]

theorem algebraMap_laurentQuantumInteger (n : ℤ) :
    algebraMap A Kf (TauCeti.laurentQuantumInteger n) = qint n := by
  rw [algebraMap_eq_laurentEval qUnit rfl, qint_eq_quantumInteger,
    TauCeti.laurentEval_laurentQuantumInteger qUnit_sub_ne_zero]
  rfl

theorem algebraMap_laurentQuantumFactorial (m : ℕ) :
    algebraMap A Kf (TauCeti.laurentQuantumFactorial m) = qfact m := by
  rw [algebraMap_eq_laurentEval qUnit rfl, qfact_eq_quantumFactorial,
    TauCeti.laurentEval_laurentQuantumFactorial qUnit_sub_ne_zero]
  rfl

theorem laurentQuantumInteger_two : TauCeti.laurentQuantumInteger 2 = T 1 + T (-1) := by
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, TauCeti.laurentQuantumInteger_natCast_eq_sum]
  simp [Finset.sum_range_succ, add_comm]

theorem laurentQuantumBinomial_two_one : TauCeti.laurentQuantumBinomial 2 1 = T 1 + T (-1) := by
  rw [TauCeti.laurentQuantumBinomial_one_right, Nat.cast_ofNat, laurentQuantumInteger_two]

theorem quantumBinomialSpec_proof : QuantumBinomialSpec := by
  refine ⟨algebraMap_laurentQuantumInteger, fun m r hr => ?_⟩
  have := congrArg (algebraMap A Kf)
    (TauCeti.laurentQuantumBinomial_mul_laurentQuantumFactorial_mul_laurentQuantumFactorial hr)
  simpa only [map_mul, algebraMap_laurentQuantumFactorial] using this

end SawinProp3
