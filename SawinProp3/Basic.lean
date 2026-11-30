import SawinProp3.Statement

/-! Basic facts about `q`, quantum integers and the Gaussian binomials. -/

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

/-- `q`-Pascal identity for quantum integers. -/
theorem qint_pascal (m r : ℕ) :
    q ^ ((r : ℤ) + 1) * qint ((m : ℤ) - r) + q ^ ((r : ℤ) - m) * qint ((r : ℤ) + 1) =
      qint ((m : ℤ) + 1) := by
  have hq := q_ne_zero
  have hs := q_sub_q_inv_ne_zero
  simp only [qint]
  rw [eq_div_iff hs, add_mul, mul_div_assoc', mul_div_assoc', div_mul_cancel₀ _ hs,
    div_mul_cancel₀ _ hs, mul_sub, mul_sub, ← zpow_add₀ hq, ← zpow_add₀ hq, ← zpow_add₀ hq,
    ← zpow_add₀ hq, show (r : ℤ) + 1 + (m - r) = m + 1 by ring,
    show (r : ℤ) + 1 + -(m - r) = r - m + (r + 1) by ring,
    show (r : ℤ) - m + -(r + 1) = -(m + 1) by ring]
  ring

theorem qbinomA_eq_zero : ∀ m r : ℕ, m < r → qbinomA m r = 0
  | 0, r + 1, _ => by simp [qbinomA]
  | m + 1, r + 1, h => by
    rw [qbinomA, qbinomA_eq_zero m (r + 1) (by omega), qbinomA_eq_zero m r (by omega)]
    ring

theorem qfact_succ (m : ℕ) : qfact (m + 1) = qint ((m : ℤ) + 1) * qfact m := by
  rw [qfact]

theorem qbinomA_spec_proof : qbinomA_spec := by
  intro m
  induction m with
  | zero => intro r hr; obtain rfl : r = 0 := by omega
            simp [qbinomA, qfact]
  | succ m ih =>
    intro r hr
    rcases r with _ | r
    · simp [qbinomA, qfact]
    · rw [qbinomA, map_add, map_mul, map_mul, algebraMap_T_Kf, algebraMap_T_Kf]
      rcases Nat.lt_or_ge m (r + 1) with h | h
      · obtain rfl : r = m := by omega
        rw [qbinomA_eq_zero r (r + 1) (by omega), map_zero, mul_zero, zero_add]
        have := ih r le_rfl
        simp only [Nat.sub_self, qfact, mul_one] at this ⊢
        rw [sub_self, zpow_zero, one_mul]
        linear_combination qint ((r : ℤ) + 1) * this
      · have h1 := ih (r + 1) h
        have h2 := ih r (by omega)
        have hsub : m + 1 - (r + 1) = m - r := by omega
        have hmr : m - r = (m - (r + 1)) + 1 := by omega
        have hcast : ((m - (r + 1) : ℕ) : ℤ) + 1 = (m : ℤ) - r := by omega
        rw [hsub, qfact_succ, qfact_succ m, hmr, qfact_succ (m - (r + 1)), hcast]
        rw [hmr, qfact_succ (m - (r + 1)), hcast] at h2
        rw [qfact_succ r] at h1
        rw [← qint_pascal m r]
        linear_combination (q ^ ((r : ℤ) + 1) * qint ((m : ℤ) - r)) * h1 +
          (q ^ ((r : ℤ) - m) * qint ((r : ℤ) + 1)) * h2

end SawinProp3
