import SawinProp3.Basic

/-!
# An abstract obstruction to Weyl filtrations

If `q̂^2 = -1`, `2 ≠ 0`, and `V` is a 3-dimensional module with `K^2 = 1`, a nonzero vector
`x₀` with `E^(2) F^(2) x₀ = x₀`, and no nonzero vector killed by `E^(1)`, `E^(2)` and fixed by
`K`, then `V` has no Weyl filtration.
-/

open LaurentPolynomial

namespace SawinProp3

variable {k : Type*} [Field k] [Algebra A k]
variable {V : Type*} [AddCommGroup V] [Module k V]

omit [Algebra A k] in
theorem subquot_mk (ρ : Gen → Module.End k V) {S T : Submodule k V} (hS : IsSubmod ρ S)
    (hT : IsSubmod ρ T) (g : Gen) (z : T) :
    subquotAction ρ hS hT g (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ((ρ g).restrict (hT g) z) := rfl

theorem weyl_K_single_zero (n : ℕ) :
    weyl k n .K (Pi.single 0 1) = algebraMap A k (T n) • Pi.single 0 1 := by
  ext j
  by_cases hj : j = 0
  · subst hj; simp [weyl, Matrix.mulVec_diagonal]
  · simp [weyl, Matrix.mulVec_diagonal, hj]

theorem weyl_zero_F (r : ℕ) (hr : 1 ≤ r) : weyl k 0 (.F r) = 0 := by
  have : (Matrix.of fun (i j : Fin 1) =>
      if (j : ℕ) + r = i then algebraMap A k (qbinomA i r) else 0) = 0 := by
    ext i j
    have hi : (i : ℕ) = 0 := by omega
    have hj : (j : ℕ) = 0 := by omega
    simp; omega
  simp only [weyl, this, map_zero]

theorem algebraMap_q2_eq_zero (hq : algebraMap A k (T 1) ^ 2 = -1) :
    algebraMap A k (T 1 + T (-1)) = 0 := by
  have h1 : algebraMap A k (T 1) * algebraMap A k (T (-1)) = 1 := by
    rw [← map_mul, ← T_add]; simp
  rw [map_add]
  linear_combination (algebraMap A k (T (-1))) * hq - (algebraMap A k (T 1)) * h1

theorem qbinomA_two_one : qbinomA 2 1 = T 1 + T (-1) := by
  simp [qbinomA]

theorem weyl_two_E1_v1 (hq : algebraMap A k (T 1) ^ 2 = -1) :
    weyl k 2 (.E 1) (Pi.single 1 1) = 0 := by
  ext i; fin_cases i <;>
    simp [weyl, Matrix.mulVec, dotProduct, Pi.single_apply, qbinomA_two_one,
      algebraMap_q2_eq_zero hq]

theorem weyl_two_E2_v1 : weyl k 2 (.E 2) (Pi.single 1 1) = 0 := by
  ext i; fin_cases i <;> simp [weyl, Matrix.mulVec, dotProduct, Pi.single_apply]

theorem weyl_two_K_v1 : weyl k 2 .K (Pi.single 1 1) = Pi.single 1 1 := by
  ext i; fin_cases i <;> simp [weyl, Matrix.mulVec_diagonal]

theorem even_of_sq_eq_one (h2 : (2 : k) ≠ 0) (hq : algebraMap A k (T 1) ^ 2 = -1) (n : ℕ)
    (h : algebraMap A k (T n) * algebraMap A k (T n) = 1) : Even n := by
  rw [algebraMap_T, zpow_natCast, ← mul_pow, ← sq, hq] at h
  refine (neg_one_pow_eq_one_iff_even ?_).mp h
  intro h'
  apply h2
  linear_combination -h'

theorem no_weyl_filtration_of (h2 : (2 : k) ≠ 0) (hq : algebraMap A k (T 1) ^ 2 = -1)
    [FiniteDimensional k V] (hdim : Module.finrank k V = 3)
    (ρ : Gen → Module.End k V) (hK : ∀ x, ρ .K (ρ .K x) = x)
    (x₀ : V) (hx₀ : x₀ ≠ 0) (hEF : ρ (.E 2) (ρ (.F 2) x₀) = x₀)
    (hfix : ∀ x, ρ (.E 1) x = 0 → ρ (.E 2) x = 0 → ρ .K x = x → x = 0) :
    ¬ HasWeylFiltration k ρ := by
  rintro ⟨m, Vs, hs, h0, htop, hstep⟩
  have key : ∀ i : Fin m, x₀ ∈ Vs i.succ → x₀ ∈ Vs i.castSucc := by
    intro i hx
    obtain ⟨-, n, e, he⟩ := hstep i
    -- `n` is even, since `K^2 = 1`.
    have hn : Even n := by
      obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective ((Vs i.castSucc).comap (Vs i.succ).subtype) (e.symm (Pi.single 0 1))
      have hKK : subquotAction ρ (hs i.castSucc) (hs i.succ) .K (subquotAction ρ (hs i.castSucc) (hs i.succ) .K
          (Submodule.Quotient.mk z)) = Submodule.Quotient.mk z := by
        rw [subquot_mk, subquot_mk]
        congr 1
        ext
        simp [hK]
      have := congrArg e hKK
      rw [he, he, hz, e.apply_symm_apply, weyl_K_single_zero, map_smul, weyl_K_single_zero,
        smul_smul] at this
      have := congrFun this 0
      simp at this
      exact even_of_sq_eq_one h2 hq n this
    rcases n with _ | n
    · -- The factor is `W^0`, on which `F^(2)` acts by zero.
      have hF : ρ (.F 2) x₀ ∈ Vs i.castSucc := by
        have := he (.F 2) (Submodule.Quotient.mk ⟨x₀, hx⟩)
        rw [weyl_zero_F 2 (by norm_num), LinearMap.zero_apply, LinearEquiv.map_eq_zero_iff,
          subquot_mk, Submodule.Quotient.mk_eq_zero] at this
        exact this
      rw [← hEF]
      exact hs _ (.E 2) _ hF
    · exfalso
      have hQ : Module.finrank k ((Vs i.succ) ⧸ ((Vs i.castSucc).comap (Vs i.succ).subtype)) = n + 2 := by
        rw [e.finrank_eq]; simp
      have hT : Module.finrank k (Vs i.succ) ≤ 3 := hdim ▸ Submodule.finrank_le _
      have hsum := Submodule.finrank_quotient_add_finrank ((Vs i.castSucc).comap (Vs i.succ).subtype)
      have hn1 : n = 1 := by obtain ⟨j, hj⟩ := hn; omega
      subst hn1
      have hSc : (Vs i.castSucc).comap (Vs i.succ).subtype = ⊥ :=
        Submodule.finrank_eq_zero.mp (by omega)
      obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ (e.symm (Pi.single 1 1))
      have hzero : ∀ g, e (subquotAction ρ (hs i.castSucc) (hs i.succ) g
          (Submodule.Quotient.mk z)) = 0 → ρ g z = 0 := by
        intro g hg
        rw [LinearEquiv.map_eq_zero_iff, subquot_mk, Submodule.Quotient.mk_eq_zero, hSc,
          Submodule.mem_bot] at hg
        simpa using congrArg Subtype.val hg
      have hE1 : ρ (.E 1) z = 0 := hzero _ (by rw [he, hz, e.apply_symm_apply, weyl_two_E1_v1 hq])
      have hE2 : ρ (.E 2) z = 0 := hzero _ (by rw [he, hz, e.apply_symm_apply, weyl_two_E2_v1])
      have hKz : ρ .K z = z := by
        have h1 : e (subquotAction ρ (hs i.castSucc) (hs i.succ) .K
            (Submodule.Quotient.mk z)) = e (Submodule.Quotient.mk z) := by
          have := he .K (Submodule.Quotient.mk z)
          rw [hz, e.apply_symm_apply, weyl_two_K_v1] at this
          rw [hz, this, e.apply_symm_apply]
        have h1 := e.injective h1
        rw [subquot_mk, Submodule.Quotient.eq, hSc, Submodule.mem_bot, sub_eq_zero] at h1
        simpa using congrArg Subtype.val h1
      have hz0 : (z : V) = 0 := hfix z hE1 hE2 hKz
      have : (Pi.single 1 1 : Fin 3 → k) = 0 := by
        rw [← e.apply_symm_apply (Pi.single 1 1), ← hz, (Subtype.ext hz0 : z = 0)]
        simp
      simpa using congrFun this 1
  have hall : ∀ i, x₀ ∈ Vs i := fun i =>
    Fin.reverseInduction (motive := fun i => x₀ ∈ Vs i) (by rw [htop]; trivial) key i
  have := hall 0
  rw [h0, Submodule.mem_bot] at this
  exact hx₀ this

end SawinProp3
