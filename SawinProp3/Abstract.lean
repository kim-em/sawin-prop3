module

public import SawinProp3.Statement

/-!
# An abstract obstruction to Weyl filtrations

Let `R` be a `k`-algebra, `c ∈ k` with `c^2 = -1`, and `2 ≠ 0` in `k`. Let `M` be a
3-dimensional `R`-module and `W n` a family of `R`-modules ("Weyl modules"), with elements
`e1, e2, f2, kk ∈ R` such that:
* `kk^2 = 1` on `M`, there is `x₀ ≠ 0` in `M` with `e2 f2 x₀ = x₀`, and no nonzero vector of `M`
  is killed by `e1` and `e2` and fixed by `kk`;
* `W n` has dimension `n + 1` and a nonzero vector on which `kk` acts by `c^n`; `f2` kills `W 0`;
  and `W 2` has a nonzero vector killed by `e1` and `e2` and fixed by `kk`.

Then `M` has no Weyl filtration with factors among the `W n`.
-/

@[expose] public section

open Module

namespace SawinProp3

variable {k : Type*} [Field k] {R : Type*} [Ring R] [Algebra k R]
  {M : Type*} [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
  {W : ℕ → Type*} [∀ n, AddCommGroup (W n)] [∀ n, Module R (W n)] [∀ n, Module k (W n)]
  [∀ n, IsScalarTower k R (W n)]

/-- In a subquotient `T / S` of `M`, the class of `y` is zero iff `y ∈ S`. -/
theorem mk_eq_zero_iff_mem {S T : Submodule R M} (y : T) :
    (Submodule.Quotient.mk y : T ⧸ S.comap T.subtype) = 0 ↔ (y : M) ∈ S :=
  Submodule.Quotient.mk_eq_zero _

theorem even_of_pow_sq_eq_one {c : k} (hc : c ^ 2 = -1) (h2 : (2 : k) ≠ 0) {n : ℕ}
    (h : (c ^ n) ^ 2 = 1) : Even n := by
  rw [← pow_mul, mul_comm, pow_mul, hc] at h
  refine (neg_one_pow_eq_one_iff_even fun h' => h2 ?_).mp h
  linear_combination -h'

theorem no_weyl_filtration_of {c : k} (hc : c ^ 2 = -1) (h2 : (2 : k) ≠ 0)
    [FiniteDimensional k M] (hdim : finrank k M = 3) (e1 e2 f2 kk : R)
    (hK : ∀ x : M, kk • kk • x = x) (x₀ : M) (hx₀ : x₀ ≠ 0) (hEF : e2 • f2 • x₀ = x₀)
    (hfix : ∀ x : M, e1 • x = 0 → e2 • x = 0 → kk • x = x → x = 0)
    (hWdim : ∀ n, finrank k (W n) = n + 1)
    (hWK : ∀ n, ∃ w : W n, w ≠ 0 ∧ kk • w = c ^ n • w)
    (hW0 : ∀ w : W 0, f2 • w = 0)
    (hW2 : ∃ w : W 2, w ≠ 0 ∧ e1 • w = 0 ∧ e2 • w = 0 ∧ kk • w = w) :
    ¬ HasWeylFiltration R M W := by
  rintro ⟨m, Vs, h0, htop, hstep⟩
  have key : ∀ i : Fin m, x₀ ∈ Vs i.succ → x₀ ∈ Vs i.castSucc := by
    intro i hx
    obtain ⟨-, n, ⟨e⟩⟩ := hstep i
    set T := Vs i.succ
    set P := (Vs i.castSucc).comap T.subtype
    -- `n` is even, since `kk^2 = 1`.
    have hn : Even n := by
      obtain ⟨w, hw0, hwK⟩ := hWK n
      obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective P (e.symm w)
      have hyy : kk • kk • y = y := Subtype.ext (hK y)
      have hw : kk • kk • w = w := by
        rw [← e.apply_symm_apply w, ← hy, ← map_smul, ← map_smul, ← Submodule.Quotient.mk_smul,
          ← Submodule.Quotient.mk_smul, hyy]
      rw [hwK, smul_comm, hwK, smul_smul, ← sq] at hw
      refine even_of_pow_sq_eq_one hc h2 ?_
      by_contra hne
      exact hw0 (smul_eq_zero.mp (by rw [sub_smul, hw, one_smul, sub_self] :
        ((c ^ n) ^ 2 - 1) • w = 0) |>.resolve_left (sub_ne_zero.mpr hne))
    rcases n with _ | n
    · -- The factor is `W 0`, killed by `f2`, so `f2 • x₀ ∈ V_{i-1}`.
      have hF : f2 • x₀ ∈ Vs i.castSucc := by
        have h : (Submodule.Quotient.mk (f2 • (⟨x₀, hx⟩ : T)) : T ⧸ P) = 0 := by
          rw [Submodule.Quotient.mk_smul, ← e.symm_apply_apply (f2 • _), map_smul, hW0,
            map_zero]
        exact (mk_eq_zero_iff_mem _).mp h
      rw [← hEF]
      exact (Vs i.castSucc).smul_mem e2 hF
    · exfalso
      -- Dimensions force `n = 1` and `V_{i-1} ∩ V_i = 0`.
      have hQ : finrank k (T ⧸ P) = n + 2 := by
        rw [(e.restrictScalars k).finrank_eq, hWdim]
      have hQ' : finrank k (T ⧸ P.restrictScalars k) = n + 2 := by
        rw [(Submodule.Quotient.restrictScalarsEquiv k P).finrank_eq, hQ]
      have hTle : finrank k T ≤ 3 := hdim ▸
        LinearMap.finrank_le_finrank_of_injective (f := T.subtype.restrictScalars k)
          Subtype.val_injective
      have : FiniteDimensional k T :=
        FiniteDimensional.of_injective (T.subtype.restrictScalars k) Subtype.val_injective
      have hsum := Submodule.finrank_quotient_add_finrank (P.restrictScalars k)
      have hn1 : n = 1 := by obtain ⟨j, hj⟩ := hn; omega
      subst hn1
      have hP0 : P.restrictScalars k = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
      have hP : ∀ y : T, (Submodule.Quotient.mk y : T ⧸ P) = 0 → y = 0 := fun y hy => by
        have : y ∈ P.restrictScalars k := (Submodule.Quotient.mk_eq_zero P).mp hy
        rwa [hP0, Submodule.mem_bot] at this
      obtain ⟨w, hw0, hwE1, hwE2, hwK⟩ := hW2
      obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective P (e.symm w)
      have hzero : ∀ g : R, g • w = 0 → g • y = 0 := fun g hg => hP _ <| by
        rw [Submodule.Quotient.mk_smul, hy, ← map_smul, hg, map_zero]
      have hy1 : e1 • (y : M) = 0 := congrArg Subtype.val (hzero e1 hwE1)
      have hy2 : e2 • (y : M) = 0 := congrArg Subtype.val (hzero e2 hwE2)
      have hyK : kk • (y : M) = y := by
        have := hzero (kk - 1) (by rw [sub_smul, hwK, one_smul, sub_self])
        rw [sub_smul, one_smul, sub_eq_zero] at this
        exact congrArg Subtype.val this
      have hy0 : y = 0 := Subtype.ext (hfix _ hy1 hy2 hyK)
      apply hw0
      rw [← e.apply_symm_apply w, ← hy, hy0, Submodule.Quotient.mk_zero, map_zero]
  have hall : ∀ i, x₀ ∈ Vs i := fun i =>
    Fin.reverseInduction (motive := fun i => x₀ ∈ Vs i) (by rw [htop]; trivial) key i
  have := hall 0
  rw [h0, Submodule.mem_bot] at this
  exact hx₀ this

omit [Module k M] [IsScalarTower k R M] [∀ n, Module k (W n)] [∀ n, IsScalarTower k R (W n)] in
/-- Restricting scalars to a subalgebra preserves Weyl filtrations. -/
theorem HasWeylFiltration.restrict (S : Subalgebra k R) (h : HasWeylFiltration R M W) :
    HasWeylFiltration S M W := by
  obtain ⟨m, Vs, h0, htop, hstep⟩ := h
  refine ⟨m, fun i => (Vs i).restrictScalars S,
    show (Vs 0).restrictScalars S = ⊥ by rw [h0, Submodule.restrictScalars_bot],
    show (Vs (Fin.last m)).restrictScalars S = ⊤ by rw [htop, Submodule.restrictScalars_top],
    fun i => ?_⟩
  obtain ⟨hle, n, ⟨e⟩⟩ := hstep i
  refine ⟨hle, n, ⟨?_⟩⟩
  let f : (Vs i.succ).restrictScalars S ≃ₗ[S] Vs i.succ :=
    { toFun := fun x => ⟨x, x.2⟩
      invFun := fun x => ⟨x, x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine (Submodule.Quotient.equiv _
    (((Vs i.castSucc).comap (Vs i.succ).subtype).restrictScalars S) f ?_).trans
    ((Submodule.Quotient.restrictScalarsEquiv S _).trans (e.restrictScalars S))
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    exact ⟨f.symm x, hx, rfl⟩

end SawinProp3
