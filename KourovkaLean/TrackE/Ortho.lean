import KourovkaLean.TrackE.Quad
import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.SpinorNorm.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# Isometries of quadratic spaces: `V = [V,a] ⊥ C_V(a)`, the group of `C_V(a)`, spinor norms
-/

namespace Kourovka.Blueprint.TrackE

open Module QuadraticMap

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] {Q : QuadraticForm F V}

theorem iso_polar {h : V ≃ₗ[F] V} (hh : ∀ x, Q (h x) = Q x) (x y : V) :
    polar Q (h x) (h y) = polar Q x y := by
  simp only [polar, ← map_add, hh]

/-- `[V,a]`. -/
def Wsp (a : V ≃ₗ[F] V) : Submodule F V := LinearMap.range ((a : V →ₗ[F] V) - LinearMap.id)

/-- `C_V(a)`. -/
def Usp (a : V ≃ₗ[F] V) : Submodule F V := LinearMap.ker ((a : V →ₗ[F] V) - LinearMap.id)

theorem mem_Usp {a : V ≃ₗ[F] V} {x : V} : x ∈ Usp a ↔ a x = x := by
  rw [Usp, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]; rfl

theorem sub_mem_Wsp (a : V ≃ₗ[F] V) (x : V) : a x - x ∈ Wsp a := ⟨x, rfl⟩

theorem orth_WU {a : V ≃ₗ[F] V} (ha : ∀ x, Q (a x) = Q x) {w y : V} (hw : w ∈ Wsp a) (hy : y ∈ Usp a) :
    polar Q w y = 0 := by
  obtain ⟨x, rfl⟩ := hw
  have h1 := iso_polar ha x y
  rw [mem_Usp.1 hy] at h1
  change polar Q (a x - x) y = 0
  rw [polar_sub_left, h1, sub_self]

/-- `V = [V,a] + C_V(a)`. -/
theorem exists_WU {a : V ≃ₗ[F] V} {u : ℕ} (hu : (u : F) ≠ 0) (hau : a ^ u = 1) (x : V) :
    ∃ w ∈ Wsp a, ∃ y ∈ Usp a, x = w + y := by
  have hpow : ∀ i : ℕ, (a ^ i) x - x ∈ Wsp a := by
    intro i
    induction i with
    | zero => rw [pow_zero]; simp
    | succ i ih =>
      have := (Wsp a).add_mem (sub_mem_Wsp a ((a ^ i) x)) ih
      rw [sub_add_sub_cancel] at this
      rw [pow_succ']; exact this
  let S := ∑ i ∈ Finset.range u, (a ^ i) x
  have hS : a S = S := by
    have h1 : a S = ∑ i ∈ Finset.range u, (a ^ (i + 1)) x := by
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ']; rfl
    have h2 := Finset.sum_range_succ (fun i ↦ (a ^ i) x) u
    rw [Finset.sum_range_succ', hau, pow_zero] at h2
    rw [h1]; exact add_right_cancel h2
  have hW : S - (u : F) • x ∈ Wsp a := by
    have : S - (u : F) • x = ∑ i ∈ Finset.range u, ((a ^ i) x - x) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]
    rw [this]; exact Submodule.sum_mem _ fun i _ ↦ hpow i
  refine ⟨-((u : F)⁻¹ • (S - (u : F) • x)), Submodule.neg_mem _ (Submodule.smul_mem _ _ hW),
    (u : F)⁻¹ • S, mem_Usp.2 (by rw [map_smul, hS]), ?_⟩
  rw [smul_sub, smul_smul, inv_mul_cancel₀ hu, one_smul]; abel

theorem pnd_U (hP : PND Q) {a : V ≃ₗ[F] V} (ha : ∀ x, Q (a x) = Q x) {u : ℕ} (hu : (u : F) ≠ 0)
    (hau : a ^ u = 1) : PND (Q.restrict (Usp a)) := by
  intro y hy
  refine Subtype.ext (hP y fun x ↦ ?_)
  obtain ⟨w, hw, z, hz, rfl⟩ := exists_WU hu hau x
  rw [polar_add_right, polar_comm Q (y : V) w, orth_WU ha hw y.2, zero_add]
  exact hy ⟨z, hz⟩

theorem pnd_W (hP : PND Q) {a : V ≃ₗ[F] V} (ha : ∀ x, Q (a x) = Q x) {u : ℕ} (hu : (u : F) ≠ 0)
    (hau : a ^ u = 1) : PND (Q.restrict (Wsp a)) := by
  intro w hw
  refine Subtype.ext (hP w fun x ↦ ?_)
  obtain ⟨w', hw', z, hz, rfl⟩ := exists_WU hu hau x
  rw [polar_add_right, orth_WU ha w.2 hz, add_zero]
  exact hw ⟨w', hw'⟩

theorem finrank_WU [Module.Finite F V] (a : V ≃ₗ[F] V) :
    finrank F (Wsp a) + finrank F (Usp a) = finrank F V :=
  LinearMap.finrank_range_add_finrank_ker _

/-- `a` acts on the singular vectors. -/
theorem count_fixed [Finite V] {u : ℕ} [Fact u.Prime] (Q : QuadraticForm F V) (a : V ≃ₗ[F] V)
    (ha : ∀ x, Q (a x) = Q x) (hau : a ^ u = 1) :
    Nat.card {v : V // Q v = 0} ≡ Nat.card {y : Usp a // Q.restrict (Usp a) y = 0} [MOD u] := by
  classical
  haveI := Fintype.ofFinite V
  let f : {v : V // Q v = 0} → {v : V // Q v = 0} := fun v ↦ ⟨a v, (ha v).trans v.2⟩
  have hf : ∀ n (v : {v : V // Q v = 0}), ((f^[n] v : {v : V // Q v = 0}) : V) = (a ^ n) v := by
    intro n
    induction n with
    | zero => intro v; rfl
    | succ n ih => intro v; rw [Function.iterate_succ_apply', pow_succ']; exact congrArg a (ih v)
  have h1 := Equiv.Perm.card_fixedPoints_modEq (f := f) (p := u) (n := 1) (by
    funext v
    refine Subtype.ext ?_
    rw [hf, pow_one, hau]; rfl)
  rw [Nat.card_eq_fintype_card]
  refine h1.trans ?_
  rw [← Nat.card_eq_fintype_card]
  refine (Nat.card_congr ?_).symm ▸ rfl
  exact
    { invFun := fun y ↦ ⟨⟨y.1.1, y.2⟩, Subtype.ext (mem_Usp.1 y.1.2)⟩
      toFun := fun v ↦ ⟨⟨v.1.1, mem_Usp.2 (congrArg Subtype.val v.2)⟩, v.1.2⟩
      left_inv := fun y ↦ rfl
      right_inv := fun v ↦ rfl }

theorem pair_scalar [Invertible (2 : F)] (n : V) : polar Q n n = 2 * Q n := by
  rw [polar_self, nsmul_eq_mul]; norm_num

/-- An isometry of determinant 1 that fixes the hyperplane orthogonal to `n` is trivial. -/
theorem fix_hyper [Module.Finite F V] [Invertible (2 : F)] (hP : PND Q) {h : V ≃ₗ[F] V}
    (hh : ∀ x, Q (h x) = Q x) (hdet : LinearEquiv.det h = 1) {n : V} (hn : Q n ≠ 0)
    (hf : ∀ z, polar Q n z = 0 → h z = z) : h = 1 := by
  have h2 : (2 : F) ≠ 0 := Invertible.ne_zero 2
  have hnn : polar Q n n ≠ 0 := by rw [pair_scalar]; exact mul_ne_zero h2 hn
  let c := polar Q (h n) n / polar Q n n
  have hr : h n - c • n = 0 := by
    refine hP _ fun x ↦ ?_
    let t := polar Q n x / polar Q n n
    have hz : polar Q n (x - t • n) = 0 := by
      rw [polar_sub_right, polar_smul_right, smul_eq_mul, div_mul_cancel₀ _ hnn, sub_self]
    have h3 := iso_polar hh n (x - t • n)
    rw [hf _ hz, hz] at h3
    have h4 : x = (x - t • n) + t • n := by abel
    rw [h4, polar_add_right, polar_sub_left, polar_sub_left, h3, polar_smul_left, hz, polar_smul_right,
      polar_smul_left, polar_smul_right]
    simp only [smul_eq_mul]
    rw [div_mul_cancel₀ _ hnn]; ring
  have hc : h n = c • n := sub_eq_zero.1 hr
  have hc2 : c = 1 ∨ c = -1 := by
    have h3 := hh n
    rw [hc, QuadraticMap.map_smul, smul_eq_mul] at h3
    exact mul_self_eq_one_iff.1 (mul_right_cancel₀ hn (h3.trans (one_mul _).symm))
  have hdec : ∀ x, x = (x - (polar Q n x / polar Q n n) • n) + (polar Q n x / polar Q n n) • n :=
    fun x ↦ by abel
  have hz : ∀ x, polar Q n (x - (polar Q n x / polar Q n n) • n) = 0 := fun x ↦ by
    rw [polar_sub_right, polar_smul_right, smul_eq_mul, div_mul_cancel₀ _ hnn, sub_self]
  rcases hc2 with h1 | h1
  · refine LinearEquiv.ext fun x ↦ ?_
    rw [hdec x, map_add, map_smul, hf _ (hz x), hc, h1, one_smul]; rfl
  · exfalso
    letI : Invertible (Q n) := invertibleOfNonzero hn
    have h3 : h = TauCeti.QuadraticMap.reflection Q n := by
      refine LinearEquiv.ext fun x ↦ ?_
      rw [hdec x, map_add, map_smul, hf _ (hz x), hc, h1, map_add, map_smul,
        TauCeti.QuadraticMap.reflection_apply_of_polar_eq_zero Q n (hz x),
        TauCeti.QuadraticMap.reflection_apply_self, neg_smul, one_smul]
    rw [h3, TauCeti.QuadraticMap.det_reflection] at hdet
    have h4 : (-1 : F) = 1 := congrArg Units.val hdet
    apply h2
    linear_combination -h4

/-! ## The group of `C_V(a)` for `dim C_V(a) ≤ 2` -/

section Plane

variable [Module.Finite F V] [Invertible (2 : F)] {a h : V ≃ₗ[F] V} {u : ℕ}

/-- `dim C_V(a) ≤ 1`. -/
theorem trivial_of_le_one (hP : PND Q) (ha : ∀ x, Q (a x) = Q x) (hu : (u : F) ≠ 0)
    (hau : a ^ u = 1) (hh : ∀ x, Q (h x) = Q x) (hdet : LinearEquiv.det h = 1)
    (hW : ∀ w ∈ Wsp a, h w = w) (hd : finrank F (Usp a) ≤ 1) : h = 1 := by
  by_cases h0 : Usp a = ⊥
  · refine LinearEquiv.ext fun x ↦ ?_
    obtain ⟨w, hw, y, hy, rfl⟩ := exists_WU hu hau x
    rw [h0, Submodule.mem_bot] at hy
    rw [hy, add_zero, hW w hw]; rfl
  · obtain ⟨n, hn, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
    have hspan : ∀ y ∈ Usp a, ∃ t : F, y = t • n := by
      intro y hy
      have h1 : finrank F (Usp a) = 1 := le_antisymm hd
        (Submodule.one_le_finrank_iff.2 h0)
      obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_nonzero' (⟨n, hn⟩ : Usp a)
        (fun h ↦ hn0 (congrArg Subtype.val h))).1 h1 ⟨y, hy⟩
      exact ⟨t, (congrArg Subtype.val ht).symm⟩
    have hQn : Q n ≠ 0 := by
      intro hq
      have := pnd_U hP ha hu hau ⟨n, hn⟩ fun y ↦ by
        obtain ⟨t, ht⟩ := hspan y y.2
        change polar Q n (y : V) = 0
        rw [ht, polar_smul_right, pair_scalar, hq]; simp
      exact hn0 (congrArg Subtype.val this)
    refine fix_hyper hP hh hdet hQn fun z hz ↦ ?_
    obtain ⟨w, hw, y, hy, rfl⟩ := exists_WU hu hau z
    obtain ⟨t, rfl⟩ := hspan y hy
    rw [polar_add_right, polar_comm Q n w, orth_WU ha hw hn, zero_add, polar_smul_right, pair_scalar,
      smul_eq_mul] at hz
    have ht : t = 0 := (mul_eq_zero.1 hz).resolve_right (mul_ne_zero (Invertible.ne_zero 2) hQn)
    rw [ht, zero_smul, add_zero, hW w hw]

/-- In a plane, a vector `v` with `Q v ≠ 0` has an orthogonal vector `n` with `Q n ≠ 0`, and the two
span. -/
theorem exists_orth (hP : PND Q) (ha : ∀ x, Q (a x) = Q x) (hu : (u : F) ≠ 0)
    (hau : a ^ u = 1) (hd : finrank F (Usp a) = 2) {v : V} (hv : v ∈ Usp a) (hQv : Q v ≠ 0) :
    ∃ n ∈ Usp a, Q n ≠ 0 ∧ polar Q v n = 0 ∧ ∀ y ∈ Usp a, ∃ s t : F, y = s • v + t • n := by
  have h2 : (2 : F) ≠ 0 := Invertible.ne_zero 2
  have hvv : polar Q v v ≠ 0 := by rw [pair_scalar]; exact mul_ne_zero h2 hQv
  obtain ⟨n, hn, hn0, hvn⟩ : ∃ n ∈ Usp a, n ≠ 0 ∧ polar Q v n = 0 := by
    let ℓ : Usp a →ₗ[F] F := (Q.polarBilin v).comp (Usp a).subtype
    have h1 := LinearMap.finrank_range_add_finrank_ker ℓ
    have h3 : finrank F (LinearMap.range ℓ) ≤ 1 := by
      have := Submodule.finrank_le (LinearMap.range ℓ); rwa [finrank_self] at this
    have h4 : LinearMap.ker ℓ ≠ ⊥ := by
      intro h; rw [h, finrank_bot] at h1; omega
    obtain ⟨n, hn, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h4
    exact ⟨n, n.2, fun h ↦ hn0 (Subtype.ext h), hn⟩
  have hli : LinearIndependent F ![(⟨v, hv⟩ : Usp a), ⟨n, hn⟩] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h1 : s • v + t • n = 0 := congrArg Subtype.val hst
    have h3 : s = 0 := by
      have := congrArg (polar Q v) h1
      rw [polar_add_right, polar_smul_right, polar_smul_right, hvn, polar_zero_right] at this
      rw [smul_zero, add_zero, smul_eq_mul] at this
      exact (mul_eq_zero.1 this).resolve_right hvv
    rw [h3, zero_smul, zero_add] at h1
    exact ⟨h3, (smul_eq_zero.1 h1).resolve_right hn0⟩
  have hspan : ∀ y ∈ Usp a, ∃ s t : F, y = s • v + t • n := by
    intro y hy
    have h1 := hli.span_eq_top_of_card_eq_finrank (by rw [hd]; rfl)
    have h3 : (⟨y, hy⟩ : Usp a) ∈ Submodule.span F (Set.range ![(⟨v, hv⟩ : Usp a), ⟨n, hn⟩]) := by
      rw [h1]; trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at h3
    obtain ⟨c, hc⟩ := h3
    rw [Fin.sum_univ_two] at hc
    exact ⟨c 0, c 1, (congrArg Subtype.val hc).symm⟩
  refine ⟨n, hn, fun hq ↦ hn0 ?_, hvn, hspan⟩
  have := pnd_U hP ha hu hau ⟨n, hn⟩ fun y ↦ by
    obtain ⟨s, t, hst⟩ := hspan y y.2
    change polar Q n (y : V) = 0
    rw [hst, polar_add_right, polar_smul_right, polar_smul_right, polar_comm Q n v, hvn, pair_scalar, hq]
    simp
  exact congrArg Subtype.val this

/-- `dim C_V(a) = 2`: an isometry of determinant 1, trivial on `[V,a]` and on a vector of `C_V(a)`
with `Q v ≠ 0`, is trivial. -/
theorem trivial_of_fix (hP : PND Q) (ha : ∀ x, Q (a x) = Q x) (hu : (u : F) ≠ 0)
    (hau : a ^ u = 1) (hh : ∀ x, Q (h x) = Q x) (hdet : LinearEquiv.det h = 1)
    (hW : ∀ w ∈ Wsp a, h w = w) (hd : finrank F (Usp a) = 2) {v : V} (hv : v ∈ Usp a) (hQv : Q v ≠ 0)
    (hhv : h v = v) : h = 1 := by
  obtain ⟨n, hn, hQn, hvn, hspan⟩ := exists_orth hP ha hu hau hd hv hQv
  refine fix_hyper hP hh hdet hQn fun z hz ↦ ?_
  obtain ⟨w, hw, y, hy, rfl⟩ := exists_WU hu hau z
  obtain ⟨s, t, rfl⟩ := hspan y hy
  rw [polar_add_right, polar_comm Q n w, orth_WU ha hw hn, zero_add, polar_add_right,
    polar_smul_right, polar_smul_right, polar_comm Q n v, hvn, smul_zero, zero_add, pair_scalar,
    smul_eq_mul] at hz
  have ht : t = 0 := (mul_eq_zero.1 hz).resolve_right (mul_ne_zero (Invertible.ne_zero 2) hQn)
  rw [ht, zero_smul, add_zero, map_add, map_smul, hhv, hW w hw]

end Plane

/-! ## The number of vectors with `Q v = 1` in a plane -/

theorem card_sphere [Finite F] [Module.Finite F V] (h2 : (2 : F) ≠ 0) (hP : PND Q)
    (hd : finrank F V = 2) : Nat.card {v : V // Q v = 0} +
      (Nat.card F - 1) * Nat.card {v : V // Q v = 1} = Nat.card F ^ 2 := by
  classical
  haveI : Finite V := Module.finite_of_finite F
  let Q' : QuadraticForm F (V × F) := Q.prod (-(QuadraticMap.sq : QuadraticForm F F))
  have hQ' : ∀ v z, Q' (v, z) = Q v - z * z := fun v z ↦ by
    simp [Q', QuadraticMap.prod_apply, QuadraticMap.sq_apply, sub_eq_add_neg]
  have hpol : ∀ v z v' z', polar Q' (v, z) (v', z') = polar Q v v' - 2 * (z * z') := by
    intro v z v' z'
    simp only [polar, Prod.mk_add_mk, hQ']; ring
  have hP' : PND Q' := by
    rintro ⟨v, z⟩ hv
    have h1 : v = 0 := hP v fun y ↦ by have := hv (y, 0); rw [hpol] at this; simpa using this
    have h3 := hv (0, 1)
    rw [hpol] at h3
    have : z = 0 := by simpa [polar_zero_right, h2] using h3
    rw [h1, this]; rfl
  have hd' : finrank F (V × F) = 3 := by rw [finrank_prod, finrank_self, hd]
  obtain ⟨e, he, he0⟩ := exists_isotropic (QuadraticForm.not_anisotropic_of_finite Q' (by omega))
  obtain ⟨f, hp⟩ := exists_pair hP' he he0
  have h3 := finrank_cpl hp
  have h4 := card_cpl hp
  have h5 : finrank F (cpl Q' e f) = 1 := by omega
  rw [Module.natCard_eq_pow_finrank (K := F) (V := cpl Q' e f), h5, pow_one] at h4
  have h6 : Nat.card {w : cpl Q' e f // Q'.restrict (cpl Q' e f) w = 0} = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨?_⟩, ⟨⟨0, QuadraticMap.map_zero _⟩⟩⟩
    have key : ∀ w : cpl Q' e f, Q'.restrict (cpl Q' e f) w = 0 → w = 0 := by
      intro w hw
      by_contra hw0
      refine hw0 (pnd_cpl hp hP' w fun y ↦ ?_)
      obtain ⟨t, rfl⟩ := (finrank_eq_one_iff_of_nonzero' w hw0).1 h5 y
      rw [polar_smul_right, polar_self, hw]; simp
    rintro ⟨w, hw⟩ ⟨w', hw'⟩
    exact Subtype.ext ((key w hw).trans (key w' hw').symm)
  rw [h6, mul_one] at h4
  let g : {x : V × F // Q' x = 0} ≃ {v : V // Q v = 0} ⊕ ({z : F // z ≠ 0} × {v : V // Q v = 1}) :=
    { toFun := fun x ↦ if hz : x.1.2 = 0 then .inl ⟨x.1.1, by
          have := x.2
          rw [show x.1 = (x.1.1, x.1.2) from rfl, hQ', hz, mul_zero, sub_zero] at this; exact this⟩
        else .inr (⟨x.1.2, hz⟩, ⟨x.1.2⁻¹ • x.1.1, by
          have := x.2
          rw [show x.1 = (x.1.1, x.1.2) from rfl, hQ', sub_eq_zero] at this
          rw [QuadraticMap.map_smul, this, smul_eq_mul]
          field_simp⟩)
      invFun := fun
        | .inl v => ⟨(v, 0), by rw [hQ', v.2]; ring⟩
        | .inr (z, v) => ⟨(z.1 • v.1, z), by rw [hQ', QuadraticMap.map_smul, v.2]; simp⟩
      left_inv := by
        rintro ⟨⟨v, z⟩, hx⟩
        by_cases hz : z = 0
        · subst hz; simp
        · simp [hz, smul_smul]
      right_inv := by
        rintro (⟨v, hv⟩ | ⟨⟨z, hz⟩, ⟨v, hv⟩⟩)
        · simp
        · simp [hz, smul_smul] }
  rw [Nat.card_congr g, Nat.card_sum, Nat.card_prod] at h4
  have h7 : Nat.card {z : F // z ≠ 0} = Nat.card F - 1 := by
    haveI := Fintype.ofFinite F
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq]
  rw [h7] at h4
  rw [pow_two]
  omega

/-- A group that acts with trivial stabilizers. -/
theorem card_dvd_of_free {P Y : Type*} [Group P] [Finite P] [MulAction P Y] [Finite Y]
    (h : ∀ (g : P) (y : Y), g • y = y → g = 1) : Nat.card P ∣ Nat.card Y := by
  classical
  have hst : ∀ y : Y, MulAction.stabilizer P y = ⊥ := fun y ↦
    (Subgroup.eq_bot_iff_forall _).2 fun g hg ↦ h g y hg
  haveI := Fintype.ofFinite Y
  haveI := Fintype.ofFinite (Quotient (MulAction.orbitRel P Y))
  rw [Nat.card_congr (MulAction.selfEquivSigmaOrbitsQuotientStabilizer P Y), Nat.card_sigma]
  refine Finset.dvd_sum fun y _ ↦ ?_
  rw [hst]
  exact dvd_of_eq (Nat.card_congr (QuotientGroup.quotientBot (G := P)).toEquiv).symm

/-! ## Spinor norms -/

/-- An isometry that is `-1` on orthogonal vectors `v i` and `1` on their complement has spinor norm
`∏ Q(v i)`. -/
theorem spinor_prod [Module.Finite F V] [Invertible (2 : F)] (hQ : Q.Nondegenerate) {k : ℕ}
    (v : Fin k → V) (hv : ∀ i, Q (v i) ≠ 0) (ho : ∀ i j, i ≠ j → polar Q (v i) (v j) = 0)
    (g : TauCeti.QuadraticMap.specialOrthogonalGroup Q)
    (h1 : ∀ i, (g : V ≃ₗ[F] V) (v i) = -v i)
    (h2 : ∀ z, (∀ i, polar Q (v i) z = 0) → (g : V ≃ₗ[F] V) z = z)
    (hg : g ∈ (CliffordAlgebra.spinorNorm Q hQ).ker) : IsSquare (∏ i, Q (v i)) := by
  letI : ∀ i, Invertible (Q (v i)) := fun i ↦ invertibleOfNonzero (hv i)
  let R := (List.ofFn fun i ↦ TauCeti.QuadraticMap.reflectionOrthogonal Q (v i)).prod
  have key : ∀ (k : ℕ) (v : Fin k → V) [∀ i, Invertible (Q (v i))],
      (∀ i j, i ≠ j → polar Q (v i) (v j) = 0) →
      (∀ i, ((List.ofFn fun i ↦ TauCeti.QuadraticMap.reflectionOrthogonal Q (v i)).prod :
        V ≃ₗ[F] V) (v i) = -v i) ∧
      ∀ z, (∀ i, polar Q (v i) z = 0) →
        ((List.ofFn fun i ↦ TauCeti.QuadraticMap.reflectionOrthogonal Q (v i)).prod :
          V ≃ₗ[F] V) z = z := by
    intro k
    induction k with
    | zero => intro v _ _; exact ⟨fun i ↦ i.elim0, fun z _ ↦ by simp⟩
    | succ k ih =>
      intro v _ ho
      obtain ⟨i1, i2⟩ := ih (fun i ↦ v i.succ) fun i j hij ↦ ho _ _ fun h ↦ hij (Fin.succ_injective _ h)
      have hprod : ∀ z, ((List.ofFn fun i ↦ TauCeti.QuadraticMap.reflectionOrthogonal Q (v i)).prod :
          V ≃ₗ[F] V) z = TauCeti.QuadraticMap.reflection Q (v 0)
            (((List.ofFn fun i : Fin k ↦ TauCeti.QuadraticMap.reflectionOrthogonal Q (v i.succ)).prod :
              V ≃ₗ[F] V) z) := by
        intro z
        rw [List.ofFn_succ, List.prod_cons, Subgroup.coe_mul,
          TauCeti.QuadraticMap.coe_reflectionOrthogonal]; rfl
      constructor
      · intro i
        rw [hprod]
        refine Fin.cases ?_ (fun i ↦ ?_) i
        · rw [i2 _ fun j ↦ ho _ _ (Fin.succ_ne_zero j), TauCeti.QuadraticMap.reflection_apply_self]
        · rw [i1 i, map_neg, TauCeti.QuadraticMap.reflection_apply_of_polar_eq_zero Q (v 0)
            (ho _ _ (Fin.succ_ne_zero i).symm)]
      · intro z hz
        rw [hprod, i2 z fun i ↦ hz _,
          TauCeti.QuadraticMap.reflection_apply_of_polar_eq_zero Q (v 0) (hz 0)]
  obtain ⟨k1, k2⟩ := key k v ho
  have hnn : ∀ i, polar Q (v i) (v i) ≠ 0 := fun i ↦ by
    rw [pair_scalar]; exact mul_ne_zero (Invertible.ne_zero 2) (hv i)
  have hR : specialOrthogonalToOrthogonal Q g = R := by
    refine Subtype.ext (LinearEquiv.ext fun x ↦ ?_)
    let y := ∑ i, (polar Q (v i) x / polar Q (v i) (v i)) • v i
    have hy : ∀ i, polar Q (v i) (x - y) = 0 := by
      intro i
      have h3 : polar Q (v i) y = polar Q (v i) x := by
        change Q.polarBilin (v i) y = _
        rw [map_sum, Finset.sum_eq_single i]
        · rw [map_smul]
          change _ • polar Q (v i) (v i) = _
          rw [smul_eq_mul, div_mul_cancel₀ _ (hnn i)]
        · intro j _ hj
          rw [map_smul]
          change _ • polar Q (v i) (v j) = _
          rw [ho i j hj.symm, smul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [polar_sub_right, h3, sub_self]
    have hx : x = (x - y) + y := by abel
    have e1 : ((specialOrthogonalToOrthogonal Q g : TauCeti.QuadraticMap.orthogonalGroup Q) :
        V ≃ₗ[F] V) = (g : V ≃ₗ[F] V) := coe_specialOrthogonalToOrthogonal g
    rw [e1, hx, map_add, map_add, h2 _ hy, k2 _ hy, map_sum, map_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, map_smul, h1, k1]
  rw [MonoidHom.mem_ker, CliffordAlgebra.spinorNorm_apply, hR,
    CliffordAlgebra.orthogonalSpinorNorm_prod_ofFn_reflectionOrthogonal,
    TauCeti.squareClassHom_eq_one_iff] at hg
  have := hg.map (Units.coeHom F)
  rw [map_prod] at this
  simpa using this

/-- An orthogonal basis of a nondegenerate space. -/
theorem exists_obasis [Module.Finite F V] [Invertible (2 : F)] (hP : PND Q) {k : ℕ}
    (hk : finrank F V = k) : ∃ b : Basis (Fin k) F V, (∀ i j, i ≠ j → polar Q (b i) (b j) = 0) ∧
      ∀ i, Q (b i) ≠ 0 := by
  subst hk
  obtain ⟨b, hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := Q.polarBilin)
    ⟨fun x y ↦ polar_comm Q x y⟩
  have ho : ∀ i j, i ≠ j → polar Q (b i) (b j) = 0 := fun i j hij ↦ hb hij
  refine ⟨b, ho, fun i hi ↦ b.ne_zero i (hP _ fun y ↦ ?_)⟩
  have h1 : Q.polarBilin (b i) = 0 := b.ext fun j ↦ by
    by_cases hij : i = j
    · subst hij
      change polar Q (b i) (b i) = 0
      rw [pair_scalar, hi, mul_zero]
    · exact ho i j hij
  exact congrArg (fun f ↦ f y) h1

end Kourovka.Blueprint.TrackE
