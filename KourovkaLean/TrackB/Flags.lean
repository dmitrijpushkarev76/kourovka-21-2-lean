import KourovkaLean.TrackB.Gauss
import KourovkaLean.TrackB.Trans
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# The order of a group of isometries without transvections, characteristic 2

Such a group acts freely on the flags `(v, e, f)`, `Q v = 1`, `(e, f)` a system of singular vectors
that is a symplectic basis of `v^⊥/v`. The number of the flags is `|Ω^±_{2m}(q)|`.
-/

namespace Kourovka.Blueprint.Quad

open Module

theorem card_dvd_of_free {Γ X : Type*} [Group Γ] [Finite Γ] [Finite X] [MulAction Γ X]
    (h : ∀ (g : Γ) (x : X), g • x = x → g = 1) : Nat.card Γ ∣ Nat.card X := by
  classical
  haveI : Finite (Quotient (MulAction.orbitRel Γ X)) := Quotient.finite _
  haveI := Fintype.ofFinite (Quotient (MulAction.orbitRel Γ X))
  rw [Nat.card_congr (MulAction.selfEquivSigmaOrbitsQuotientStabilizer Γ X), Nat.card_sigma]
  refine Finset.dvd_sum fun ω _ ↦ ?_
  have h1 : MulAction.stabilizer Γ ω.out = ⊥ := by
    rw [eq_bot_iff]; intro g hg; exact h g _ hg
  rw [h1]
  have := Subgroup.card_eq_card_quotient_mul_card_subgroup (⊥ : Subgroup Γ)
  rw [Subgroup.card_bot, mul_one] at this
  rw [← this]

variable {F : Type*} [Field F] [Finite F] [CharP F 2] {W : Type*} [AddCommGroup W] [Module F W]
  [FiniteDimensional F W] (Q : QuadraticForm F W)

/-- The polar form. -/
def pf : W →ₗ[F] W →ₗ[F] F := QuadraticMap.polarBilin Q

omit [Finite F] [CharP F 2] [FiniteDimensional F W] in
theorem pf_apply (x y : W) : pf Q x y = QuadraticMap.polar Q x y := rfl

omit [Finite F] [CharP F 2] [FiniteDimensional F W] in
theorem Q_add (x y : W) : Q (x + y) = Q x + Q y + pf Q x y := by
  rw [pf_apply, QuadraticMap.polar]; ring

omit [Finite F] [CharP F 2] [FiniteDimensional F W] in
theorem pf_comm (x y : W) : pf Q x y = pf Q y x := QuadraticMap.polar_comm Q x y

omit [Finite F] [FiniteDimensional F W] in
theorem pf_alt (x : W) : pf Q x x = 0 := by
  rw [pf_apply, QuadraticMap.polar_self, two_smul, CharTwo.add_self_eq_zero]

/-- Square roots. -/
noncomputable def rt (a : F) : F :=
  (FiniteField.isSquare_of_char_two (CharP.ringChar_of_prime_eq_zero Nat.prime_two
    (by exact_mod_cast CharTwo.two_eq_zero (R := F))) a).choose

theorem rt_mul (a : F) : rt a * rt a = a :=
  (FiniteField.isSquare_of_char_two (CharP.ringChar_of_prime_eq_zero Nat.prime_two
    (by exact_mod_cast CharTwo.two_eq_zero (R := F))) a).choose_spec.symm

theorem rt_sq (a : F) : rt (a * a) = a := by
  have h := rt_mul (a * a)
  have h1 : (rt (a * a) + a) * (rt (a * a) + a) = 0 := by
    linear_combination h + (a * a + rt (a * a) * a) * CharTwo.two_eq_zero (R := F)
  exact CharTwo.add_eq_zero.1 (mul_self_eq_zero.1 h1)

/-- The singular symplectic systems orthogonal to `v`. -/
def SysAt (v : W) (k : ℕ) : Type _ :=
  {s : Sys (pf Q) k // ∀ p, Q (fam s p) = 0 ∧ pf Q v (fam s p) = 0}

/-- The projection of a singular system to the complement `⟨v, w⟩^⊥`. -/
noncomputable def sysAtEquiv {v w : W} (hv : Q v = 1) (hw : pf Q w v = 1) (k : ℕ) :
    SysAt Q v k ≃ Sys (restr (pf Q) (perp (pf Q) v w)) k where
  toFun s := ⟨(fun i ↦ ⟨s.1.1.1 i + pf Q w (s.1.1.1 i) • v, mem_perp.2 ⟨by
        have := (s.2 (.inl i)).2
        change pf Q v (s.1.1.1 i) = 0 at this
        simp [this, pf_alt], by simp [hw, CharTwo.add_self_eq_zero]⟩⟩,
      fun i ↦ ⟨s.1.1.2 i + pf Q w (s.1.1.2 i) • v, mem_perp.2 ⟨by
        have := (s.2 (.inr i)).2
        change pf Q v (s.1.1.2 i) = 0 at this
        simp [this, pf_alt], by simp [hw, CharTwo.add_self_eq_zero]⟩⟩), by
    intro i j
    have h1 : ∀ i, pf Q v (s.1.1.1 i) = 0 := fun i ↦ (s.2 (.inl i)).2
    have h2 : ∀ i, pf Q v (s.1.1.2 i) = 0 := fun i ↦ (s.2 (.inr i)).2
    have h1' : ∀ i, pf Q (s.1.1.1 i) v = 0 := fun i ↦ by rw [pf_comm, h1]
    have h2' : ∀ i, pf Q (s.1.1.2 i) v = 0 := fun i ↦ by rw [pf_comm, h2]
    obtain ⟨a, b, c⟩ := s.1.2 i j
    refine ⟨?_, ?_, ?_⟩ <;> rw [restr_apply] <;> simp [h1, h2, h1', h2', pf_alt, a, b, c]⟩
  invFun s := ⟨⟨(fun i ↦ (s.1.1 i : W) + rt (Q (s.1.1 i)) • v,
      fun i ↦ (s.1.2 i : W) + rt (Q (s.1.2 i)) • v), by
    intro i j
    have h1 : ∀ i, pf Q v (s.1.1 i) = 0 := fun i ↦ (mem_perp.1 (s.1.1 i).2).1
    have h2 : ∀ i, pf Q v (s.1.2 i) = 0 := fun i ↦ (mem_perp.1 (s.1.2 i).2).1
    have h1' : ∀ i, pf Q (s.1.1 i) v = 0 := fun i ↦ by rw [pf_comm, h1]
    have h2' : ∀ i, pf Q (s.1.2 i) v = 0 := fun i ↦ by rw [pf_comm, h2]
    obtain ⟨a, b, c⟩ := s.2 i j
    rw [restr_apply] at a b c
    refine ⟨?_, ?_, ?_⟩ <;> simp [h1, h2, h1', h2', pf_alt, a, b, c]⟩, by
    have key : ∀ x : perp (pf Q) v w, Q ((x : W) + rt (Q x) • v) = 0 ∧
        pf Q v ((x : W) + rt (Q x) • v) = 0 := by
      intro x
      have h := (mem_perp.1 x.2).1
      constructor
      · rw [Q_add, QuadraticMap.map_smul, rt_mul, hv, map_smul, pf_comm, h]
        simp [CharTwo.add_self_eq_zero]
      · simp [h, pf_alt]
    rintro (i | i)
    · exact key _
    · exact key _⟩
  left_inv s := by
    have key : ∀ x : W, Q x = 0 → pf Q v x = 0 →
        (x + pf Q w x • v) + rt (Q (x + pf Q w x • v)) • v = x := by
      intro x h1 h2
      have h3 : Q (x + pf Q w x • v) = pf Q w x * pf Q w x := by
        rw [Q_add, h1, QuadraticMap.map_smul, hv, map_smul, pf_comm Q x v, h2]; simp
      rw [h3, rt_sq, add_assoc, ← add_smul, CharTwo.add_self_eq_zero, zero_smul, add_zero]
    refine Subtype.ext (Subtype.ext (Prod.ext ?_ ?_)) <;> funext i
    · exact key _ (s.2 (.inl i)).1 (s.2 (.inl i)).2
    · exact key _ (s.2 (.inr i)).1 (s.2 (.inr i)).2
  right_inv s := by
    have key : ∀ x : perp (pf Q) v w, ((x : W) + rt (Q x) • v) +
        pf Q w ((x : W) + rt (Q x) • v) • v = x := by
      intro x
      rw [map_add, map_smul, hw, (mem_perp.1 x.2).2, zero_add, smul_eq_mul, mul_one, add_assoc,
        ← add_smul, CharTwo.add_self_eq_zero, zero_smul, add_zero]
    refine Subtype.ext (Prod.ext ?_ ?_) <;> funext i <;> refine Subtype.ext ?_
    · exact key _
    · exact key _

variable (hnd : ∀ x, (∀ y, QuadraticMap.polar Q x y = 0) → x = 0)
include hnd

omit [Finite F] [CharP F 2] [FiniteDimensional F W] in
theorem pf_nd (x : W) (h : ∀ y, pf Q y x = 0) : x = 0 := hnd x fun y ↦ by
  rw [← pf_apply, pf_comm]; exact h y

omit [Finite F] [CharP F 2] [FiniteDimensional F W] in
theorem exists_dual {v : W} (hv : v ≠ 0) : ∃ w, pf Q w v = 1 := by
  by_contra! h
  refine hv (pf_nd Q hnd v fun y ↦ ?_)
  by_contra hy
  exact h ((pf Q y v)⁻¹ • y) (by simp [hy])

/-- The number of flags. -/
theorem card_sysAt {v : W} (hv : Q v = 1) {k : ℕ} (hk : finrank F W = 2 * k + 2) :
    Nat.card (SysAt Q v k) = sysCount (Nat.card F) k := by
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  obtain ⟨w, hw⟩ := exists_dual Q hnd hv0
  rw [Nat.card_congr (sysAtEquiv Q hv hw k)]
  have h1 := finrank_perp (pf_alt Q) hw
  obtain ⟨m, h2, h3⟩ := card_sys _ _ (restr (pf Q) (perp (pf Q) v w)) (fun x ↦ pf_alt Q _)
    (nondeg_perp (pf_alt Q) (pf_nd Q hnd) hw) rfl
  have : m = k := by omega
  rwa [this] at h3

/-- An isometry that fixes a flag is a transvection or trivial. -/
theorem fix_flag {v : W} (hv : Q v = 1) {k : ℕ} (hk : finrank F W = 2 * k + 2) (s : SysAt Q v k)
    (g : W ≃ₗ[F] W) (hg : ∀ x, Q (g x) = Q x) (h1 : g v = v) (h2 : ∀ p, g (fam s.1 p) = fam s.1 p) :
    (∀ x, g x = x) ∨ ∀ x, g x = x + QuadraticMap.polar Q x v • v := by
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  obtain ⟨w, hw⟩ := exists_dual Q hnd hv0
  have hinv : ∀ x y, pf Q (g x) (g y) = pf Q x y := fun x y ↦ by
    simp only [pf_apply, QuadraticMap.polar, ← map_add, hg]
  -- the orthogonal space of the flag is `⟨v⟩`
  have horth : ∀ d, pf Q v d = 0 → (∀ p, pf Q (fam s.1 p) d = 0) → d = pf Q w d • v := by
    intro d hd hdp
    have hc : d + pf Q w d • v ∈ perp (pf Q) v w := mem_perp.2
      ⟨by simp [hd, pf_alt], by simp [hw, CharTwo.add_self_eq_zero]⟩
    set s' := sysAtEquiv Q hv hw k s with hs'
    have h3 := finrank_perp (pf_alt Q) hw
    have hsp := fam_span (ω := restr (pf Q) (perp (pf Q) v w)) (fun x ↦ pf_alt Q _) s' (by omega)
    have hfam : ∀ p, ((fam (V := perp (pf Q) v w) s' p : perp (pf Q) v w) : W) = fam s.1 p + pf Q w (fam s.1 p) • v := by
      rintro (i | i) <;> rfl
    have h4 : (⟨_, hc⟩ : perp (pf Q) v w) = 0 := by
      refine nondeg_perp (pf_alt Q) (pf_nd Q hnd) hw _ fun u ↦ ?_
      have hu : u ∈ Submodule.span F (Set.range (fam s')) := by rw [hsp]; trivial
      induction hu using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨p, rfl⟩ := hx
        rw [restr_apply, hfam]
        have h5 : pf Q (fam s.1 p) v = 0 := by rw [pf_comm]; exact (s.2 p).2
        simp [hdp, hd, h5, pf_alt]
      | zero => simp
      | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
      | smul a x _ hx => rw [map_smul, LinearMap.smul_apply, hx, smul_zero]
    have h5 : d + pf Q w d • v = 0 := congrArg Subtype.val h4
    have h6 : (d + pf Q w d • v) + pf Q w d • v = pf Q w d • v := by rw [h5, zero_add]
    rwa [add_assoc, ← add_smul, CharTwo.add_self_eq_zero, zero_smul, add_zero] at h6
  let t : W →ₗ[F] F := (pf Q w).comp (g.toLinearMap - LinearMap.id)
  have ht : ∀ x, g x = x + t x • v := by
    intro x
    have h3 := horth (g x - x)
      (by rw [map_sub]; conv_lhs => enter [1]; rw [← h1]
          rw [hinv, sub_self])
      (fun p ↦ by rw [map_sub]; conv_lhs => enter [1]; rw [← h2 p]
                  rw [hinv, sub_self])
    have h4 : t x = pf Q w (g x - x) := rfl
    rw [h4, ← h3]; abel
  have ht2 : ∀ x, t x = 0 ∨ t x = pf Q x v := by
    intro x
    have h3 := hg x
    rw [ht, Q_add, QuadraticMap.map_smul, hv, map_smul, smul_eq_mul, smul_eq_mul, mul_one] at h3
    have h4 : t x * (t x + pf Q x v) = 0 := by linear_combination h3
    rcases mul_eq_zero.1 h4 with h5 | h5
    · exact .inl h5
    · exact .inr (CharTwo.add_eq_zero.1 h5)
  by_cases hx : ∃ x, t x = 0 ∧ pf Q x v ≠ 0
  · left
    obtain ⟨x₀, h3, h4⟩ := hx
    intro x
    suffices t x = 0 by rw [ht, this, zero_smul, add_zero]
    by_contra h5
    have h6 := (ht2 x).resolve_left h5
    set c := pf Q x₀ v * (pf Q x v)⁻¹ with hc
    have h7 : pf Q (x₀ + c • x) v = 0 := by
      have : pf Q x v ≠ 0 := h6 ▸ h5
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hc]
      field_simp
      linear_combination pf Q x₀ v * CharTwo.two_eq_zero (R := F)
    have h8 : t (x₀ + c • x) = 0 := (ht2 _).elim id fun h ↦ h.trans h7
    rw [map_add, h3, zero_add, map_smul, smul_eq_mul] at h8
    rcases mul_eq_zero.1 h8 with h9 | h9
    · rcases mul_eq_zero.1 (hc ▸ h9) with h10 | h10
      · exact h4 h10
      · exact h5 (h6.trans (inv_eq_zero.1 h10))
    · exact h5 h9
  · right
    push_neg at hx
    intro x
    rw [ht, ← pf_apply]
    rcases ht2 x with h | h
    · rw [h, hx x h]
    · rw [h]

/-- The order of a group of isometries without transvections. -/
theorem card_isometries {k : ℕ} (hk : finrank F W = 2 * k + 2) {Γ : Type*} [Group Γ] [Finite Γ]
    (ρ : Γ →* (W ≃ₗ[F] W)) (hρ : Function.Injective ρ) (hQ : ∀ s x, Q (ρ s x) = Q x)
    (hT : ∀ s v, Q v = 1 → ¬ ∀ x, ρ s x = x + QuadraticMap.polar Q x v • v) :
    Nat.card Γ ∣ Nat.card {v // Q v = 1} * sysCount (Nat.card F) k := by
  classical
  haveI : Finite W := Module.finite_of_finite F
  let X := Σ v : {v // Q v = 1}, SysAt Q v.1 k
  haveI : ∀ v, Finite (SysAt Q v k) := fun v ↦ by
    haveI : Finite (Sys (pf Q) k) := Subtype.finite
    exact Subtype.finite
  have hinv : ∀ s x y, pf Q (ρ s x) (ρ s y) = pf Q x y := fun s x y ↦ by
    simp only [pf_apply, QuadraticMap.polar, ← map_add, hQ]
  let act : Γ → X → X := fun g x ↦ ⟨⟨ρ g x.1.1, by rw [hQ]; exact x.1.2⟩,
    ⟨⟨(fun i ↦ ρ g (x.2.1.1.1 i), fun i ↦ ρ g (x.2.1.1.2 i)), fun i j ↦ by
      simp only [hinv]; exact x.2.1.2 i j⟩, by
      rintro (i | i)
      · exact ⟨(hQ _ _).trans (x.2.2 (.inl i)).1, (hinv _ _ _).trans (x.2.2 (.inl i)).2⟩
      · exact ⟨(hQ _ _).trans (x.2.2 (.inr i)).1, (hinv _ _ _).trans (x.2.2 (.inr i)).2⟩⟩⟩
  have hext : ∀ x y : X, x.1.1 = y.1.1 → (∀ p, fam x.2.1 p = fam y.2.1 p) → x = y := by
    rintro ⟨⟨v, hv⟩, ⟨⟨⟨e, f⟩, h1⟩, h2⟩⟩ ⟨⟨v', hv'⟩, ⟨⟨⟨e', f'⟩, h1'⟩, h2'⟩⟩ h3 h4
    obtain rfl : v = v' := h3
    obtain rfl : e = e' := funext fun i ↦ h4 (.inl i)
    obtain rfl : f = f' := funext fun i ↦ h4 (.inr i)
    rfl
  have hfam : ∀ g x p, fam (act g x).2.1 p = ρ g (fam x.2.1 p) := by
    rintro g x (i | i) <;> rfl
  letI : MulAction Γ X :=
    { smul := act
      one_smul := fun x ↦ hext _ _ (by
        change ρ 1 x.1.1 = _; rw [map_one]; rfl) fun p ↦ by
        refine (hfam 1 x p).trans ?_; rw [map_one]; rfl
      mul_smul := fun g h x ↦ hext _ _ (by
        change ρ (g * h) x.1.1 = ρ g (ρ h x.1.1); rw [map_mul]; rfl) fun p ↦ by
        refine (hfam (g * h) x p).trans ?_
        refine Eq.trans ?_ (hfam g (act h x) p).symm
        rw [hfam, map_mul]; rfl }
  have hfree : ∀ (g : Γ) (x : X), g • x = x → g = 1 := by
    intro g x hx
    have h1 : ρ g x.1.1 = x.1.1 := congrArg (fun y : X ↦ y.1.1) hx
    have h2 : ∀ p, ρ g (fam x.2.1 p) = fam x.2.1 p := fun p ↦ by
      rw [← hfam]; exact congrArg (fun y : X ↦ fam y.2.1 p) hx
    rcases fix_flag Q hnd x.1.2 hk x.2 (ρ g) (hQ g) h1 h2 with h | h
    · exact hρ (by rw [map_one]; exact LinearEquiv.ext h)
    · exact absurd h (hT g _ x.1.2)
  have h1 := card_dvd_of_free hfree
  haveI := Fintype.ofFinite {v // Q v = 1}
  rw [Nat.card_sigma, Finset.sum_congr rfl fun v _ ↦ card_sysAt Q hnd v.2 hk, Finset.sum_const,
    Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul] at h1
  exact h1

end Kourovka.Blueprint.Quad
