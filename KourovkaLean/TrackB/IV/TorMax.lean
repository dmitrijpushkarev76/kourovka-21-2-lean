import KourovkaLean.TrackB.IV.TorRank
import TauCeti.Algebra.Lie.D4.Tripled.MaximalTorus
import TauCeti.Algebra.Lie.E6.DoubledMinuscule.MaximalTorus

/-!
# `IV_torus_link`: the split torus is a maximal torus, type by type
-/

namespace Kourovka.Blueprint.TB4

open Subgroup Allowed
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower fixedSubgroup GraphTwistedIndex)

/-- In the untwisted groups `F` is a power of the prime Frobenius. -/
theorem steinberg_untw (d : ValidLieTypeIndex) (h : ¬ d.val.UsesHalfFrobenius)
    (ht : GraphTwistedIndex.twistOrder ⟨d, h⟩ = 1) (g : d.AmbientGroup) :
    d.steinberg g = (⇑d.primeFrobenius)^[d.val.fieldExponent] g := by
  have h1 := d.iterate_steinberg_twistOrder_of_not_usesHalfFrobenius h
  rw [ht, Function.iterate_one, Function.iterate_one] at h1
  rw [h1, d.frobenius_eq_primeFrobenius_pow]
  exact congrFun (Monoid.End.coe_pow _ _ _) _

theorem le_pow_of {q : ℕ} (e k : ℕ) : q ^ e - k ≤ q ^ e := Nat.sub_le _ _

theorem sc_exp (q : PrimePower) : 10 ≤ (scale q 10 (by norm_num)).exponent :=
  Nat.le_mul_of_pos_left 10 q.exponent_pos

theorem card_ge (q : PrimePower) (h : 10 ≤ q.exponent) : 2 ^ 10 ≤ q.card := by
  rw [q.card_def]
  exact (Nat.pow_le_pow_right two_pos h).trans (Nat.pow_le_pow_left q.prime_p.two_le _)

theorem inndiag_untw (q : PrimePower) :
    inndiagOrder (.G2 q) ≤ (q.p ^ q.exponent) ^ (6 + (6 + 2)) ∧
    inndiagOrder (.F4 q) ≤ (q.p ^ q.exponent) ^ (24 + (24 + 4)) ∧
    inndiagOrder (.E6 q) ≤ (q.p ^ q.exponent) ^ (36 + (36 + 6)) ∧
    inndiagOrder (.E7 q) ≤ (q.p ^ q.exponent) ^ (63 + (63 + 7)) ∧
    inndiagOrder (.E8 q) ≤ (q.p ^ q.exponent) ^ (120 + (120 + 8)) := by
  have e : q.p ^ q.exponent = q.card := q.card_def.symm
  have s : ∀ i, q.card ^ i - 1 ≤ q.card ^ i := fun i ↦ Nat.sub_le _ _
  rw [e]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc _ ≤ q.card ^ 6 * (q.card ^ 2 * q.card ^ 6) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (s _) (s _))
      _ = _ := by ring
  · calc _ ≤ q.card ^ 24 * (q.card ^ 2 * q.card ^ 6 * q.card ^ 8 * q.card ^ 12) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (s _) (s _)) (s _)) (s _))
      _ = _ := by ring
  · calc _ ≤ q.card ^ 36 * (q.card ^ 2 * q.card ^ 5 * q.card ^ 6 * q.card ^ 8 * q.card ^ 9 * q.card ^ 12) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul (s _) (s _)) (s _)) (s _)) (s _)) (s _))
      _ = _ := by ring
  · calc _ ≤ q.card ^ 63 * (q.card ^ 2 * q.card ^ 6 * q.card ^ 8 * q.card ^ 10 * q.card ^ 12 *
          q.card ^ 14 * q.card ^ 18) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul (Nat.mul_le_mul (s _) (s _)) (s _)) (s _)) (s _)) (s _)) (s _))
      _ = _ := by ring
  · calc _ ≤ q.card ^ 120 * (q.card ^ 2 * q.card ^ 8 * q.card ^ 12 * q.card ^ 14 * q.card ^ 18 *
          q.card ^ 20 * q.card ^ 24 * q.card ^ 30) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (s _) (s _)) (s _)) (s _)) (s _)) (s _))
              (s _)) (s _))
      _ = _ := by ring

theorem not_half {d : LieTypeIndex} (h : ¬ (∃ m, d = .suzuki m ∨ d = .reeG2 m ∨ d = .reeF4 m ∨ d = .tits)) :
    ¬ d.UsesHalfFrobenius := by
  rw [LieTypeIndex.usesHalfFrobenius_iff]
  cases d <;> simp_all

section
variable (hO : Ext_Orders) (hQ : Ext_Quasisimple)
include hO hQ

theorem big_G2 (q : PrimePower) (hv : (LieTypeIndex.G2 q).Valid) : Big ⟨_, hv⟩ 2 6 := by
  have hv' : (LieTypeIndex.G2 (scale q 10 (by norm_num))).Valid := by
    refine ⟨?_, by simp⟩
    rw [LieTypeIndex.inStandardRange_iff]
    have h1 := card_ge (scale q 10 (by norm_num)) (sc_exp q)
    exact le_trans (by norm_num) h1
  exact big_untw hO hQ ⟨_, hv⟩ ⟨_, hv'⟩ (by simp) rfl (sc_exp q) (MulEquiv.refl _) (fun _ ↦ rfl)
    (steinberg_untw _ (not_half (by simp)) rfl) (inndiag_untw _).1

theorem big_F4 (q : PrimePower) (hv : (LieTypeIndex.F4 q).Valid) : Big ⟨_, hv⟩ 4 24 := by
  have hv' : (LieTypeIndex.F4 (scale q 10 (by norm_num))).Valid :=
    ⟨by rw [LieTypeIndex.inStandardRange_iff]; trivial, by simp⟩
  exact big_untw hO hQ ⟨_, hv⟩ ⟨_, hv'⟩ (by simp) rfl (sc_exp q) (MulEquiv.refl _) (fun _ ↦ rfl)
    (steinberg_untw _ (not_half (by simp)) rfl) (inndiag_untw _).2.1

theorem big_E6 (q : PrimePower) (hv : (LieTypeIndex.E6 q).Valid) : Big ⟨_, hv⟩ 6 36 := by
  have hv' : (LieTypeIndex.E6 (scale q 10 (by norm_num))).Valid :=
    ⟨by rw [LieTypeIndex.inStandardRange_iff]; trivial, by simp⟩
  exact big_untw hO hQ ⟨_, hv⟩ ⟨_, hv'⟩ (by simp) rfl (sc_exp q) (MulEquiv.refl _) (fun _ ↦ rfl)
    (steinberg_untw _ (not_half (by simp)) rfl) (inndiag_untw _).2.2.1

theorem big_E7 (q : PrimePower) (hv : (LieTypeIndex.E7 q).Valid) : Big ⟨_, hv⟩ 7 63 := by
  have hv' : (LieTypeIndex.E7 (scale q 10 (by norm_num))).Valid :=
    ⟨by rw [LieTypeIndex.inStandardRange_iff]; trivial, by simp⟩
  exact big_untw hO hQ ⟨_, hv⟩ ⟨_, hv'⟩ (by simp) rfl (sc_exp q) (MulEquiv.refl _) (fun _ ↦ rfl)
    (steinberg_untw _ (not_half (by simp)) rfl) (inndiag_untw _).2.2.2.1

theorem big_E8 (q : PrimePower) (hv : (LieTypeIndex.E8 q).Valid) : Big ⟨_, hv⟩ 8 120 := by
  have hv' : (LieTypeIndex.E8 (scale q 10 (by norm_num))).Valid :=
    ⟨by rw [LieTypeIndex.inStandardRange_iff]; trivial, by simp⟩
  exact big_untw hO hQ ⟨_, hv⟩ ⟨_, hv'⟩ (by simp) rfl (sc_exp q) (MulEquiv.refl _) (fun _ ↦ rfl)
    (steinberg_untw _ (not_half (by simp)) rfl) (inndiag_untw _).2.2.2.2
end

/-! ### `2F4` -/

/-- `F^{j}` for `2F4(2^{2n+1})` is `F` for `2F4(2^{(2n+1)j})`, `j` odd. -/
theorem ree_bridge (n m j : ℕ) (hj : 2 * m + 1 = (2 * n + 1) * j) (hn : (LieTypeIndex.reeF4 n).Valid)
    (hm : (LieTypeIndex.reeF4 m).Valid) :
    ∃ e : ValidLieTypeIndex.AmbientGroup ⟨_, hn⟩ ≃* ValidLieTypeIndex.AmbientGroup ⟨_, hm⟩,
      ∀ g, e ((⇑(ValidLieTypeIndex.steinberg ⟨_, hn⟩))^[j] g) =
        ValidLieTypeIndex.steinberg ⟨_, hm⟩ (e g) := by
  refine ⟨MulEquiv.refl _, fun g ↦ ?_⟩
  have e1 : ∀ (i : ℕ) (hi : (LieTypeIndex.reeF4 i).Valid) (x),
      ValidLieTypeIndex.steinberg ⟨_, hi⟩ x =
        (⇑(TauCeti.ReeF4LieIndex.of i hi).halfFrobenius)^[2 * i + 1] x := by
    intro i hi x
    rw [ValidLieTypeIndex.steinberg_reeF4, TauCeti.ReeF4LieIndex.steinberg_def]
    exact congrFun (Monoid.End.coe_pow _ _ _) _
  have e2 : ⇑(ValidLieTypeIndex.steinberg ⟨_, hn⟩) =
      (⇑(TauCeti.ReeF4LieIndex.of n hn).halfFrobenius)^[2 * n + 1] := funext (e1 n hn)
  rw [e1 m hm, e2, hj]
  exact (congrFun (Function.iterate_mul (⇑(TauCeti.ReeF4LieIndex.of n hn).halfFrobenius) (2 * n + 1) j) g).symm

theorem rank_ree (hO : Ext_Orders) (hQ : Ext_Quasisimple) (hL : Ext_LangSteinberg)
    (hU : Ext_UnipotentCount) (hTC : Ext_TorusCount) (hTP : Ext_TorusParametrization)
    (hTO : Ext_TorusOrder) (n : ℕ) (hn : (LieTypeIndex.reeF4 n).Valid) {N : ℕ}
    {ι : ValidLieTypeIndex.AmbientGroup ⟨_, hn⟩ →*
      GL (Fin N) (ValidLieTypeIndex.Closure ⟨_, hn⟩)} (h : Real ⟨_, hn⟩ N ι) :
    ∀ T, IsMaxTorus T ι.range → ∃ r, IsRank T r ∧ r ≤ 4 := by
  intro T hT
  obtain ⟨m, hm15, hj⟩ : ∃ m, 7 ≤ m ∧ 2 * m + 1 = (2 * n + 1) * 15 := ⟨15 * n + 7, by omega, by ring⟩
  have hm : (LieTypeIndex.reeF4 m).Valid := by
    refine ⟨?_, by simp⟩
    rw [LieTypeIndex.inStandardRange_iff]; exact (by omega : 1 ≤ m)
  obtain ⟨e, he⟩ := ree_bridge n m 15 hj hn hm
  obtain ⟨F, hF, hFι⟩ := h.stein
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hF' := steinberg_iter hF (show 1 ≤ 15 by norm_num)
  have hit : ∀ i g, ((⇑F)^[i] ⟨ι g, g, rfl⟩ : ι.range) =
      ⟨ι ((⇑(ValidLieTypeIndex.steinberg ⟨_, hn⟩))^[i] g), _, rfl⟩ := by
    intro i
    induction i with
    | zero => intro g; rfl
    | succ i ih =>
      intro g
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      exact Subtype.ext (hFι _)
  have hcard : Nat.card (fixedPts (iter F 15)) = inndiagOrder (.reeF4 m) := by
    rw [← card_XF hO hQ ⟨_, hm⟩ (by simp), card_fixed_iota h
      (f := (⇑(ValidLieTypeIndex.steinberg ⟨_, hn⟩))^[15]) (fun g ↦ by
        rw [iter_apply, hit])]
    refine Nat.card_congr (e.toEquiv.subtypeEquiv fun g ↦ ?_)
    change _ ↔ ValidLieTypeIndex.steinberg ⟨_, hm⟩ (e g) = e g
    rw [← he]; exact e.injective.eq_iff.symm
  -- `F'^2` is the Frobenius map of `2^{2m+1}`
  have hF2 : ∀ x : ι.range, ((⇑(iter F 15))^[2] x : GL (Fin N) (ValidLieTypeIndex.Closure ⟨_, hn⟩)) =
      frobGL (2 * m + 1) (x : GL (Fin N) (ValidLieTypeIndex.Closure ⟨_, hn⟩)) := by
    rintro ⟨_, g, rfl⟩
    rw [show ⇑(iter F 15) = (⇑F)^[15] from funext (iter_apply F 15), ← Function.iterate_mul, hit,
      prime_iter h]
    change ι _ = ι _
    congr 1
    have h1 : ∀ x, (⇑(ValidLieTypeIndex.steinberg ⟨_, hn⟩))^[2] x =
        (⇑(ValidLieTypeIndex.primeFrobenius ⟨_, hn⟩))^[2 * n + 1] x := by
      intro x
      have h2 := ValidLieTypeIndex.steinberg_steinberg_of_usesHalfFrobenius ⟨_, hn⟩
        (by rw [LieTypeIndex.usesHalfFrobenius_iff]; trivial) x
      rw [ValidLieTypeIndex.frobenius_eq_primeFrobenius_pow] at h2
      exact h2.trans (congrFun (Monoid.End.coe_pow _ _ _) _)
    rw [mul_comm 15 2, Function.iterate_mul, funext h1, ← Function.iterate_mul, hj]
  have hform : inndiagOrder (.reeF4 m) = 2 ^ ((2 * m + 1) * 12) * (((2 ^ (2 * m + 1)) ^ 6 + 1) *
      ((2 ^ (2 * m + 1)) ^ 4 - 1) * ((2 ^ (2 * m + 1)) ^ 3 + 1) * (2 ^ (2 * m + 1) - 1)) := by
    rw [inndiagOrder, ← pow_mul]
  obtain ⟨x, hx⟩ : ∃ x, x = 2 ^ (2 * m + 1) := ⟨_, rfl⟩
  have hx15 : 2 ^ 15 ≤ x := hx ▸ Nat.pow_le_pow_right two_pos (by omega)
  have hx2 : x % 2 = 0 := by rw [hx, pow_succ]; omega
  rw [← hx] at hform
  have o : ∀ i, i ≠ 0 → x ^ i % 2 = 0 := fun i hi ↦ by
    rw [Nat.pow_mod, hx2, zero_pow hi]; rfl
  have hodd : ¬ 2 ∣ (x ^ 6 + 1) * (x ^ 4 - 1) * (x ^ 3 + 1) * (x - 1) := by
    have p1 := Nat.one_le_pow 4 x (by omega)
    have o6 := o 6 (by norm_num); have o4 := o 4 (by norm_num); have o3 := o 3 (by norm_num)
    rw [Nat.prime_two.dvd_mul, Nat.prime_two.dvd_mul, Nat.prime_two.dvd_mul]
    omega
  have h2part : 2 ^ (inndiagOrder (.reeF4 m)).factorization 2 = x ^ 12 := by
    have := rPart_two_of_form hform hodd
    rw [rPart] at this
    rw [this, hx, ← pow_mul]
  have hle : inndiagOrder (.reeF4 m) ≤ 4 * x ^ 26 := by
    have p1 : ∀ i, 1 ≤ x ^ i := fun i ↦ Nat.one_le_pow _ _ (by omega)
    rw [hform, pow_mul, ← hx, show 4 * x ^ 26 = x ^ 12 * (2 * x ^ 6 * x ^ 4 * (2 * x ^ 3) * x) by ring]
    refine Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ?_
      (Nat.sub_le _ _)) ?_) (Nat.sub_le _ _))
    · have := p1 6; omega
    · have := p1 3; omega
  -- `ρ = √q`
  have hxr : (32768 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx15
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt (by linarith)
  have hs : (181 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith)
  refine rank_le_gen hL hU hTC hTP hTO h.cen h.fr h.red hF' (n := 2) (m := 2 * m + 1) (by norm_num)
    (by omega) hF2 (ρ := Real.sqrt x) (by linarith) (by rw [hsq, hx]; push_cast; rfl) ?_ hT
  have h2' : ((LieTypeIndex.reeF4 n).characteristic ^ (Nat.card (fixedPts (iter F 15))).factorization
      ((LieTypeIndex.reeF4 n).characteristic)) = x ^ 12 := by
    rw [hcard]; exact h2part
  rw [h2', hcard]
  set ρ := Real.sqrt x
  have h3 : (inndiagOrder (.reeF4 m) : ℝ) ≤ 4 * (x : ℝ) ^ 26 := by exact_mod_cast hle
  have h4 : (x : ℝ) ^ 2 * 4 < (ρ - 1) ^ (4 + 1) := by
    have h5 : ρ ≤ 2 * (ρ - 1) := by linarith
    have h6 : ρ ^ 4 ≤ 2 ^ 4 * (ρ - 1) ^ 4 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) h5 4
    have h7 : 0 < (ρ - 1) ^ 4 := pow_pos (by linarith) 4
    calc (x : ℝ) ^ 2 * 4 = ρ ^ 4 * 4 := by rw [← hsq]; ring
      _ ≤ (2 ^ 4 * (ρ - 1) ^ 4) * 4 := mul_le_mul_of_nonneg_right h6 (by norm_num)
      _ = 64 * (ρ - 1) ^ 4 := by ring
      _ < (ρ - 1) * (ρ - 1) ^ 4 := mul_lt_mul_of_pos_right (by linarith) h7
      _ = _ := by ring
  have hx0 : (0 : ℝ) < x := by linarith
  calc _ ≤ 4 * (x : ℝ) ^ 26 := h3
    _ = ((x : ℝ) ^ 12) ^ 2 * ((x : ℝ) ^ 2 * 4) := by ring
    _ < ((x : ℝ) ^ 12) ^ 2 * (ρ - 1) ^ (4 + 1) := mul_lt_mul_of_pos_left h4 (by positivity)
    _ = _ := by push_cast; ring

theorem d4_cent (d : TauCeti.TypeTrialityD4LieIndex) (g : d.AmbientGroup)
    (hg : ∀ t ∈ d.weightTorus.range, g * t = t * g) : g ∈ d.weightTorus.range := by
  have hr : d.weightTorus.range = (TauCeti.D4Tripled.weightTorusPoints d.val.Closure).range := by
    ext x
    constructor
    · rintro ⟨s, rfl⟩; exact ⟨_, (d.weightTorus_apply s).symm⟩
    · rintro ⟨s, rfl⟩
      refine ⟨fun i ↦ s (finCongr d.rank_eq_four i), ?_⟩
      rw [d.weightTorus_apply]
      simp only [finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]
  rw [hr] at hg ⊢
  rw [← TauCeti.D4Tripled.centralizer_range_weightTorusPoints_eq_range]
  exact mem_centralizer_iff.2 fun t ht ↦ (hg t ht).symm

theorem e6_cent (d : TauCeti.TypeTwistedE6LieIndex) (g : d.AmbientGroup)
    (hg : ∀ t ∈ d.weightTorus.range, g * t = t * g) : g ∈ d.weightTorus.range := by
  have hr : d.weightTorus.range =
      (TauCeti.E6DoubledMinuscule.weightTorusPoints d.val.Closure).range := by
    ext x
    constructor
    · rintro ⟨s, rfl⟩; exact ⟨_, (d.weightTorus_apply s).symm⟩
    · rintro ⟨s, rfl⟩
      refine ⟨fun i ↦ s (finCongr d.rank_eq_six i), ?_⟩
      rw [d.weightTorus_apply]
      simp only [finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]
  rw [hr] at hg ⊢
  rw [← TauCeti.E6DoubledMinuscule.centralizer_range_weightTorusPoints_eq_range]
  exact mem_centralizer_iff.2 fun t ht ↦ (hg t ht).symm

/-- The split torus is a maximal torus. -/
theorem split_max (hO : Ext_Orders) (hQ : Ext_Quasisimple) (hL : Ext_LangSteinberg)
    (hU : Ext_UnipotentCount) (hTC : Ext_TorusCount) (hTP : Ext_TorusParametrization)
    (hTO : Ext_TorusOrder) (d : ValidLieTypeIndex) (hd : TorusCase d.val) {N : ℕ}
    {ι : d.AmbientGroup →* GL (Fin N) d.Closure} (h : Real d N ι) :
    IsMaxTorus (d.weightTorus.range.map ι) ι.range := by
  have key := @rank_of_big hL hU hTC hTP hTO
  have fin := fun hr ↦ max_of_rank h hd hU hTC hTP hr
  obtain ⟨dv, hv⟩ := d
  cases dv <;> first | exact False.elim hd | skip
  case G2 q => exact fin (key h (show (2 : ℕ) ≤ 8 by norm_num) (big_G2 hO hQ q hv))
  case F4 q => exact fin (key h (show (4 : ℕ) ≤ 8 by norm_num) (big_F4 hO hQ q hv))
  case E6 q => exact fin (key h (show (6 : ℕ) ≤ 8 by norm_num) (big_E6 hO hQ q hv))
  case E7 q => exact fin (key h (show (7 : ℕ) ≤ 8 by norm_num) (big_E7 hO hQ q hv))
  case E8 q => exact fin (key h (show (8 : ℕ) ≤ 8 by norm_num) (big_E8 hO hQ q hv))
  case reeF4 n => exact fin (rank_ree hO hQ hL hU hTC hTP hTO n hv h)
  case trialityD4 q =>
    refine max_of_cent h hU hTC hTP fun g hg ↦ ?_
    rw [ValidLieTypeIndex.weightTorus_trialityD4] at hg ⊢
    exact d4_cent _ g hg
  case twistedE6 q =>
    refine max_of_cent h hU hTC hTP fun g hg ↦ ?_
    rw [ValidLieTypeIndex.weightTorus_twistedE6] at hg ⊢
    exact e6_cent _ g hg

theorem iv_torus_link : IV_torus_link := by
  intro hO hQ hL hU hTC hTP hTO d hd N ι hι T
  have h := Real.of hι
  exact link_of h hTP (split_max hO hQ hL hU hTC hTP hTO d hd h) T

end Kourovka.Blueprint.TB4
