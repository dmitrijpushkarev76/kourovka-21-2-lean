import KourovkaLean.TrackE.Ortho
import KourovkaLean.Blueprint.LinksOdd
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# The types of `[V,a]` and `C_V(a)` from the number of singular vectors, and the squares
-/

namespace Kourovka.Blueprint.TrackE

open Module QuadraticMap

variable {F V : Type} [Field F] [Finite F] [AddCommGroup V] [Module F V] [Module.Finite F V]
  {Q : QuadraticForm F V} {u : ℕ} [hup : Fact u.Prime]

/-- `q^m = ±1` modulo `u`, `m = lcm(2,e)/2`. -/
theorem pow_half {q e m : ℕ} (he : e = orderOf (q : ZMod u)) (he0 : 0 < e) (hl : Nat.lcm 2 e = 2 * m) :
    (Odd e → m = e ∧ (q : ZMod u) ^ m = 1) ∧ (¬ Odd e → e = 2 * m ∧ (q : ZMod u) ^ m = -1) := by
  constructor
  · intro ho
    rw [Nat.Coprime.lcm_eq_mul ((Nat.coprime_two_left).2 ho)] at hl
    have : m = e := by omega
    refine ⟨this, ?_⟩
    rw [this, he]; exact pow_orderOf_eq_one _
  · intro ho
    have hev := Nat.not_odd_iff_even.1 ho
    rw [Nat.lcm_eq_right hev.two_dvd] at hl
    refine ⟨hl, ?_⟩
    have h2 : (q : ZMod u) ^ m * (q : ZMod u) ^ m = 1 := by
      rw [← pow_add, ← two_mul, ← hl, he]; exact pow_orderOf_eq_one _
    refine (mul_self_eq_one_iff.1 h2).resolve_left fun h3 ↦ ?_
    have h4 := orderOf_dvd_of_pow_eq_one h3
    rw [← he] at h4
    have := Nat.le_of_dvd (by omega) h4
    omega

omit [Module.Finite F V] in
theorem two_ne_u (hu2 : u ≠ 2) : (2 : ZMod u) ≠ 0 := by
  intro h
  have h1 : ((2 : ℕ) : ZMod u) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h1
  exact hu2 ((Nat.prime_dvd_prime_iff_eq hup.out Nat.prime_two).1 h1)

/-- The type of a space of dimension `2m = e*` whose number of singular vectors is `1` modulo `u`. -/
theorem type_W (hu2 : u ≠ 2) (hP : PND Q) {m : ℕ} (hd : finrank F V = 2 * m)
    (hq1 : ((Nat.card F : ℕ) : ZMod u) ≠ 1) (he0 : 0 < orderOf ((Nat.card F : ℕ) : ZMod u))
    (hl : Nat.lcm 2 (orderOf ((Nat.card F : ℕ) : ZMod u)) = 2 * m)
    (hN : Nat.card {v : V // Q v = 0} ≡ 1 [MOD u]) :
    Plus Q m ↔ Odd (orderOf ((Nat.card F : ℕ) : ZMod u)) := by
  have h2 := two_ne_u hu2
  obtain ⟨p1, p2⟩ := pow_half rfl he0 hl
  have hN' : ((Nat.card {v : V // Q v = 0} : ℕ) : ZMod u) = 1 := by
    have := (ZMod.natCast_eq_natCast_iff _ _ _).2 hN; rwa [Nat.cast_one] at this
  constructor
  · intro h
    by_contra ho
    have h1 := congrArg (Nat.cast : ℕ → ZMod u) (count_plus m V Q hP hd h)
    push_cast at h1
    rw [hN', pow_mul', pow_succ _ m, (p2 ho).2] at h1
    apply mul_ne_zero h2 (sub_ne_zero.2 hq1)
    linear_combination h1
  · intro ho
    by_contra h
    have h1 := congrArg (Nat.cast : ℕ → ZMod u) (count_minus m V Q hP hd h)
    push_cast at h1
    rw [hN', pow_mul', pow_succ _ m, (p1 ho).2] at h1
    apply mul_ne_zero h2 (sub_ne_zero.2 hq1)
    linear_combination h1

/-- The number of singular vectors of a plane. -/
theorem count_plane (hP : PND Q) (hd : finrank F V = 2) :
    (Plus Q 1 → Nat.card {v : V // Q v = 0} + 1 = 2 * Nat.card F) ∧
      (¬ Plus Q 1 → Nat.card {v : V // Q v = 0} = 1) := by
  have hq : 0 < Nat.card F := Nat.card_pos
  constructor
  · intro h
    have h1 := count_plus 1 V Q hP (by rw [hd]) h
    refine Nat.eq_of_mul_eq_mul_left hq ?_
    linear_combination h1
  · intro h
    have h1 := count_minus 1 V Q hP (by rw [hd]) h
    refine Nat.eq_of_mul_eq_mul_left hq ?_
    have : Nat.card F * Nat.card {v : V // Q v = 0} + Nat.card F ^ 2 = Nat.card F * 1 + Nat.card F ^ 2 := by
      linear_combination h1
    exact Nat.add_right_cancel this

/-- The type of the plane `C_V(a)` from the type of `V`, `dim V = e* + 2`. `N` is the number of
singular vectors of the plane. -/
theorem type_U (hu2 : u ≠ 2) (hP : PND Q) {m : ℕ} (hd : finrank F V = 2 * (m + 1))
    (hq1 : ((Nat.card F : ℕ) : ZMod u) ≠ 1) (he0 : 0 < orderOf ((Nat.card F : ℕ) : ZMod u))
    (hl : Nat.lcm 2 (orderOf ((Nat.card F : ℕ) : ZMod u)) = 2 * m) {N : ℕ}
    (hN : Nat.card {v : V // Q v = 0} ≡ N [MOD u]) :
    ((Plus Q (m + 1) ↔ Odd (orderOf ((Nat.card F : ℕ) : ZMod u))) → N ≠ 1) ∧
      ((Plus Q (m + 1) ↔ ¬ Odd (orderOf ((Nat.card F : ℕ) : ZMod u))) → N + 1 ≠ 2 * Nat.card F) := by
  have h2 := two_ne_u hu2
  obtain ⟨p1, p2⟩ := pow_half rfl he0 hl
  have hN' := (ZMod.natCast_eq_natCast_iff _ _ _).2 hN
  have hq0 : ((Nat.card F : ℕ) : ZMod u) ≠ 0 := by
    intro h; rw [h, orderOf_zero] at he0; exact lt_irrefl _ he0
  have hne := mul_ne_zero h2 (sub_ne_zero.2 hq1)
  -- the number in the four cases
  have hA : Plus Q (m + 1) → Odd (orderOf ((Nat.card F : ℕ) : ZMod u)) →
      (N : ZMod u) = 2 * (Nat.card F : ℕ) - 1 := by
    intro h ho
    have h1 := congrArg (Nat.cast : ℕ → ZMod u) (count_plus (m + 1) V Q hP hd h)
    push_cast at h1
    rw [hN', pow_mul', pow_succ _ (m + 1), pow_succ _ m, (p1 ho).2] at h1
    refine mul_left_cancel₀ hq0 ?_
    linear_combination h1
  have hB : Plus Q (m + 1) → ¬ Odd (orderOf ((Nat.card F : ℕ) : ZMod u)) → (N : ZMod u) = 1 := by
    intro h ho
    have h1 := congrArg (Nat.cast : ℕ → ZMod u) (count_plus (m + 1) V Q hP hd h)
    push_cast at h1
    rw [hN', pow_mul', pow_succ _ (m + 1), pow_succ _ m, (p2 ho).2] at h1
    refine mul_left_cancel₀ hq0 ?_
    linear_combination h1
  have hC : ¬ Plus Q (m + 1) → Odd (orderOf ((Nat.card F : ℕ) : ZMod u)) → (N : ZMod u) = 1 := by
    intro h ho
    have h1 := congrArg (Nat.cast : ℕ → ZMod u) (count_minus (m + 1) V Q hP hd h)
    push_cast at h1
    rw [hN', pow_mul', pow_succ _ (m + 1), pow_succ _ m, (p1 ho).2] at h1
    refine mul_left_cancel₀ hq0 ?_
    linear_combination h1
  have hD : ¬ Plus Q (m + 1) → ¬ Odd (orderOf ((Nat.card F : ℕ) : ZMod u)) →
      (N : ZMod u) = 2 * (Nat.card F : ℕ) - 1 := by
    intro h ho
    have h1 := congrArg (Nat.cast : ℕ → ZMod u) (count_minus (m + 1) V Q hP hd h)
    push_cast at h1
    rw [hN', pow_mul', pow_succ _ (m + 1), pow_succ _ m, (p2 ho).2] at h1
    refine mul_left_cancel₀ hq0 ?_
    linear_combination h1
  constructor
  · rintro h rfl
    apply hne
    by_cases hp : Plus Q (m + 1)
    · have := hA hp (h.1 hp); push_cast at this; linear_combination -this
    · have := hD hp (fun ho ↦ hp (h.2 ho)); push_cast at this; linear_combination -this
  · intro h hN1
    apply hne
    have h3 := congrArg (Nat.cast : ℕ → ZMod u) hN1
    push_cast at h3
    by_cases hp : Plus Q (m + 1)
    · have := hB hp (h.1 hp); linear_combination this - h3
    · have := hC hp (by by_contra ho; exact hp (h.2 ho)); linear_combination this - h3

omit [Module.Finite F V] in
/-- `disc [V,a]` is not a square if `4` does not divide `q^m ± 1`. -/
theorem sq_contra_W {q e m : ℕ} (hF : Nat.card F = q) (hodd : Odd q) (hl : Nat.lcm 2 e = 2 * m)
    (h4 : ¬ 4 ∣ cycOrder q e) {P : F} (hP0 : P ≠ 0) (hP : IsSquare P)
    (h : Odd e ↔ IsSquare ((-1 : F) ^ m * P)) : False := by
  haveI := Fintype.ofFinite F
  have h1 : IsSquare ((-1 : F) ^ m * P) ↔ IsSquare ((-1 : F) ^ m) := by
    obtain ⟨r, rfl⟩ := hP
    exact isSquare_mul_iff (left_ne_zero_of_mul hP0)
  rw [h1] at h
  have h2 := FiniteField.isSquare_neg_one_iff (F := F)
  rw [← Nat.card_eq_fintype_card, hF] at h2
  have hq4 : q % 4 = 1 ∨ q % 4 = 3 := by obtain ⟨k, hk⟩ := hodd; omega
  rw [cycOrder] at h4
  by_cases ho : Odd e
  · rw [Nat.Coprime.lcm_eq_mul ((Nat.coprime_two_left).2 ho)] at hl
    have hme : m = e := by omega
    rw [if_neg (Nat.not_even_iff_odd.2 ho), Nat.Coprime.lcm_eq_mul ((Nat.coprime_two_left).2 ho),
      show 2 * e / 2 = e by omega] at h4
    have h3 := h.1 ho
    rw [hme, ho.neg_one_pow, h2] at h3
    have h5 : q % 4 = 1 := by omega
    apply h4
    have h6 : q ^ e ≡ 1 [MOD 4] := by
      have : q ≡ 1 [MOD 4] := h5
      simpa using this.pow e
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))).1 h6.symm
  · rw [if_pos (Nat.not_odd_iff_even.1 ho), hl, show 2 * m / 2 = m by omega] at h4
    have h3 : ¬ IsSquare ((-1 : F) ^ m) := fun h' ↦ ho (h.2 h')
    have hm : Odd m := by
      by_contra hm
      rw [(Nat.not_odd_iff_even.1 hm).neg_one_pow] at h3
      exact h3 IsSquare.one
    rw [hm.neg_one_pow, h2] at h3
    have h5 : q % 4 = 3 := by omega
    apply h4
    obtain ⟨k, hk⟩ := hm
    have h6 : q ^ 2 ≡ 1 [MOD 4] := by
      rw [Nat.ModEq, Nat.pow_mod, h5]
    have h7 : q ^ m + 1 ≡ 0 [MOD 4] := by
      rw [hk, pow_succ, pow_mul]
      have := ((h6.pow k).mul (show q ≡ 3 [MOD 4] from h5)).add_right 1
      refine Nat.ModEq.trans (b := 4) ?_ rfl
      simpa using this
    exact (Nat.modEq_zero_iff_dvd).1 h7

omit [Module.Finite F V] in
/-- `disc C_V(a)` is not a square if `4` does not divide `q ± 1`. -/
theorem sq_contra_U {q : ℕ} (hF : Nat.card F = q) (hodd : Odd q) {plus : Prop} {P : F} (hP0 : P ≠ 0)
    (hP : IsSquare P) (h : plus ↔ IsSquare ((-1 : F) ^ 1 * P)) (h4 : plus → ¬ 4 ∣ q - 1)
    (h4' : ¬ plus → ¬ 4 ∣ q + 1) : False := by
  haveI := Fintype.ofFinite F
  have h1 : IsSquare ((-1 : F) ^ 1 * P) ↔ IsSquare ((-1 : F) ^ 1) := by
    obtain ⟨r, rfl⟩ := hP
    exact isSquare_mul_iff (left_ne_zero_of_mul hP0)
  have h2 := FiniteField.isSquare_neg_one_iff (F := F)
  rw [← Nat.card_eq_fintype_card, hF] at h2
  rw [h1, pow_one, h2] at h
  have hq4 : q % 4 = 1 ∨ q % 4 = 3 := by obtain ⟨k, hk⟩ := hodd; omega
  by_cases hp : plus
  · have := h.1 hp
    exact h4 hp (by omega)
  · have : ¬ q % 4 ≠ 3 := fun h' ↦ hp (h.2 h')
    exact h4' hp (by omega)

end Kourovka.Blueprint.TrackE
