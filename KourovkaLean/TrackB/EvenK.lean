import KourovkaLean.TrackB.ThmA
import KourovkaLean.TrackB.Sq
import KourovkaLean.TrackB.CountD4

/-!
# Vol. II, Part III, 8b: `|K|` even and `T` of characteristic 2. Tools
-/

namespace Kourovka.Blueprint

open Allowed Subgroup TauCeti Finset

/-- If `w ∤ |G/K|`, the `w`-elements lie in `K`. -/
theorem count_in_K {G : Type} [Group G] [Finite G] {w : ℕ} (hw : w.Prime)
    (h : ¬ w ∣ Nat.card (Rbar G)) :
    Nat.card {x : G // IsPiElt {w} x} ≤ Nat.card (solvableRadical G) := by
  haveI := (solvableRadicalSpec G).1
  have key : ∀ x : G, IsPiElt {w} x → x ∈ solvableRadical G := by
    intro x hx
    rw [← QuotientGroup.eq_one_iff, ← orderOf_eq_one_iff]
    by_contra hne
    obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hne
    have h1 : r ∣ orderOf x := hrd.trans (orderOf_map_dvd (QuotientGroup.mk' (solvableRadical G)) x)
    have h2 : r = w := by simpa using hx r hr h1
    subst h2
    exact h (hrd.trans (orderOf_dvd_natCard _))
  exact Nat.card_le_card_of_injective (fun x ↦ (⟨x.1, key x.1 x.2⟩ : solvableRadical G))
    fun x y h ↦ Subtype.ext (congrArg (fun z : solvableRadical G ↦ (z : G)) h)

/-- L1 (b) and the previous lemma. -/
theorem count_S {S G : Type} [Group S] [Finite S] [Group G] (hG : Item4.InCl G S) {w : ℕ}
    (hw : w.Prime) (h : ¬ w ∣ Nat.card (Rbar G)) {p : S → Prop} (hp : ∀ x, p x → IsPiElt {w} x) :
    Nat.card {x : S // p x} ≤ Nat.card (solvableRadical G) := by
  haveI := InCl.finite hG
  refine le_trans ?_ (((iii_L1 S G hG).2.2 {w}).trans (count_in_K hw h))
  exact Nat.card_le_card_of_injective (fun x ↦ (⟨x.1, hp x.1 x.2⟩ : {x : S // IsPiElt {w} x}))
    fun x y h ↦ Subtype.ext (congrArg (fun z : {x : S // IsPiElt {w} x} ↦ (z : S)) h)

/-- The relation of the table. -/
theorem cross_c {d d' : LieTypeIndex} (hv : d.Valid) (hv' : d'.Valid)
    (h1 : topOne d' = topOne d) (h2 : topTwo d' = topTwo d) :
    (tI d').1 * (tI d).2.1 = (tI d').2.1 * (tI d).1 := by
  obtain ⟨s1, s2, -⟩ := tI_spec d hv
  obtain ⟨t1, t2, -⟩ := tI_spec d' hv'
  rw [← s1, ← s2, ← t1, ← t2]
  have ha : (0 : ℤ) < d'.fieldExponent := by exact_mod_cast fieldExponent_pos d'
  unfold topOne at h1
  unfold topTwo at h2
  have h1' : (d'.fieldExponent : ℤ) * (topIndex d').1 = d.fieldExponent * (topIndex d).1 := by
    exact_mod_cast h1
  have h2' : (d'.fieldExponent : ℤ) * (topIndex d').2 = d.fieldExponent * (topIndex d).2 := by
    exact_mod_cast h2
  refine mul_left_cancel₀ ha.ne' ?_
  linear_combination ((topIndex d).2 : ℤ) * h1' - ((topIndex d).1 : ℤ) * h2'

/-- `a M' + X ≤ f M` in the terms of the table. -/
theorem cross_K {d d' : LieTypeIndex} (hv : d.Valid) (hv' : d'.Valid)
    (h1 : topOne d' = topOne d)
    (h : d'.fieldExponent * lieN d' + topOne d ≤ d.fieldExponent * lieN d) :
    ((tI d').2.2 + 2 * (tI d').1) * (tI d).1 ≤ (tI d').1 * (tI d).2.2 := by
  obtain ⟨s1, -, s3⟩ := tI_spec d hv
  obtain ⟨t1, -, t3⟩ := tI_spec d' hv'
  rw [← s1, ← s3, ← t1, ← t3]
  have ha : (0 : ℤ) < d'.fieldExponent := by exact_mod_cast fieldExponent_pos d'
  have hh : (0 : ℤ) ≤ (topIndex d).1 := by positivity
  rw [← h1] at h
  unfold topOne at h1 h
  have h1' : (d'.fieldExponent : ℤ) * (topIndex d').1 = d.fieldExponent * (topIndex d).1 := by
    exact_mod_cast h1
  have h' : (d'.fieldExponent : ℤ) * lieN d' + d'.fieldExponent * (topIndex d').1 ≤
      d.fieldExponent * lieN d := by exact_mod_cast h
  refine le_of_mul_le_mul_left ?_ ha
  have := mul_le_mul_of_nonneg_left h' hh
  linear_combination 2 * this - 2 * (lieN d : ℤ) * h1'

/-- `2M ≥ h1` for every type. -/
theorem M_ge (d : LieTypeIndex) (hv : d.Valid) : (topIndex d).1 ≤ 2 * lieN d := by
  have hs := hv.1
  rw [LieTypeIndex.inStandardRange_iff] at hs
  have tri : ∀ n, 2 * (n * (n + 1) / 2) = n * (n + 1) := fun n ↦
    Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
  cases d <;> simp only at hs <;> simp only [topIndex, lieN]
  case A n q => rw [tri]; have := Nat.mul_le_mul_right (n + 1) hs.1; omega
  case twistedA n q =>
    rw [tri]
    have := Nat.mul_le_mul_right (n + 1) hs.1
    split_ifs <;> simp only <;> omega
  case B n q => nlinarith
  case C n q => nlinarith
  case D n q => have := Nat.mul_le_mul hs (show 3 ≤ n - 1 by omega)
                have : n * 3 ≤ n * (n - 1) := Nat.mul_le_mul_left _ (by omega)
                omega
  case twistedD n q => have : n * 3 ≤ n * (n - 1) := Nat.mul_le_mul_left _ (by omega)
                       omega
  all_goals norm_num

/-- `Sp_{2n}(q)`: no `T` is possible if `y1 ∣ |T|`. -/
theorem no_T_B {n : ℕ} {q : PrimePower} (hn : 3 ≤ n) {d' : LieTypeIndex} (hv' : d'.Valid)
    (hc' : d'.characteristic = 2) (ht' : d' ≠ .tits)
    (c : (tI d').1 * (tI (.B n q)).2.1 = (tI d').2.1 * (tI (.B n q)).1)
    (h : ((tI d').2.2 + 2 * (tI d').1) * (tI (.B n q)).1 ≤ (tI d').1 * (tI (.B n q)).2.2) : False := by
  have hs' := hv'.1
  rw [LieTypeIndex.inStandardRange_iff] at hs'
  have hn' : (3 : ℤ) ≤ n := by exact_mod_cast hn
  simp only [tI] at c h
  cases d' <;> simp only [tI, LieTypeIndex.characteristic] at c h hc'
  case A m q' =>
    have h3 : (n : ℤ) = m + 1 := by linarith
    rw [h3] at h
    have : (0 : ℤ) ≤ m := by positivity
    nlinarith
  case twistedA m q' =>
    split_ifs at c h with a1 a2 a3 <;> simp only at c h
    · omega
    · obtain rfl : n = 3 := by omega
      norm_num at h
    · obtain ⟨j, hj⟩ := a3
      have : (4 : ℤ) * m = 8 * n - 4 := by linarith
      omega
    · obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.1 a3
      have : (4 : ℤ) * m = 8 * n := by linarith
      omega
  case B m q' =>
    have h3 : (m : ℤ) = n := by linarith
    rw [h3] at h
    nlinarith
  case C m q' => exact hs'.2 hc'
  case D m q' =>
    have h3 : (m : ℤ) = n + 1 := by linarith
    rw [h3] at h
    nlinarith
  case twistedD m q' =>
    have h3 : (m : ℤ) = n := by linarith
    rw [h3] at h
    nlinarith
  case tits => exact ht' rfl
  case reeG2 => exact absurd hc' (by norm_num)
  all_goals
    first
      | omega
      | (rcases (show n = 3 ∨ n = 4 ∨ n = 5 by omega) with rfl | rfl | rfl <;> omega)

/-- `Ω^+_{2n}(q)`: the possible `T` if `w ∣ |T|`. -/
theorem T_D {n : ℕ} {q : PrimePower} (hn : 4 ≤ n) (hev : Even n) {d' : LieTypeIndex} (hv' : d'.Valid)
    (hc' : d'.characteristic = 2) (ht' : d' ≠ .tits)
    (c : (tI d').1 * (tI (.D n q)).2.1 = (tI d').2.1 * (tI (.D n q)).1)
    (h : ((tI d').2.2 + 2 * (tI d').1) * (tI (.D n q)).1 ≤ (tI d').1 * (tI (.D n q)).2.2) :
    (∃ q', d' = .A (n - 2) q') ∨ (∃ q', d' = .twistedD (n - 1) q') ∨
      ∃ q', n = 4 ∧ d' = .twistedA 3 q' := by
  have hs' := hv'.1
  rw [LieTypeIndex.inStandardRange_iff] at hs'
  have hn' : (4 : ℤ) ≤ n := by exact_mod_cast hn
  obtain ⟨i, hi⟩ := hev
  simp only [tI] at c h
  cases d' <;> simp only [tI, LieTypeIndex.characteristic] at c h hc'
  case A m q' =>
    left
    have h3 : (n : ℤ) = m + 2 := by linarith
    obtain rfl : m = n - 2 := by omega
    exact ⟨q', rfl⟩
  case twistedA m q' =>
    split_ifs at c h with a1 a2 a3 <;> simp only at c h
    · omega
    · right; right
      subst a2
      exact ⟨q', by omega, rfl⟩
    · exfalso
      obtain ⟨j, hj⟩ := a3
      have : (4 : ℤ) * m = 8 * n - 12 := by linarith
      omega
    · exfalso
      obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.1 a3
      have : (4 : ℤ) * m = 8 * n - 8 := by linarith
      omega
  case B m q' =>
    exfalso
    have h3 : (n : ℤ) = m + 1 := by linarith
    rw [h3] at h hn'
    nlinarith
  case C m q' => exact absurd hc' hs'.2
  case D m q' =>
    exfalso
    have h3 : (m : ℤ) = n := by linarith
    rw [h3] at h
    nlinarith
  case twistedD m q' =>
    right; left
    have h3 : (n : ℤ) = m + 1 := by linarith
    obtain rfl : m = n - 1 := by omega
    exact ⟨q', rfl⟩
  case tits => exact absurd rfl ht'
  case reeG2 => exact absurd hc' (by norm_num)
  all_goals
    exfalso
    first
      | omega
      | (rcases (show n = 4 ∨ n = 6 by omega) with rfl | rfl <;> omega)

/-- `u2 ∤ |PSU_4(q)|`, `|Ω^-_{2n-2}(q)|`, `|PSU_3(q)|`. -/
theorem u2_not {q : PrimePower} {n u : ℕ} (hq : q.p = 2) (hn : 4 ≤ n) (hev : Even n) (hu : u.Prime)
    (h5 : 5 ≤ u) (ho : orderOf (q.card : ZMod u) = n - 1) :
    ¬ u ∣ inndiagOrder (.twistedD (n - 1) q) ∧
      (n = 4 → ¬ u ∣ inndiagOrder (.twistedA 3 q) ∧ ¬ u ∣ inndiagOrder (.twistedA 2 q)) := by
  have hq2 := card_two_le q
  have hodd : Odd (n - 1) := Nat.Even.sub_odd (by omega) hev odd_one
  have h2 : ¬ u ∣ q.card := by
    intro h
    haveI := Fact.mk hu
    rw [(ZMod.natCast_eq_zero_iff _ _).2 h, orderOf_zero] at ho; omega
  have hpow : ∀ k, ¬ u ∣ q.card ^ k := fun k h ↦ h2 (hu.dvd_of_dvd_pow h)
  have hm : ∀ k, u ∣ q.card ^ k - 1 → n - 1 ∣ k := fun k h ↦ by
    rw [← ho]; exact orderOf_dvd_of_pow_eq_one (zm (by omega) h)
  have hp : ¬ u ∣ q.card ^ (n - 1) + 1 := by
    intro h
    have h1 := zp h
    rw [← ho, pow_orderOf_eq_one] at h1
    have := two_of hu h1; omega
  have hB : ∀ k, k < n - 1 → ¬ u ∣ ∏ i ∈ Icc 1 k, (q.card ^ (2 * i) - 1) := by
    intro k hk h
    obtain ⟨i, hi, h1⟩ := (hu.prime.dvd_finsetProd_iff _).1 h
    rw [mem_Icc] at hi
    have h3 := (Nat.Coprime.dvd_of_dvd_mul_left (Nat.coprime_two_right.2 hodd) (hm _ h1))
    have := Nat.le_of_dvd (by omega) h3
    omega
  refine ⟨fun h ↦ ?_, ?_⟩
  · simp only [inndiagOrder] at h
    rcases hu.dvd_mul.1 h with h | h
    · rcases hu.dvd_mul.1 h with h | h
      · exact hpow _ h
      · exact hp h
    · exact hB _ (by omega) h
  · rintro rfl
    have k2 : ¬ u ∣ twistedFactor q.card 2 := fun h ↦ by
      have := Nat.le_of_dvd (by norm_num) (hm 2 h); omega
    have k3 : ¬ u ∣ twistedFactor q.card 3 := hp
    have k4 : ¬ u ∣ twistedFactor q.card 4 := fun h ↦ by
      have := hm 4 h; omega
    constructor <;> intro h <;> simp only [inndiagOrder] at h
    · rw [show Icc 2 (3 + 1) = {2, 3, 4} by decide, prod_insert (by decide), prod_pair (by norm_num),
        hu.dvd_mul, hu.dvd_mul, hu.dvd_mul] at h
      rcases h with h | h | h | h
      · exact hpow _ h
      · exact k2 h
      · exact k3 h
      · exact k4 h
    · rw [show Icc 2 (2 + 1) = {2, 3} by decide, prod_pair (by norm_num), hu.dvd_mul, hu.dvd_mul] at h
      rcases h with h | h | h
      · exact hpow _ h
      · exact k2 h
      · exact k3 h

/-- `r^m ≤ N` from the exponents, with logarithms. -/
theorem lg_pow_le {z m k : ℕ} (hz : 0 < z) (h : z ^ m ≤ 2 ^ k + 1) (hk : 2 ≤ k) :
    (m : ℝ) * lg z ≤ 7 / 6 * k := (lg_le_of_le hz h).trans (lg_succ hk)

/-- The arithmetic for `T = PSL_{n-1}(q²)`: a `z`-chief factor of `K` is too small. -/
theorem num_PSL {n f z m : ℕ} (hn : 4 ≤ n) (hf : 1 ≤ f) (hnf : n = 4 → 2 ≤ f) (hz : z.Prime)
    (hz2 : z ≠ 2) {D : ℕ} (hD : D ∣ (2 ^ f) ^ 2 - 1) (hD3 : n = 4 → D ∣ 3)
    (h : z ^ m ∣ ((2 ^ f) ^ n - 1) * ((2 ^ f) ^ 2 - 1) * D) (hn5 : n = 4 ∨ 6 ≤ n) :
    (if z = 3 then 1.58 else 1.3) * (m * lg z) < (n - 1) * (n - 2) * f := by
  set q := 2 ^ f with hq
  have hq2 : 2 ≤ q := Nat.le_self_pow (by omega) 2
  have hq22 : 2 ≤ q ^ 2 := (Nat.le_self_pow (by omega) 2).trans (Nat.pow_le_pow_left hq2 2)
  have hqn : 1 < q ^ n := Nat.one_lt_pow (by omega) (by omega)
  have hDpos : 0 < D := Nat.pos_of_ne_zero (by rintro rfl; rw [zero_dvd_iff] at hD; omega)
  have hl : 0 < lg (z : ℝ) := Real.logb_pos one_lt_two (by exact_mod_cast hz.one_lt)
  have hfR : (1 : ℝ) ≤ f := by exact_mod_cast hf
  rcases hn5 with rfl | hn6
  · -- `n = 4`
    have hf2 : 2 ≤ f := hnf rfl
    have hf2R : (2 : ℝ) ≤ f := by exact_mod_cast hf2
    set e1 := (q ^ 2 - 1).factorization z with he1
    set e2 := (q ^ 2 + 1).factorization z with he2
    set e3 := D.factorization z with he3
    have hm : m ≤ 2 * e1 + e2 + e3 := by
      have h4 : q ^ 4 - 1 = (q ^ 2 + 1) * (q ^ 2 - 1) := by
        have e := Nat.sq_sub_sq (q ^ 2) 1
        rwa [one_pow, ← pow_mul] at e
      have h5 := (hz.pow_dvd_iff_le_factorization (Nat.mul_ne_zero (Nat.mul_ne_zero (by omega)
        (by omega)) hDpos.ne')).1 h
      rw [Nat.factorization_mul (Nat.mul_ne_zero (by omega) (by omega)) hDpos.ne', add_apply,
        Nat.factorization_mul (by omega) (by omega), add_apply, h4,
        Nat.factorization_mul (by omega) (by omega), add_apply] at h5
      omega
    have b1 : z ^ e1 ≤ 2 ^ f + 1 := by
      have h5 : z ^ e1 ∣ (((q : ℤ)) ^ 2 - 1).natAbs := by
        have : ((q : ℤ) ^ 2 - 1).natAbs = q ^ 2 - 1 := by
          have : ((q : ℤ) ^ 2 - 1) = ((q ^ 2 - 1 : ℕ) : ℤ) := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          rw [this, Int.natAbs_natCast]
        rw [this]; exact Nat.ordProj_dvd _ _
      rcases part_sq hz hz2 h5 with h6 | h6
      · have := Nat.le_of_dvd (by omega) h6; omega
      · have := Nat.le_of_dvd (by omega) h6; omega
    have b2 : z ^ e2 ≤ 2 ^ (2 * f) + 1 := by
      have : 2 ^ (2 * f) = q ^ 2 := by rw [hq, ← pow_mul, mul_comm]
      rw [this]; exact Nat.le_of_dvd (by omega) (Nat.ordProj_dvd _ _)
    have b12 : e1 = 0 ∨ e2 = 0 := by
      by_contra h5
      push_neg at h5
      have c1 := Nat.dvd_of_factorization_pos h5.1
      have c2 := Nat.dvd_of_factorization_pos h5.2
      have c3 := Nat.dvd_sub c2 c1
      rw [show q ^ 2 + 1 - (q ^ 2 - 1) = 2 by omega] at c3
      exact hz2 ((Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).1 c3)
    have l1 := lg_pow_le hz.pos b1 hf2
    have l2 := lg_pow_le hz.pos b2 (by omega)
    push_cast at l2
    have hX : (m : ℝ) * lg z ≤ (2 * e1 + e2 : ℕ) * lg z + e3 * lg z := by
      have : (m : ℝ) ≤ ((2 * e1 + e2 : ℕ) : ℝ) + e3 := by exact_mod_cast hm
      nlinarith
    have hY : ((2 * e1 + e2 : ℕ) : ℝ) * lg z ≤ 7 / 3 * f := by
      rcases b12 with h5 | h5 <;> rw [h5] <;> push_cast <;> linarith
    by_cases h3 : z = 3
    · rw [if_pos h3]
      have he31 : e3 ≤ 1 := by
        have h5 := (Nat.factorization_le_iff_dvd hDpos.ne' (by norm_num)).2 (hD3 rfl) z
        rw [h3] at h5
        have : (3 : ℕ).factorization 3 = 1 := by
          have := Nat.prime_three.factorization_pow (k := 1)
          rw [pow_one] at this; rw [this, Finsupp.single_eq_same]
        rw [this] at h5
        rw [he3, h3]; exact h5
      have h5 : (e3 : ℝ) * lg z ≤ 1 * 1.585 := by
        refine mul_le_mul (by exact_mod_cast he31) ?_ hl.le (by norm_num)
        rw [h3]; exact lg_three
      push_cast at hX hY ⊢
      nlinarith
    · rw [if_neg h3]
      have he30 : e3 = 0 := Nat.factorization_eq_zero_of_not_dvd fun h5 ↦
        h3 ((Nat.prime_dvd_prime_iff_eq hz Nat.prime_three).1 (h5.trans (hD3 rfl)))
      rw [he30] at hX
      push_cast at hX hY ⊢
      nlinarith
  · -- `n ≥ 6`
    have h1 : z ^ m ≤ 2 ^ (f * (n + 4)) := by
      refine (Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hDpos) h).trans ?_
      calc (q ^ n - 1) * (q ^ 2 - 1) * D ≤ q ^ n * q ^ 2 * q ^ 2 :=
            Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega))
              ((Nat.le_of_dvd (by omega) hD).trans (by omega))
        _ = _ := by rw [hq]; ring
    have h2 : (m : ℝ) * lg z ≤ f * (n + 4) := by
      have := lg_mono (a := (z : ℝ) ^ m) (b := 2 ^ (f * (n + 4)))
        (pow_pos (by exact_mod_cast hz.pos) m) (by exact_mod_cast h1)
      rw [lg_pow, lg_two_pow] at this
      push_cast at this; exact this
    have hn6R : (6 : ℝ) ≤ n := by exact_mod_cast hn6
    have h3 : (if z = 3 then 1.58 else 1.3 : ℝ) ≤ 1.58 := by split_ifs <;> norm_num
    have h4 : (0 : ℝ) ≤ m * lg z := by positivity
    calc (if z = 3 then 1.58 else 1.3 : ℝ) * (m * lg z) ≤ 1.58 * (f * (n + 4)) :=
          mul_le_mul h3 h2 h4 (by norm_num)
      _ < (n - 1) * (n - 2) * f := by
          have : 1.58 * ((n : ℝ) + 4) < (n - 1) * (n - 2) := by nlinarith
          nlinarith

end Kourovka.Blueprint
