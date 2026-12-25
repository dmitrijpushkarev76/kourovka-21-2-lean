import KourovkaLean.TrackB.IV.General
import KourovkaLean.TrackB.IV.Orders
import KourovkaLean.TrackB.Table
import KourovkaLean.TrackB.Aut
import KourovkaLean.TrackC.Upper

/-!
# Part IV, section 2: `Sz(q)` (`IV_3prime`, `IV_2_isolated`, `IV_2`)
-/

namespace Kourovka.Blueprint.TB4

open Allowed Subgroup Finset
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower SporadicName)

/-! ### `3 ∣ |T|` -/

/-- The first factor(s) of a product divide it. -/
macro "first_fac" : tactic =>
  `(tactic| (repeat first | exact dvd_rfl | apply Dvd.dvd.mul_right))

theorem three_sq {x : ℕ} (h : ¬ 3 ∣ x) (h1 : 1 ≤ x) : 3 ∣ x ^ 2 - 1 := by
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
  have e : (y + 1) ^ 2 - 1 = y * (y + 2) := by
    have : (y + 1) ^ 2 = y * (y + 2) + 1 := by ring
    omega
  rw [e, Nat.prime_three.dvd_mul]
  omega

theorem sub_dvd_pow (x i : ℕ) : x - 1 ∣ x ^ i - 1 := by
  simpa using Nat.sub_dvd_pow_sub_pow x 1 i

theorem three_dvd_lie (d : LieTypeIndex) (hv : d.Valid) (hs : ∀ n, d ≠ .suzuki n) :
    3 ∣ lieOrder d := by
  have h0 := diag_mul d hv
  have hd0 : 0 < diagNumber d := Nat.pos_of_ne_zero (by
    intro h; rw [h, mul_zero] at h0
    obtain ⟨R, r1, r2, -⟩ := inndiagOrder_form d hv
    rw [r1] at h0
    rcases Nat.mul_eq_zero.1 h0.symm with h | h
    · exact (pow_ne_zero _ d.characteristic_prime.ne_zero) h
    · exact r2 (h ▸ dvd_zero _))
  suffices h : 3 * diagNumber d ∣ inndiagOrder d by
    rw [← h0] at h; exact Nat.dvd_of_mul_dvd_mul_right hd0 h
  have hin := hv.1
  rw [LieTypeIndex.inStandardRange_iff] at hin
  have cop : ∀ {D N : ℕ}, (Nat.Coprime 3 D) → 3 ∣ N → D ∣ N → 3 * D ∣ N := fun h a b ↦
    h.mul_dvd_of_dvd_of_dvd a b
  have hdd : diagNumber d ∣ inndiagOrder d := ⟨_, by rw [← h0, mul_comm]⟩
  have g2 : ∀ m, Nat.Coprime 3 (Nat.gcd 2 m) := fun m ↦
    Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_left 2 m) (by norm_num)
  have g4 : ∀ m, Nat.Coprime 3 (Nat.gcd 4 m) := fun m ↦
    Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_left 4 m) (by norm_num)
  have base : ∀ (q : PrimePower) (k M : ℕ), k ≠ 0 → q.card ^ 2 - 1 ∣ M → 3 ∣ q.card ^ k * M := by
    intro q k M hk hM
    by_cases h : 3 ∣ q.card
    · exact (dvd_pow h hk).mul_right _
    · exact ((three_sq h (one_le_two.trans (TD.two_le_card q))).trans hM).mul_left _
  have big : ∀ (q : PrimePower) (k A B M D : ℕ), k ≠ 0 → A = q.card ^ 2 - 1 → A * B ∣ M → D ∣ B →
      D.Coprime q.card → 3 * D ∣ q.card ^ k * M := by
    intro q k A B M D hk hA hM hD hDq
    by_cases h : 3 ∣ q.card
    · exact mul_dvd_mul (dvd_pow h hk) (hD.trans ((dvd_mul_left _ _).trans hM))
    · exact ((mul_dvd_mul (hA ▸ three_sq h (one_le_two.trans (TD.two_le_card q))) hD).trans hM).mul_left _
  have cm : ∀ (q : PrimePower) (n : ℕ), Nat.Coprime (Nat.gcd n (q.card - 1)) q.card := by
    intro q n
    refine Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right _ _) ?_
    have : 1 < q.card := TD.two_le_card q
    rw [Nat.coprime_comm]
    exact (Nat.coprime_self_sub_right this.le).2 (Nat.coprime_one_right _)
  have cp : ∀ (q : PrimePower) (n : ℕ), Nat.Coprime (Nat.gcd n (q.card + 1)) q.card := by
    intro q n
    refine Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right _ _) ?_
    simp
  cases d
  case A n q =>
    rcases Nat.lt_or_ge n 2 with h | h
    · obtain rfl : n = 1 := by omega
      refine cop (g2 _) ?_ hdd
      exact base q _ _ (by norm_num) (dvd_prod_of_mem _ (by simp))
    · have h1 : (q.card ^ 2 - 1) * (q.card ^ (n + 1) - 1) ∣ ∏ i ∈ Icc 2 (n + 1), (q.card ^ i - 1) := by
        rw [← prod_pair (f := fun i ↦ q.card ^ i - 1) (show 2 ≠ n + 1 by omega)]
        refine prod_dvd_prod_of_subset _ _ _ fun i hi ↦ ?_
        simp only [mem_insert, mem_singleton] at hi
        rw [mem_Icc]; omega
      refine big q _ _ _ _ _ ?_ rfl h1 ((Nat.gcd_dvd_right _ _).trans (sub_dvd_pow _ _)) (cm _ _)
      have : 2 * 3 ≤ n * (n + 1) := Nat.mul_le_mul h (by omega)
      omega
  case twistedA n q =>
    have h1 : (q.card ^ 2 - 1) * twistedFactor q.card (n + 1) ∣
        ∏ i ∈ Icc 2 (n + 1), twistedFactor q.card i := by
      have e : q.card ^ 2 - 1 = twistedFactor q.card 2 := by simp [twistedFactor]
      rw [e, ← prod_pair (f := twistedFactor q.card) (show 2 ≠ n + 1 by omega)]
      refine prod_dvd_prod_of_subset _ _ _ fun i hi ↦ ?_
      simp only [mem_insert, mem_singleton] at hi
      rw [mem_Icc]; omega
    have h2 : q.card + 1 ∣ twistedFactor q.card (n + 1) := by
      rw [twistedFactor]; split_ifs with he
      · obtain ⟨j, hj⟩ := he
        have e : q.card ^ (n + 1) - 1 = (q.card ^ 2) ^ j - 1 := by rw [← pow_mul, hj]; ring_nf
        rw [e]
        refine Dvd.dvd.trans ⟨q.card - 1, ?_⟩ (sub_dvd_pow _ _)
        have := Nat.sq_sub_sq q.card 1; simpa using this
      · simpa using Odd.nat_add_dvd_pow_add_pow q.card 1 (Nat.not_even_iff_odd.1 he)
    refine big q _ _ _ _ _ ?_ rfl h1 ((Nat.gcd_dvd_right _ _).trans h2) (cp _ _)
    have : 2 * 3 ≤ n * (n + 1) := Nat.mul_le_mul hin.1 (by omega)
    omega
  case B n q | C n q =>
    refine cop (g2 _) ?_ hdd
    exact base q _ _ (by have := hin.1; positivity) (dvd_prod_of_mem (fun i ↦ q.card ^ (2 * i) - 1)
      (by rw [mem_Icc]; have := hin.1; omega : 1 ∈ Icc 1 n))
  case D n q | twistedD n q =>
    refine cop (g4 _) ?_ hdd
    rw [inndiagOrder, mul_assoc]
    refine base q _ _ ?_ (Dvd.dvd.mul_left (dvd_prod_of_mem (fun i ↦ q.card ^ (2 * i) - 1)
      (by rw [mem_Icc]; omega : 1 ∈ Icc 1 (n - 1))) _)
    have : 4 * 3 ≤ n * (n - 1) := Nat.mul_le_mul hin (by omega)
    omega
  case E6 q =>
    exact big q _ _ (q.card ^ 5 - 1) _ _ (by norm_num) rfl (by first_fac)
      ((Nat.gcd_dvd_right _ _).trans (sub_dvd_pow _ _)) (cm _ _)
  case twistedE6 q =>
    refine big q _ _ (q.card ^ 5 + 1) _ _ (by norm_num) rfl (by first_fac)
      ((Nat.gcd_dvd_right _ _).trans ?_) (cp _ _)
    simpa using Odd.nat_add_dvd_pow_add_pow q.card 1 (show Odd 5 by decide)
  case E7 q =>
    refine cop (g2 _) ?_ hdd
    exact base q _ _ (by norm_num) (by first_fac)
  case E8 q | F4 q | G2 q =>
    rw [show diagNumber _ = 1 from rfl, mul_one]
    exact base q _ _ (by norm_num) (by first_fac)
  case trialityD4 q =>
    rw [show diagNumber _ = 1 from rfl, mul_one]
    exact base q _ _ (by norm_num) (Dvd.intro_left _ rfl)
  case suzuki m => exact absurd rfl (hs m)
  case reeG2 m =>
    rw [show diagNumber _ = 1 from rfl, mul_one]
    exact ((dvd_pow_self 3 (by omega)).trans (dvd_pow_self _ (by norm_num))).mul_right _
  case reeF4 m =>
    rw [show diagNumber _ = 1 from rfl, mul_one]
    refine Dvd.dvd.mul_left ?_ _
    refine Dvd.dvd.trans ?_ (Dvd.intro (((2 ^ (2 * m + 1)) ^ 6 + 1) *
      ((2 ^ (2 * m + 1)) ^ 3 + 1) * (2 ^ (2 * m + 1) - 1)) (by ring :
        ((2 ^ (2 * m + 1)) ^ 4 - 1) * _ = _))
    rw [show (2 ^ (2 * m + 1)) ^ 4 = ((2 ^ (2 * m + 1)) ^ 2) ^ 2 by ring]
    refine three_sq (fun h ↦ ?_) (Nat.one_le_pow _ _ (by positivity))
    have := Nat.prime_three.dvd_of_dvd_pow (Nat.prime_three.dvd_of_dvd_pow h)
    omega
  case tits =>
    rw [show diagNumber .tits = 1 from rfl, mul_one]
    change 3 ∣ 17971200
    norm_num

theorem iv_3prime : IV_3prime := by
  intro hC hO T _ hT h3
  haveI := hT.1
  haveI := hT.2.1
  rcases hC T with ⟨h, -⟩ | ⟨m, hm, ⟨e⟩⟩ | ⟨d, ⟨e⟩⟩ | ⟨s, hs⟩
  · obtain ⟨a, b, hab⟩ := hT.2.2
    exact absurd ((IsCyclic.commGroup (α := T)).mul_comm a b) hab
  · refine absurd ?_ h3
    have h1 : 2 * Nat.card T = m.factorial := by
      rw [Nat.card_congr e.toEquiv]; exact two_mul_card_Alt m (by omega)
    have h2 : 3 ∣ 2 * Nat.card T := h1 ▸ Nat.dvd_factorial (by norm_num) (by omega)
    exact (Nat.Coprime.dvd_mul_left (by norm_num)).1 h2
  · by_contra hno
    push Not at hno
    refine h3 ?_
    rw [Nat.card_congr e.toEquiv, hO d]
    exact three_dvd_lie d.val d.2 fun n hn ↦ (hno d n hn).false e
  · refine absurd ?_ h3
    rw [hs.1]
    cases s <;> decide +kernel

/-! ### The isolated sets -/

/-- The numbers of section 2. `x = 2s'²…`: `x = q`, `s = 2^{n+1}`, `s² = 2x`. -/
theorem sz_num {n a b c : ℕ} (hn : 1 ≤ n) (ha : a = 2 ^ (2 * n + 1) - 1)
    (hb : b = 2 ^ (2 * n + 1) + 2 ^ (n + 1) + 1) (hc : c = 2 ^ (2 * n + 1) + 1 - 2 ^ (n + 1)) :
    b * c = (2 ^ (2 * n + 1)) ^ 2 + 1 ∧ a.Coprime b ∧ a.Coprime c ∧ b.Coprime c ∧ Odd (a * b * c) ∧
      1 < a ∧ 1 < b ∧ 1 < c ∧ b < 3 * (2 * a + 1) ∧ b < 3 * (2 * c + 1) ∧ a < 3 * (2 * b + 1) ∧
        a < 3 * (2 * c + 1) ∧ c < 3 * (2 * a + 1) ∧ c < 3 * (2 * b + 1) := by
  obtain ⟨x, hx⟩ : ∃ x, x = 2 ^ (2 * n + 1) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = 2 ^ (n + 1) := ⟨_, rfl⟩
  have h1 : s ^ 2 = 2 * x := by rw [hs, hx, ← pow_mul, ← pow_succ']; congr 1; ring
  have h2 : 2 * s ≤ x := by
    rw [hs, hx, ← pow_succ']; exact Nat.pow_le_pow_right two_pos (by omega)
  have h3 : 4 ≤ s := by
    rw [hs]; calc 4 = 2 ^ 2 := rfl
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega)
  have e1 : x % 2 = 0 := by rw [hx, pow_succ]; omega
  have e2 : s % 2 = 0 := by rw [hs, pow_succ]; omega
  rw [← hx] at ha hb hc ⊢
  rw [← hs] at hb hc
  have hbc : b * c = x ^ 2 + 1 := by
    have h4 : c + s = x + 1 := by omega
    have h5 : (b * c : ℤ) = x ^ 2 + 1 := by
      have e3 : (c : ℤ) = x + 1 - s := by linarith [show ((c : ℤ) + s = x + 1) by exact_mod_cast h4]
      have e4 : (b : ℤ) = x + s + 1 := by rw [hb]; push_cast; ring
      have e5 : (s : ℤ) ^ 2 = 2 * x := by exact_mod_cast h1
      rw [e3, e4]; linear_combination -e5
    exact_mod_cast h5
  have o1 : ∀ t : ℕ, t.Prime → t ∣ 2 → ∀ y, y % 2 = 1 → ¬ t ∣ y := by
    intro t ht h y hy h'
    have := (Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).1 h
    subst this; omega
  have hac : ∀ y, y ∣ x ^ 2 + 1 → a.Coprime y := by
    intro y hy
    refine Nat.coprime_of_dvd fun t ht h4 h5 ↦ ?_
    have h6 : t ∣ 2 := by
      have h7 : x ^ 2 + 1 = a * (x + 1) + 2 := by
        obtain ⟨z, rfl⟩ : ∃ z, x = z + 1 := ⟨x - 1, by omega⟩
        rw [ha, Nat.add_sub_cancel]; ring
      rw [h7] at hy
      exact (Nat.dvd_add_right (h4.mul_right _)).1 (h5.trans hy)
    exact o1 t ht h6 a (by omega) h4
  refine ⟨hbc, hac b ⟨c, hbc.symm⟩, hac c ⟨b, by rw [← hbc, mul_comm]⟩, ?_, ?_, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · refine Nat.coprime_of_dvd fun t ht h4 h5 ↦ ?_
    have h6 := Nat.dvd_sub h4 h5
    rw [show b - c = 2 * s by omega, hs, ← pow_succ'] at h6
    exact o1 t ht (ht.dvd_of_dvd_pow h6) b (by omega) h4
  · rw [mul_assoc, hbc]
    refine Odd.mul (Nat.odd_iff.2 (by omega)) (Nat.odd_iff.2 ?_)
    rw [Nat.add_mod, Nat.pow_mod, e1]

theorem iv_2_isolated : IV_2_isolated := by
  intro hO hS hSz d n a b c hd ha hb hc
  have hn : 1 ≤ n := by
    have := d.2.1
    rw [hd, LieTypeIndex.inStandardRange_iff] at this; exact this
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := sz_num hn ha hb hc
  haveI := finite_lie hO d
  have hcent := hSz d n hd
  rw [← ha, ← hb, ← hc] at hcent
  have hoa : ¬ 2 ∣ a ∧ ¬ 2 ∣ b ∧ ¬ 2 ∣ c := by
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;>
      exact (Nat.not_even_iff_odd.2 h5) (even_iff_two_dvd.2 (by
        first | exact (h.mul_right _).mul_right _ | exact (h.mul_left _).mul_right _ | exact h.mul_left _))
  have key : ∀ x : d.Group, x ≠ 1 → IsPiElt {2} x ∨ orderOf x ∣ a ∨ orderOf x ∣ b ∨ orderOf x ∣ c := by
    intro x hx
    have hxC : x ∈ centralizer {x} := mem_centralizer_singleton_iff.2 rfl
    rcases hcent x hx with h | ⟨-, h⟩
    · obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.1 h) ⟨x, hxC⟩
      rw [orderOf_mk] at hk
      refine .inl fun r hr hrx ↦ ?_
      rw [hk] at hrx
      exact (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow hrx)
    · have h9 : orderOf x ∣ Nat.card (centralizer {x}) := by
        rw [← orderOf_mk x hxC]; exact orderOf_dvd_natCard _
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with h | h | h <;> rw [h] at h9
      exacts [.inr (.inl h9), .inr (.inr (.inl h9)), .inr (.inr (.inr h9))]
  have hne : ∀ {x : d.Group} {t : ℕ}, t.Prime → t ∣ orderOf x → x ≠ 1 := by
    rintro x t ht h rfl
    rw [orderOf_one] at h; exact ht.one_lt.not_ge (Nat.le_of_dvd one_pos h)
  have nd : ∀ {u v t : ℕ}, u.Coprime v → t.Prime → t ∣ u → t ∣ v → False := fun h ht h1 h2 ↦
    ht.one_lt.not_ge (Nat.le_of_dvd one_pos (h ▸ Nat.dvd_gcd h1 h2))
  have two : ∀ {x : d.Group} {t : ℕ}, IsPiElt {2} x → t.Prime → t ∣ orderOf x → 2 ∣ t := by
    intro x t h ht h'
    have : t = 2 := h t ht h'
    rw [this]
  refine ⟨?_, h2, h3, h4, h5, h6, h7, h8, ?_, ?_, ?_, ?_⟩
  · rw [hO d, hd, lieOrder, inndiagOrder, show diagNumber (.suzuki n) = 1 from rfl, Nat.div_one,
      ← h1, ← ha]; ring
  · rintro x ⟨t, rfl, ht, htx⟩
    rcases key x (hne ht htx) with h | h | h | h
    · exact h
    exacts [absurd (htx.trans h) hoa.1, absurd (htx.trans h) hoa.2.1, absurd (htx.trans h) hoa.2.2]
  · rintro x ⟨t, hts, ht, htx⟩
    rcases key x (hne ht htx) with h | h | h | h
    · exact absurd ((two h ht htx).trans hts) hoa.1
    · exact fun r _ hrx ↦ hrx.trans h
    · exact (nd h2 ht hts (htx.trans h)).elim
    · exact (nd h3 ht hts (htx.trans h)).elim
  · rintro x ⟨t, hts, ht, htx⟩
    rcases key x (hne ht htx) with h | h | h | h
    · exact absurd ((two h ht htx).trans hts) hoa.2.1
    · exact (nd h2 ht (htx.trans h) hts).elim
    · exact fun r _ hrx ↦ hrx.trans h
    · exact (nd h4 ht hts (htx.trans h)).elim
  · rintro x ⟨t, hts, ht, htx⟩
    rcases key x (hne ht htx) with h | h | h | h
    · exact absurd ((two h ht htx).trans hts) hoa.2.2
    · exact (nd h3 ht (htx.trans h) hts).elim
    · exact (nd h4 ht (htx.trans h) hts).elim
    · exact fun r _ hrx ↦ hrx.trans h

theorem hallIsolated_of {S : Type} [Group S] {N m R : ℕ} (h : Nat.card S = N) (h1 : 1 < m)
    (h2 : Odd m) (h3 : N = m * R) (h4 : m.Coprime R) (h5 : PiIsolated S (piOf m)) :
    HallIsolated S m := by
  refine ⟨h1, h2, ⟨R, h.trans h3⟩, ?_, h5⟩
  rw [h, h3, Nat.mul_div_cancel_left _ (by omega)]; exact h4

theorem iv_2 : IV_2 := by
  intro hC hO hS hT hGK hSz d n hd G _ hG
  have hn : 1 ≤ n := by
    have := d.2.1
    rw [hd, LieTypeIndex.inStandardRange_iff] at this; exact this
  obtain ⟨a, ha⟩ : ∃ a, a = 2 ^ (2 * n + 1) - 1 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = 2 ^ (2 * n + 1) + 2 ^ (n + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 2 ^ (2 * n + 1) + 1 - 2 ^ (n + 1) := ⟨_, rfl⟩
  obtain ⟨hcard, h2, h3, h4, h5, h6, h7, h8, i0, i1, i2, i3⟩ := iv_2_isolated hO hS hSz d n a b c hd
    ha hb hc
  obtain ⟨hbc, -, -, -, -, -, -, -, l1, l2, l3, l4, l5, l6⟩ := sz_num hn ha hb hc
  have hNS := nonabSimple_lie hO hS d
  haveI := hNS.1
  haveI := InCl.finite hG
  obtain ⟨x, hx⟩ : ∃ x, x = 2 ^ (2 * n + 1) := ⟨_, rfl⟩
  have hx1 : 1 ≤ x := hx ▸ Nat.one_le_two_pow
  rw [← hx] at hcard hbc ha
  have oa : Odd a ∧ Odd b ∧ Odd c := by
    rw [Nat.odd_mul, Nat.odd_mul] at h5; exact ⟨h5.1.1, h5.1.2, h5.2⟩
  have c2 : ∀ {y : ℕ}, Odd y → y.Coprime (x ^ 2) := by
    intro y hy
    rw [hx, ← pow_mul]
    exact (Nat.coprime_two_right.2 hy).pow_right _
  have HA : HallIsolated d.Group a := hallIsolated_of hcard h6 oa.1 (R := x ^ 2 * (b * c)) (by ring)
    ((c2 oa.1).mul_right (h2.mul_right h3)) i1
  have HB : HallIsolated d.Group b := hallIsolated_of hcard h7 oa.2.1 (R := x ^ 2 * (a * c)) (by ring)
    ((c2 oa.2.1).mul_right (h2.symm.mul_right h4)) i2
  have HC : HallIsolated d.Group c := hallIsolated_of hcard h8 oa.2.2 (R := x ^ 2 * (a * b)) (by ring)
    ((c2 oa.2.2).mul_right (h3.symm.mul_right h4.symm)) i3
  have hx0 : x ^ 2 ≠ 0 := by positivity
  have habc : a * b * c ≠ 0 := by positivity
  -- no normal `r`-subgroups
  have hrad : solvableRadical G = ⊥ := by
    by_contra hK
    haveI := (solvableRadicalSpec G).1
    obtain ⟨r, N, hr, hN, hN1, -, hp, -⟩ := exists_normal_pGroup_le (solvableRadical G)
      (solvableRadicalSpec G).2.1 hK
    haveI := Fact.mk hr
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 hp
    have hk0 : k ≠ 0 := by rintro rfl; exact hN1 (Subgroup.card_eq_one.1 (by simpa using hk))
    have key := (iv_12 d.Group G hNS hG r k N hr hN hk).1
    by_cases hr2 : r = 2
    · subst hr2
      have n2 : ∀ {y : ℕ}, Odd y → ¬ 2 ∣ y := fun h ↦ by
        rw [← even_iff_two_dvd, Nat.not_even_iff_odd]; exact h
      obtain ⟨b1, b2⟩ := key b HB (n2 oa.2.1)
      obtain ⟨c1, -⟩ := key c HC (n2 oa.2.2)
      have h9 : 2 ^ k ≡ 1 [MOD x ^ 2 + 1] := by
        rw [← hbc]; exact (Nat.modEq_and_modEq_iff_modEq_mul h4).1 ⟨b1, c1⟩
      have h10 : rPart 2 (Nat.card d.Group) = 2 ^ ((2 * n + 1) * 2) :=
        rPart_two_of_form (m := a * b * c) (by rw [hcard, hx, ← pow_mul]) (n2 h5)
      have h11 := (iv_O (2 * n + 1) (by omega)).2.2.1
      rw [← hx] at h11
      have h12 : 4 * (2 * n + 1) ∣ k := by
        rw [← h11]
        refine orderOf_dvd_of_pow_eq_one ?_
        have := (ZMod.natCast_eq_natCast_iff _ _ _).2 h9
        exact_mod_cast this
      have h13 := (b2 hk0).1
      rw [h10] at h13
      have h14 := (Nat.pow_lt_pow_iff_right (show 1 < 2 by norm_num)).1 h13
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) h12
      omega
    · have hrx : ¬ r ∣ x ^ 2 := by
        rw [hx, ← pow_mul]
        exact fun h ↦ hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow h))
      have hrG : r ∣ x ^ 2 * (a * b * c) := by
        rw [← hcard, ← hG.1]; exact (dvd_pow_self r hk0).trans (hk ▸ card_subgroup_dvd_card N)
      have nd : ∀ {u v : ℕ}, u.Coprime v → r ∣ u → ¬ r ∣ v := fun h h1 h2 ↦
        hr.one_lt.not_ge (Nat.le_of_dvd one_pos (h ▸ Nat.dvd_gcd h1 h2))
      -- `r ∣ u`, isolated `v`
      have fin : ∀ {u v w : ℕ}, HallIsolated d.Group v → u ≠ 0 → w ≠ 0 →
          Nat.card d.Group = u * w → ¬ r ∣ w → ¬ r ∣ v → u < 3 * (2 * v + 1) → False := by
        intro u v w hv hu0 hw0 huw hrw hrv hlt
        obtain ⟨-, e2⟩ := key v hv hrv
        obtain ⟨e2, e3⟩ := e2 hk0
        have e3 := e3 hr2
        have e4 : rPart r (Nat.card d.Group) = rPart r u := by
          rw [rPart, huw, Nat.factorization_mul hu0 hw0, Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd hrw, add_zero]; rfl
        have e5 : rPart r u ≤ u := Nat.le_of_dvd (Nat.pos_of_ne_zero hu0) (rPart_dvd r u)
        have e6 : r * r ^ k ≤ rPart r (Nat.card d.Group) := by
          rw [rPart] at e2 ⊢
          rw [← pow_succ']
          exact Nat.pow_le_pow_right hr.pos ((Nat.pow_lt_pow_iff_right hr.one_lt).1 e2)
        have e7 : 3 ≤ r := Nat.succ_le_of_lt (lt_of_le_of_ne hr.two_le (Ne.symm hr2))
        have := Nat.mul_le_mul e7 e3
        omega
      rcases hr.dvd_mul.1 ((hr.dvd_mul.1 hrG).resolve_left hrx) with h | h
      · rcases hr.dvd_mul.1 h with h | h
        · refine fin (u := a) (w := x ^ 2 * (b * c)) HB (by omega) (by positivity) (by rw [hcard]; ring)
            ?_ (nd h2 h) l3
          rw [hr.dvd_mul, hr.dvd_mul]
          exact fun h' ↦ h'.elim hrx (·.elim (nd h2 h) (nd h3 h))
        · refine fin (u := b) (w := x ^ 2 * (a * c)) HA (by omega) (by positivity) (by rw [hcard]; ring)
            ?_ (nd h2.symm h) l1
          rw [hr.dvd_mul, hr.dvd_mul]
          exact fun h' ↦ h'.elim hrx (·.elim (nd h2.symm h) (nd h4 h))
      · refine fin (u := c) (w := x ^ 2 * (a * b)) HA (by omega) (by positivity) (by rw [hcard]; ring)
          ?_ (nd h3.symm h) l5
        rw [hr.dvd_mul, hr.dvd_mul]
        exact fun h' ↦ h'.elim hrx (·.elim (nd h3.symm h) (nd h4.symm h))
  -- the set of the odd primes is isolated
  have hiso : PiIsolated d.Group (piOf (a * b * c)) := by
    rintro y ⟨t, hts, ht, hty⟩
    rcases ht.dvd_mul.1 hts with h | h
    · rcases ht.dvd_mul.1 h with h | h
      · exact fun r hr hry ↦ ((i1 y ⟨t, h, ht, hty⟩ r hr hry : r ∣ a).mul_right b).mul_right c
      · exact fun r hr hry ↦ ((i2 y ⟨t, h, ht, hty⟩ r hr hry : r ∣ b).mul_left a).mul_right c
    · exact fun r hr hry ↦ (i3 y ⟨t, h, ht, hty⟩ r hr hry : r ∣ c).mul_left _
  have hcG : Nat.card G = x ^ 2 * (a * b * c) := hG.1.trans hcard
  obtain ⟨t, ht, hta⟩ := Nat.exists_prime_and_dvd (by omega : a ≠ 1)
  obtain ⟨T, hTn, hTs, hi⟩ := TD.t1_simpleNormal hT hGK G (piOf (a * b * c))
    (by rw [hcG, hx]; exact (even_two.pow_of_ne_zero (by omega)).pow_of_ne_zero two_ne_zero |>.mul_right _)
    (fun h ↦ (Nat.not_even_iff_odd.2 h5) (even_iff_two_dvd.2 h))
    ⟨t, (hta.mul_right b).mul_right c, ht, hcG ▸ ((hta.mul_right b).mul_right c).mul_left _⟩
    ((TD.t1_4_isolated d.Group G hG _ hiso).1) hrad
  have hTi : Nat.card T * T.index = x ^ 2 * (a * b * c) := by rw [T.card_mul_index, hcG]
  -- `3 ∤ |T|`
  have h3G : ¬ 3 ∣ x ^ 2 * (a * b * c) := by
    have h9 : x ^ 2 * (a * b * c) = x ^ 2 * (a * (x ^ 2 + 1)) := by rw [← hbc]; ring
    have h10 : x % 3 = 2 := by rw [hx, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; simp
    rw [h9, Nat.prime_three.dvd_mul, Nat.prime_three.dvd_mul]
    rintro (h | h | h)
    · have := Nat.prime_three.dvd_of_dvd_pow h; omega
    · omega
    · have := Nat.mod_eq_zero_of_dvd h
      rw [Nat.add_mod, Nat.pow_mod, h10] at this; norm_num at this
  obtain ⟨d', n', hd', ⟨e⟩⟩ := iv_3prime hC hO T hTs fun h ↦ h3G (hTi ▸ h.mul_right _)
  obtain ⟨y, hy⟩ : ∃ y, y = 2 ^ (2 * n' + 1) := ⟨_, rfl⟩
  have hy1 : 1 ≤ y := hy ▸ Nat.one_le_two_pow
  have hTc : Nat.card T = y ^ 2 * ((y ^ 2 + 1) * (y - 1)) := by
    rw [Nat.card_congr e.toEquiv, hO d', hd', lieOrder, inndiagOrder,
      show diagNumber (.suzuki n') = 1 from rfl, Nat.div_one, ← hy]
  have odd1 : ∀ z k : ℕ, z = 2 ^ (2 * k + 1) → Odd ((z ^ 2 + 1) * (z - 1)) := by
    intro z k hz
    have e1 : z % 2 = 0 := by rw [hz, pow_succ]; omega
    have e2 : 1 ≤ z := hz ▸ Nat.one_le_two_pow
    refine Odd.mul (Nat.odd_iff.2 ?_) (Nat.odd_iff.2 (by omega))
    rw [Nat.add_mod, Nat.pow_mod, e1]
  have hR : a * b * c = (x ^ 2 + 1) * (x - 1) := by rw [← ha, ← hbc]; ring
  have cpow : ∀ z k : ℕ, z = 2 ^ (2 * k + 1) → ∀ w : ℕ, Odd w → w.Coprime (z ^ 2) := by
    intro z k hz w hw
    rw [hz, ← pow_mul]; exact (Nat.coprime_two_right.2 hw).pow_right _
  have hd1 : (x ^ 2 + 1) * (x - 1) ∣ (y ^ 2 + 1) * (y - 1) := by
    have h9 : a * b * c ∣ Nat.card T := by
      refine Nat.Coprime.dvd_of_dvd_mul_right ?_ (by rw [hTi]; exact dvd_mul_left _ _)
      exact Nat.coprime_of_dvd fun r hr h1 h2 ↦ hi r hr h2 h1
    rw [hR, hTc] at h9
    exact (cpow y n' hy _ (odd1 x n hx)).dvd_of_dvd_mul_left h9
  have hd2 : (y ^ 2 + 1) * (y - 1) ∣ (x ^ 2 + 1) * (x - 1) := by
    have h9 : (y ^ 2 + 1) * (y - 1) ∣ x ^ 2 * ((x ^ 2 + 1) * (x - 1)) := by
      rw [← hR, ← hTi, hTc]; exact Dvd.intro_left (y ^ 2 * T.index) (by ring)
    exact (cpow x n hx _ (odd1 y n' hy)).dvd_of_dvd_mul_left h9
  have heq := Nat.dvd_antisymm hd1 hd2
  have mono : ∀ u v : ℕ, 1 ≤ u → u < v → (u ^ 2 + 1) * (u - 1) < (v ^ 2 + 1) * (v - 1) := by
    intro u v hu huv
    exact Nat.mul_lt_mul_of_lt_of_le (Nat.succ_lt_succ (Nat.pow_lt_pow_left huv two_ne_zero))
      (by omega) (by omega)
  have hxy : x = y := by
    rcases Nat.lt_trichotomy x y with h | h | h
    · exact absurd heq (mono x y hx1 h).ne
    · exact h
    · exact absurd heq (mono y x hy1 h).ne'
  have hTG : Nat.card T = Nat.card G := by rw [hTc, hcG, hR, hxy]
  have hTtop : T = ⊤ := Subgroup.eq_top_of_card_eq _ hTG
  subst hTtop
  exact isSimpleGroup_congr Subgroup.topEquiv.symm hTs.2.1

end Kourovka.Blueprint.TB4
