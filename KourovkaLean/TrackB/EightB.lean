import KourovkaLean.TrackB.EvenK
import KourovkaLean.TrackB.Chief

/-!
# Vol. II, Part III: 8b, `|K|` even and `T` of characteristic 2 is impossible
-/

namespace Kourovka.Blueprint

open Allowed Subgroup TauCeti Finset

set_option maxRecDepth 100000

theorem ord13 : (2 : ZMod 13) ^ 12 = 1 := by decide

theorem tits_num : lieOrder .tits = 2 ^ 11 * 3 ^ 3 * 5 ^ 2 * 13 ∧ lieOut .tits = 2 := by
  constructor <;> decide +kernel

/-- The primes of the Tits group: a prime with `ord(2) ≥ 7` is 13, so `ord(2) ∣ 12`. -/
theorem tits_ord {u : ℕ} (hu : u.Prime) (h7 : 7 ≤ orderOf (2 : ZMod u)) (h : u ∣ lieOrder .tits) :
    orderOf (2 : ZMod u) = 12 := by
  rw [tits_num.1] at h
  have p : ∀ s k : ℕ, s.Prime → u ∣ s ^ k → u = s := fun s k hs h ↦
    (Nat.prime_dvd_prime_iff_eq hu hs).1 (hu.dvd_of_dvd_pow h)
  simp only [hu.dvd_mul] at h
  rcases h with ((h | h) | h) | h
  · obtain rfl := p 2 11 Nat.prime_two h
    rw [show (2 : ZMod 2) = 0 by decide, orderOf_zero] at h7; omega
  · obtain rfl := p 3 3 Nat.prime_three h
    have := Nat.le_of_dvd two_pos (orderOf_dvd_of_pow_eq_one two_sq_three); omega
  · obtain rfl := p 5 2 Nat.prime_five h
    rw [ord5'] at h7; omega
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hu (by norm_num)).1 h
    have h1 := orderOf_dvd_of_pow_eq_one ord13
    have h2 := Nat.le_of_dvd (by norm_num) h1
    generalize orderOf (2 : ZMod 13) = o at h1 h2 h7 ⊢
    interval_cases o <;> omega

/-- Everything that 8b uses, for one `G`. -/
structure Ctx (d d' : LieTypeIndex) (R K k : ℕ) : Prop where
  hR : R * K = lieOrder d
  hk : R = lieOrder d' * k
  hkd : k ∣ lieOut d'
  hK2 : topOne d ≤ K.factorization 2
  hKpos : 0 < K
  htits : d' = .tits → topOne d = 12
  hA1 : d' ≠ .tits → topOne d' = topOne d
  hA2 : ∀ w : ℕ, w.Prime → orderOf (2 : ZMod w) = topTwo d → w ∣ R →
    d' ≠ .tits ∧ topTwo d' = topTwo d

theorem Ctx.v2 {d d' : LieTypeIndex} {R K k : ℕ} (h : Ctx d d' R K k) (hv : d.Valid)
    (hc : d.characteristic = 2) (hv' : d'.Valid) (hc' : d'.characteristic = 2) :
    d'.fieldExponent * lieN d' + topOne d ≤ d.fieldExponent * lieN d := by
  have h1 := fact_two d hv hc
  have hd0 := (lieOrder_pos' d hv).ne'
  have hR0 : R ≠ 0 := by intro h0; have := h.hR; rw [h0, zero_mul] at this; exact hd0 this.symm
  rw [← h.hR, Nat.factorization_mul hR0 h.hKpos.ne', add_apply] at h1
  have h2 : (lieOrder d').factorization 2 ≤ R.factorization 2 :=
    (Nat.factorization_le_iff_dvd (lieOrder_pos' d' hv').ne' hR0).2 ⟨k, h.hk⟩ 2
  rw [fact_two d' hv' hc'] at h2
  have := h.hK2
  omega

/-- `|T| > 2^X`, and `|T| > 2^{2aM'}`. -/
theorem Ctx.big {d d' : LieTypeIndex} {R K k : ℕ} (h : Ctx d d' R K k)
    (hv' : d'.Valid) (hc' : d'.characteristic = 2) (hR0 : 0 < R) :
    2 ^ topOne d < R ∧ (d' ≠ .tits → 2 ^ (2 * (d'.fieldExponent * lieN d')) < R) := by
  have hle : lieOrder d' ≤ R := Nat.le_of_dvd hR0 ⟨k, h.hk⟩
  have h2 : d' ≠ .tits → 2 ^ (2 * (d'.fieldExponent * lieN d')) < R := by
    intro ht
    have h1 := iii_order_gt_sq d' hv'.1 hc'
    have h3 := rPart_char d' hv'
    rw [hc'] at h3
    rw [h3, ← pow_mul, mul_comm _ 2] at h1
    exact h1.trans_le hle
  refine ⟨?_, h2⟩
  by_cases ht : d' = .tits
  · rw [h.htits ht]
    subst ht
    rw [tits_num.1] at hle
    exact lt_of_lt_of_le (by norm_num) hle
  · refine lt_of_le_of_lt (Nat.pow_le_pow_right two_pos ?_) (h2 ht)
    rw [← h.hA1 ht]
    have := M_ge d' hv'
    calc topOne d' = d'.fieldExponent * (topIndex d').1 := rfl
      _ ≤ d'.fieldExponent * (2 * lieN d') := Nat.mul_le_mul_left _ this
      _ = _ := by ring

theorem topOne_D (n : ℕ) (q : PrimePower) : topOne (.D n q) = q.exponent * (2 * n - 2) ∧
    topTwo (.D n q) = q.exponent * (2 * n - 4) := ⟨by simp [topOne, topIndex], by simp [topTwo, topIndex]⟩

theorem topOne_B (n : ℕ) (q : PrimePower) : topOne (.B n q) = q.exponent * (2 * n) ∧
    topTwo (.B n q) = q.exponent * (2 * n - 2) := ⟨by simp [topOne, topIndex], by simp [topTwo, topIndex]⟩

theorem two_pow_card {q : PrimePower} (hq : q.p = 2) (m : ℕ) : 2 ^ (q.exponent * m) = q.card ^ m := by
  rw [card_eq_two_pow hq, pow_mul]

/-- The count in `K`: `|G/K| ≤ c`. -/
theorem R_le {S K R c : ℕ} (hS : R * K = S) (hK : 0 < K) {N : ℕ} (h : S ≤ c * N) (hN : N ≤ K) :
    R ≤ c := by
  refine Nat.le_of_mul_le_mul_right ?_ hK
  rw [hS]; exact h.trans (Nat.mul_le_mul_left _ hN)

/-- `S = Sp_8(2)`: 7 does not divide `|G/K|`. -/
theorem sp8_seven {q : PrimePower} (hq : q.card = 2) {d' : LieTypeIndex} {R K k : ℕ}
    (h : Ctx (.B 4 q) d' R K k) (hv' : d'.Valid) (hc' : d'.characteristic = 2)
    (hv : LieTypeIndex.Valid (.B 4 q)) : ¬ 7 ∣ R := by
  obtain ⟨hp, he⟩ : q.p = 2 ∧ q.exponent = 1 := by
    have h1 : q.p ∣ 2 := by rw [← hq, q.card_def]; exact dvd_pow_self _ q.exponent_pos.ne'
    have h2 := (Nat.prime_dvd_prime_iff_eq q.prime_p Nat.prime_two).1 h1
    exact ⟨h2, (exp_card h2).1.1 hq⟩
  have hX : topOne (.B 4 q) = 8 := by rw [(topOne_B 4 q).1, he]
  have h2 := h.v2 hv (by simpa using hp) hv' hc'
  have ht : d' ≠ .tits := fun ht ↦ by have := h.htits ht; omega
  have h1 := h.hA1 ht
  rw [hX] at h1 h2
  simp only [LieTypeIndex.fieldExponent, he, lieN] at h2
  have hs := hv'.1
  rw [LieTypeIndex.inStandardRange_iff] at hs
  have hkd := h.hkd
  rw [h.hk]
  unfold topOne at h1
  have tri : ∀ n, 2 * (n * (n + 1) / 2) = n * (n + 1) := fun n ↦
    Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
  have fin : ∀ o t : ℕ, lieOrder d' = o → lieOut d' = t → ¬ 7 ∣ o * t → ¬ 7 ∣ lieOrder d' * k := by
    intro o t h1 h2 h3 h4
    rw [h1] at h4
    exact h3 (h4.trans (Nat.mul_dvd_mul_left _ (h2 ▸ hkd)))
  cases d' <;> simp only [LieTypeIndex.fieldExponent, topIndex, lieN, LieTypeIndex.characteristic] at h1 h2 hc'
  case A n q' =>
    have hf := q'.exponent_pos
    have h3 := tri n
    have hn : n = 1 := by
      by_contra hn
      have : 2 ≤ n := by omega
      have h4 : q'.exponent * (n * (n + 1)) ≤ 16 := by rw [← h3]; nlinarith
      have h5 : q'.exponent * (n * (n + 1)) = 8 * n := by rw [← h1]; ring
      have : n = 2 := by omega
      subst this; omega
    subst hn
    have he' : q'.exponent = 4 := by omega
    have hc : q'.card = 16 := by rw [card_eq_two_pow hc', he']; norm_num
    refine fin 4080 4 ?_ ?_ (by norm_num)
    · simp only [lieOrder, inndiagOrder, diagNumber, hc]; decide +kernel
    · simp only [lieOut, diagNumber, fieldNumber, graphNumber, hc, he']; decide +kernel
  case twistedA n q' =>
    exfalso
    have hf := q'.exponent_pos
    have h3 := tri n
    split_ifs at h1 with a1 a2 a3 <;> simp only at h1
    · omega
    · omega
    · have h4 : 4 * 5 ≤ n * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
      have : 1 * 10 ≤ q'.exponent * (n * (n + 1) / 2) := Nat.mul_le_mul hf (by omega)
      omega
    · have h4 : 4 * 5 ≤ n * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
      have : 1 * 10 ≤ q'.exponent * (n * (n + 1) / 2) := Nat.mul_le_mul hf (by omega)
      omega
  case B n q' =>
    have hf := q'.exponent_pos
    have hn : n = 2 := by
      by_contra hn
      have : 3 ≤ n := by omega
      have h5 : 2 * (q'.exponent * n ^ 2) = 8 * n := by rw [← h1]; ring
      omega
    subst hn
    have he' : q'.exponent = 2 := by omega
    have hc : q'.card = 4 := by rw [card_eq_two_pow hc', he']; norm_num
    refine fin 979200 4 ?_ ?_ (by norm_num)
    · simp only [lieOrder, inndiagOrder, diagNumber, hc]; decide +kernel
    · simp only [lieOut, diagNumber, fieldNumber, graphNumber, hc, he', hc']; decide +kernel
  case C n q' => exact absurd hc' hs.2
  case D n q' =>
    exfalso
    have hf := q'.exponent_pos
    have h4 : 4 * 3 ≤ n * (n - 1) := Nat.mul_le_mul hs (by omega)
    have : 1 * 12 ≤ q'.exponent * (n * (n - 1)) := Nat.mul_le_mul hf h4
    omega
  case twistedD n q' =>
    exfalso
    have hf := q'.exponent_pos
    have h4 : 4 * 3 ≤ n * (n - 1) := Nat.mul_le_mul hs (by omega)
    have : 1 * 12 ≤ q'.exponent * (n * (n - 1)) := Nat.mul_le_mul hf h4
    omega
  case tits => exact absurd rfl ht
  all_goals exfalso; omega

/-- `S = Ω^+_8(q)`, `w ∤ |T|`: `|G/K| < 2^{8f}` and the three small types. -/
theorem d4_small {q : PrimePower} (hq : q.p = 2) (hf2 : 2 ≤ q.exponent) {d' : LieTypeIndex} {R K k : ℕ}
    (h : Ctx (.D 4 q) d' R K k) (hv' : d'.Valid) (hc' : d'.characteristic = 2) (hR0 : 0 < R)
    {w : ℕ} (hw : w.Prime) (hwo : orderOf (2 : ZMod w) = q.exponent * 4)
    (hcount : R * (w - 1) ≤ 4 * ((q.card ^ 2 + 1) * (q.card ^ 2 * (q.card ^ 4 - 1))))
    {u : ℕ} (hu : u.Prime) (hu5 : 5 ≤ u) (huo : orderOf (q.card : ZMod u) = 3)
    (hu2 : 3 * q.exponent ≠ 6 → orderOf (2 : ZMod u) = 3 * q.exponent) (huT : u ∣ lieOrder d') :
    False := by
  have hX : topOne (.D 4 q) = q.exponent * 6 := (topOne_D 4 q).1
  have hq4 := (exp_card hq).2.2 hf2
  -- `w ≥ 4 f + 1`
  have hw1 : q.exponent * 4 ≤ w - 1 := by
    haveI := Fact.mk hw
    have h0 : (2 : ZMod w) ≠ 0 := by
      intro h; rw [h, orderOf_zero] at hwo; omega
    exact Nat.le_of_dvd (by have := hw.two_le; omega) (hwo ▸ ZMod.orderOf_dvd_card_sub_one h0)
  set c := (q.card ^ 2 + 1) * (q.card ^ 2 * (q.card ^ 4 - 1)) with hc
  have hcle : c ≤ 2 * q.card ^ 8 := by
    have a1 : q.card ^ 2 + 1 ≤ 2 * q.card ^ 2 := by
      have := Nat.one_le_pow 2 q.card (by omega); omega
    calc c ≤ (2 * q.card ^ 2) * (q.card ^ 2 * q.card ^ 4) :=
          Nat.mul_le_mul a1 (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      _ = _ := by ring
  have hRc : R * q.exponent ≤ c := by
    have : R * (q.exponent * 4) ≤ 4 * c := (Nat.mul_le_mul_left _ hw1).trans hcount
    nlinarith
  have hR8 : R ≤ q.card ^ 8 := by
    have : R * 2 ≤ R * q.exponent := Nat.mul_le_mul_left _ hf2
    omega
  have hle : lieOrder d' ≤ R := Nat.le_of_dvd hR0 ⟨k, h.hk⟩
  by_cases ht : d' = .tits
  · subst ht
    have h12 := h.htits rfl
    rw [hX] at h12
    have he : q.exponent = 2 := by omega
    have hc4 : q.card = 4 := by rw [card_eq_two_pow hq, he]; norm_num
    rw [tits_num.1] at hle
    rw [hc4] at hR8
    norm_num at hle hR8
    omega
  have h1 := h.hA1 ht
  have hbig := (h.big hv' hc' hR0).2 ht
  rw [hX] at h1
  have hpow : q.card ^ 8 = 2 ^ (8 * q.exponent) := by rw [card_eq_two_pow hq, ← pow_mul, mul_comm]
  rw [hpow] at hR8
  have hM : 2 * (d'.fieldExponent * lieN d') < 8 * q.exponent := by
    by_contra h3
    have := Nat.pow_le_pow_right two_pos (not_lt.1 h3)
    omega
  have hs := hv'.1
  rw [LieTypeIndex.inStandardRange_iff] at hs
  have tri : ∀ n, 2 * (n * (n + 1) / 2) = n * (n + 1) := fun n ↦
    Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
  -- `8 h1 ≤ 12 M'` is impossible
  have key : 2 * (topIndex d').1 ≤ 3 * lieN d' → False := by
    intro h3
    unfold topOne at h1
    have h4 : d'.fieldExponent * (2 * (topIndex d').1) ≤ d'.fieldExponent * (3 * lieN d') :=
      Nat.mul_le_mul_left _ h3
    have h5 : d'.fieldExponent * (2 * (topIndex d').1) = 2 * (q.exponent * 6) := by rw [← h1]; ring
    have h6 : d'.fieldExponent * (3 * lieN d') = 3 * (d'.fieldExponent * lieN d') := by ring
    omega
  unfold topOne at h1
  cases d' <;> simp only [LieTypeIndex.fieldExponent, topIndex, lieN, LieTypeIndex.characteristic] at h1 key hc' hs
  case A n q' =>
    rcases Nat.lt_or_ge n 2 with hn | hn
    · obtain rfl : n = 1 := by omega
      -- `PSL_2(q³)`
      have he : q'.exponent = 3 * q.exponent := by omega
      have hdg : diagNumber (.A 1 q') = 1 := by
        have h2 := two_dvd_card hc'
        have := card_two_le q'
        exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega)
      have hord := diag_mul _ hv'
      rw [hdg, mul_one] at hord
      simp only [inndiagOrder] at hord
      rw [show Icc 2 (1 + 1) = {2} by decide, prod_singleton, show 1 * (1 + 1) / 2 = 1 by rfl, pow_one] at hord
      have hx : 2 ≤ q'.card := card_two_le q'
      have h2 : q'.card ^ 2 ≤ 2 * (q'.card ^ 2 - 1) := by
        have : 2 ^ 2 ≤ q'.card ^ 2 := Nat.pow_le_pow_left hx 2
        omega
      have h3 : q'.card ^ 3 ≤ 2 * lieOrder (.A 1 q') := by
        rw [hord]
        calc q'.card ^ 3 = q'.card * q'.card ^ 2 := by ring
          _ ≤ q'.card * (2 * (q'.card ^ 2 - 1)) := Nat.mul_le_mul_left _ h2
          _ = _ := by ring
      have h4 : q'.card ^ 3 = 2 ^ (9 * q.exponent) := by
        rw [card_eq_two_pow hc', he, ← pow_mul]; congr 1; ring
      have h5 : 2 * 2 ^ (8 * q.exponent) < 2 ^ (9 * q.exponent) := by
        rw [← pow_succ']; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega
    · refine key ?_
      have := tri n
      nlinarith
  case twistedA n q' =>
    have h3 := tri n
    split_ifs at h1 key with a1 a2 a3 <;> simp only at h1 key
    · -- `PSU_3(q)`
      subst a1
      have hqq : q' = q := PP_ext (hc'.trans hq.symm) (by omega)
      subst hqq
      have h4 := ((u2_not hq (le_refl 4) (by decide) hu hu5 (by simpa using huo)).2 rfl).2
      refine h4 (huT.trans ?_)
      rw [← diag_mul _ hv']; exact Nat.dvd_mul_right _ _
    · exact key (by rw [a2]; norm_num)
    · exact key (by nlinarith [show 4 ≤ n by omega])
    · exact key (by nlinarith [show 4 ≤ n by omega])
  case B n q' => exact key (by nlinarith)
  case C n q' => exact absurd hc' hs.2
  case D n q' =>
    exact key (by have : n * 3 ≤ n * (n - 1) := Nat.mul_le_mul_left _ (by omega)
                  omega)
  case twistedD n q' =>
    exact key (by have : n * 3 ≤ n * (n - 1) := Nat.mul_le_mul_left _ (by omega)
                  omega)
  case suzuki m =>
    -- `4 (2m+1) = 6 f`
    have hord : lieOrder (.suzuki m) = (2 ^ (2 * m + 1)) ^ 2 * (((2 ^ (2 * m + 1)) ^ 2 + 1) *
        (2 ^ (2 * m + 1) - 1)) := by simp only [lieOrder, inndiagOrder, diagNumber, Nat.div_one]
    rcases Nat.lt_or_ge q.exponent 3 with h3 | h3
    · have he : q.exponent = 2 := by omega
      obtain rfl : m = 1 := by omega
      have hc4 : q.card = 4 := by rw [card_eq_two_pow hq, he]; norm_num
      have hw17 : 17 ≤ w := by
        rw [he] at hwo
        haveI := Fact.mk hw
        have h0 : (2 : ZMod w) ≠ 0 := by
          intro h; rw [h, orderOf_zero] at hwo; omega
        have h4 : 8 ∣ w - 1 := by
          have := ZMod.orderOf_dvd_card_sub_one h0; rw [hwo] at this; exact this
        have : w ≠ 9 := by rintro rfl; exact absurd hw (by norm_num)
        have := hw.two_le
        omega
      have hord' : lieOrder (.suzuki 1) = 29120 := by rw [hord]; norm_num
      rw [hord'] at hle
      have hc' : c = 69360 := by rw [hc, hc4]; norm_num
      rw [hc'] at hcount
      have : 29120 * 16 ≤ R * (w - 1) := Nat.mul_le_mul hle (by omega)
      omega
    · have ho2 := hu2 (by omega)
      have ho2' : orderOf (2 : ZMod u) = (2 * m + 1) * 2 := by omega
      rw [hord] at huT
      have h20 : ¬ u ∣ (2 ^ (2 * m + 1)) ^ 2 := fun h ↦ by
        have := (Nat.prime_dvd_prime_iff_eq hu Nat.prime_two).1
          (hu.dvd_of_dvd_pow (hu.dvd_of_dvd_pow h)); omega
      rcases hu.dvd_mul.1 ((hu.dvd_mul.1 huT).resolve_left h20) with h4 | h4
      · have h5 := dvd_minus ho2'
        have h6 := Nat.dvd_sub h4 h5
        have h7 := Nat.one_le_pow 2 (2 ^ (2 * m + 1)) (by positivity)
        rw [show (2 ^ (2 * m + 1)) ^ 2 + 1 - ((2 ^ (2 * m + 1)) ^ 2 - 1) = 2 by omega] at h6
        have := Nat.le_of_dvd two_pos h6; omega
      · rw [← pow_one (2 ^ (2 * m + 1))] at h4
        have := Nat.le_of_dvd (by omega) (tab_minus h4)
        omega
  case tits => exact absurd rfl ht
  case reeG2 => exact absurd hc' (by norm_num)
  all_goals exact key (by norm_num)

set_option maxHeartbeats 3200000 in
theorem iii_8b : III_8b := by
  intro hO hS hOut hCA hZ hFT hF d hd G _ hG hev d' hc' ⟨e⟩
  haveI := finite_lie hO d
  haveI := InCl.finite hG
  have h := primes_soc hO hS hZ hFT hF hCA d (.inr hd) G hG
  obtain ⟨hv, hch, ht⟩ := S_valid (.inr hd)
  obtain ⟨a1, a2, a3, a4⟩ := iii_adjacency hO hS d (.inr (.inr hd))
  obtain ⟨⟨u₁, h1, ho1⟩, ⟨u₂, h2, ho2⟩, hy⟩ := (iii_primes_exist hZ d.val).2 hd
  obtain ⟨b0, b1, c1⟩ := h u₁ (.inl h1)
  obtain ⟨u5, uS, un2⟩ := a1 u₁ h1
  have hn : Nonadjacent G 2 u₁ := InCl.nonadjacent hG un2
  have hsoc : Nat.card (Soc G) = lieOrder d'.val := by rw [← hO d', Nat.card_congr e.toEquiv]
  obtain ⟨k, hk, hkd⟩ := iii_index hO hS hOut (Rbar G) b0 d' ⟨e⟩
  have hcK : Nat.card (Rbar G) * Nat.card (solvableRadical G) = lieOrder d.val := by
    rw [← hO d, ← hG.1, ← Subgroup.card_eq_card_quotient_mul_card_subgroup]
  have hdvd : lieOrder d'.val ∣ lieOrder d.val := by
    rw [← hcK, hk]; exact (Nat.dvd_mul_right _ _).mul_right _
  have hoX : orderOf (2 : ZMod u₁) = topOne d.val := by
    rw [ho1]
    cases hdv : d.val <;> rw [hdv] at hd <;> simp only [InB] at hd <;>
      simp only [ordOne, topOne, topIndex] <;> ring
  have h4 : ∀ q, d.val = .A 4 q → q.card ≠ 2 := by
    intro q hq; rw [hq] at hd; exact hd.elim
  obtain ⟨x7, x2, xy, y6, y6'⟩ := S_nums d.val (.inr hd) h4
  have hctx : Ctx d.val d'.val (Nat.card (Rbar G)) (Nat.card (solvableRadical G)) k := by
    refine ⟨hcK, hk, hkd, ?_, Nat.card_pos, fun h ↦ ?_, fun h ↦ ?_, fun w hw how hwR ↦ ?_⟩
    · have k1 := ord_dvd_val Nat.prime_two h1.1 (by omega) (hG.1 ▸ uS) c1 hn
      push_cast at k1
      rw [hoX] at k1
      exact Nat.le_of_dvd ((Nat.prime_two.dvd_iff_one_le_factorization Nat.card_pos.ne').1 hev) k1
    · rw [← hoX]
      exact tits_ord h1.1 (by omega) (by rw [← h, ← hsoc]; exact b1)
    · exact (iii_L10 hZ d.val d'.val (.inr hd) h4 d'.2 hc' h hdvd u₁ h1.1 hoX (hsoc ▸ b1)).1
    · by_cases ht' : d'.val = .tits
      · exfalso
        have hX12 : topOne d.val = 12 := by
          rw [← hoX]; exact tits_ord h1.1 (by omega) (by rw [← ht', ← hsoc]; exact b1)
        have hY7 : 7 ≤ topTwo d.val := by
          rcases y6 with h | h
          · exact absurd (how.trans h) (no_ord_six hw)
          · exact h
        have hw2 : w ≠ 2 := by
          rintro rfl
          rw [show (2 : ZMod 2) = 0 by decide, orderOf_zero] at how; omega
        rw [hk] at hwR
        rcases hw.dvd_mul.1 hwR with h | h
        · rw [ht'] at h
          have := tits_ord hw (by omega) h
          omega
        · have h5 := h.trans hkd
          rw [ht', tits_num.2] at h5
          exact hw2 ((Nat.prime_dvd_prime_iff_eq hw Nat.prime_two).1 h5)
      · obtain ⟨-, l2⟩ := iii_L10 hZ d.val d'.val (.inr hd) h4 d'.2 hc' ht' hdvd u₁ h1.1 hoX (hsoc ▸ b1)
        obtain ⟨l3, l4⟩ := l2 w hw how
        rw [hk] at hwR
        exact ⟨ht', l4 ((hw.dvd_mul.1 hwR).resolve_right fun h ↦ l3 (h.trans hkd))⟩
  have hRpos : 0 < Nat.card (Rbar G) := Nat.card_pos
  have hKpos : 0 < Nat.card (solvableRadical G) := Nat.card_pos
  have hbig := hctx.big d'.2 hc' hRpos
  have hv2 := hctx.v2 hv hch d'.2 hc'
  have hSeq : Nat.card d.Group = Nat.card (Rbar G) * Nat.card (solvableRadical G) := by rw [hcK, hO d]
  have hcnt : ∀ {w : ℕ}, w.Prime → ¬ w ∣ Nat.card (Rbar G) →
      Nat.card {x : d.Group // x ≠ 1 ∧ IsPiElt {w} x} ≤ Nat.card (solvableRadical G) :=
    fun hw hwR ↦ count_S hG hw hwR fun x hx ↦ hx.2
  cases hdv : d.val with
  | B n q =>
    rw [hdv] at hd hctx hv hv2 hbig hch y6'
    obtain ⟨hp, hn3, hx⟩ := hd
    have hq2 := card_two_le q
    have hf := q.exponent_pos
    have hfo : d.val.fieldOrder = q.card := by rw [hdv]; simp
    have hBD : IsBD d.val n := ⟨q, hp, .inl ⟨hdv, hn3⟩⟩
    by_cases h8 : n = 4 ∧ q.card = 2
    · obtain ⟨rfl, hq⟩ := h8
      have h7 := sp8_seven hq hctx d'.2 hc' hv
      have ho7 : orderOf (d.val.fieldOrder : ZMod 7) = 3 := by rw [hfo, hq]; exact_mod_cast ord_seven
      have hc := iii_count_BD hO hS d 4 hBD 7 (by norm_num)
        (((iii_adjacency_small hO hS d (.inr ⟨q, hdv, hq⟩)).2.2.2.1 ⟨q, .inr (.inr hdv)⟩).2.1)
        (by rw [ho7]; decide) (by rw [ho7]; decide)
      rw [ho7, hdv, show centOrder (.B 4 q) 3 = 42 by simp only [centOrder, hq]; decide +kernel, hSeq] at hc
      have hle := R_le rfl hKpos hc (hcnt (by norm_num) h7)
      have hX : topOne (.B 4 q) = 8 := by rw [(topOne_B 4 q).1, (exp_card hp).1.1 hq]
      have := hbig.1
      rw [hX] at this
      omega
    · obtain ⟨y, hyy, hoy⟩ := hy n q hdv h8
      obtain ⟨f1, f2, -, -⟩ := a4 y hyy
      have hyp : y.Prime := by obtain ⟨_, _, _, hyp, _⟩ := id hyy; exact hyp
      have hyo : orderOf (q.card : ZMod y) = 2 * n - 2 := by
        obtain ⟨n', q', h, -, -, h3⟩ := id hyy
        rw [hdv] at h; injection h with h h'; subst h; subst h'; exact h3
      have hoY : orderOf (2 : ZMod y) = topTwo (.B n q) := by rw [hoy, (topOne_B n q).2]; ring
      by_cases hyR : y ∣ Nat.card (Rbar G)
      · obtain ⟨t1, t2⟩ := hctx.hA2 y hyp hoY hyR
        have t3 := hctx.hA1 t1
        exact no_T_B hn3 d'.2 hc' t1 (cross_c hv d'.2 t3 t2) (cross_K hv d'.2 t3 hv2)
      · have hl : Nat.lcm 2 (2 * n - 2) = 2 * n - 2 := Nat.lcm_eq_right ⟨n - 1, by omega⟩
        have hc := iii_count_BD hO hS d n hBD y hyp f2 (by rw [hfo, hyo, hl]; omega)
          (by rw [hfo, hyo, hl]; omega)
        rw [hfo, hyo, hdv, (centOrder_values n q (by omega)).2.1, hSeq] at hc
        have hle := R_le rfl hKpos hc (hcnt hyp hyR)
        have h3 := hbig.1
        rw [(topOne_B n q).1, two_pow_card hp] at h3
        -- `(q^{n-1}+1) q (q²-1) < q^{2n}`
        have h5 : (q.card ^ (n - 1) + 1) * (q.card * (q.card ^ 2 - 1)) ≤ q.card ^ (2 * n) := by
          have e1 : q.card ^ (n - 1) + 1 ≤ 2 * q.card ^ (n - 1) := by
            have := Nat.one_le_pow (n - 1) q.card (by omega); omega
          calc _ ≤ (2 * q.card ^ (n - 1)) * (q.card * q.card ^ 2) :=
                Nat.mul_le_mul e1 (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
            _ ≤ (q.card * q.card ^ (n - 1)) * (q.card * q.card ^ 2) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hq2)
            _ = q.card ^ (n + 3) := by
                rw [← pow_succ', ← pow_succ', ← pow_add]; congr 1; omega
            _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
        omega
  | D n q =>
    rw [hdv] at hd hctx hv hv2 hbig hch y6' y6
    obtain ⟨hp, hn4, hev', hx⟩ := hd
    have hq2 := card_two_le q
    have hf := q.exponent_pos
    have hfo : d.val.fieldOrder = q.card := by rw [hdv]; simp
    have hb : ordBase d.val = q.card := by rw [hdv]; simp [ordBase]
    have hBD : IsBD d.val n := ⟨q, hp, .inr (.inl hdv)⟩
    obtain ⟨X1, Y1⟩ := topOne_D n q
    have hn46 : n = 4 ∨ 6 ≤ n := by obtain ⟨c, hc⟩ := hev'; omega
    have hf2 : n = 4 → 2 ≤ q.exponent := by
      intro h
      by_contra h3
      exact hx ⟨h, (exp_card hp).1.2 (by omega)⟩
    have hY6 : topTwo (.D n q) ≠ 6 := by
      rw [Y1]
      rcases hn46 with rfl | h
      · have := hf2 rfl; omega
      · intro h3
        have : 1 * 8 ≤ q.exponent * (2 * n - 4) := Nat.mul_le_mul hf (by omega)
        omega
    have hE : ¬ EvenSp d.val := by rintro ⟨m, q', h, -⟩; rw [hdv] at h; cases h
    obtain ⟨-, b2, c2⟩ := h u₂ (.inr ⟨h2, hE⟩)
    have ho2' : ordTwo d.val = n - 1 := by
      rw [hdv]; simp only [ordTwo, if_neg (Nat.not_odd_iff_even.2 hev')]
    have huq : orderOf (q.card : ZMod u₂) = n - 1 := by
      have := h2.2.2; rwa [hb, castQ, ho2'] at this
    have hfe : d.val.fieldExponent = q.exponent := by rw [hdv]; simp
    obtain ⟨w, hw, how⟩ := exists_ord_two hZ (m := topTwo (.D n q)) (by
      rw [Y1]
      have : 1 * 4 ≤ q.exponent * (2 * n - 4) := Nat.mul_le_mul hf (by omega)
      omega) hY6
    have hwq : orderOf (q.card : ZMod w) = 2 * n - 4 := by
      rw [card_eq_two_pow hp]
      exact orderOf_two_pow hf (by rw [how, Y1, mul_comm])
    by_cases hwR : w ∣ Nat.card (Rbar G)
    · obtain ⟨t1, t2⟩ := hctx.hA2 w hw how hwR
      have t3 := hctx.hA1 t1
      obtain ⟨n1, n2⟩ := u2_not (n := n) hp hn4 hev' h2.1 (a2 u₂ h2).1 huq
      have hin : lieOrder d'.val ∣ inndiagOrder d'.val := ⟨_, (diag_mul _ d'.2).symm⟩
      rw [hsoc] at b2
      have hc'p : ∀ q' : PrimePower, (d'.val = .A (n - 2) q' ∨ d'.val = .twistedD (n - 1) q' ∨
          d'.val = .twistedA 3 q') → q'.p = 2 := by
        rintro q' (h | h | h) <;> rw [h] at hc' <;> simpa using hc'
      rcases T_D hn4 hev' d'.2 hc' t1 (cross_c hv d'.2 t3 t2) (cross_K hv d'.2 t3 hv2) with
        ⟨q', hq'⟩ | ⟨q', hq'⟩ | ⟨q', rfl, hq'⟩
      · -- `T = PSL_{n-1}(q²)`
        have hp' := hc'p q' (.inl hq')
        rw [X1, hq'] at t3
        have he : q'.exponent = 2 * q.exponent := by
          simp only [topOne, topIndex, LieTypeIndex.fieldExponent] at t3
          have h5 : q'.exponent * (n - 1) = (2 * q.exponent) * (n - 1) := by
            calc q'.exponent * (n - 1) = q'.exponent * (n - 2 + 1) := by congr 1; omega
              _ = _ := t3
              _ = _ := by rw [show 2 * n - 2 = 2 * (n - 1) by omega]; ring
          exact Nat.eq_of_mul_eq_mul_right (by omega) h5
        have hcq : q'.card = q.card ^ 2 := by
          rw [card_eq_two_pow hp, card_eq_two_pow hp', he, ← pow_mul, mul_comm]
        set K := Nat.card (solvableRadical G) with hKd
        set D := diagNumber d'.val with hDd
        have hDq : D ∣ q.card ^ 2 - 1 := by
          rw [hDd, hq', ← hcq]; exact Nat.gcd_dvd_right _ _
        have hDn : D ∣ n - 1 := by
          rw [hDd, hq']
          have := Nat.gcd_dvd_left (n - 2 + 1) (q'.card - 1)
          have h5 : n - 2 + 1 = n - 1 := by omega
          exact this.trans h5.dvd
        have hq22 : 4 ≤ q.card ^ 2 := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ _ := Nat.pow_le_pow_left hq2 2
        have hD0 : 0 < D := Nat.pos_of_dvd_of_pos hDn (by omega)
        have hqn : q.card ^ 2 ≤ q.card ^ n := Nat.pow_le_pow_right (by omega) (by omega)
        set P := ∏ i ∈ Icc 2 (n - 1), (q.card ^ (2 * i) - 1) with hP
        have hP0 : 0 < P := prod_pos fun i hi ↦ by
          have := Nat.one_lt_pow (n := 2 * i) (by have := (mem_Icc.1 hi).1; omega) (show 1 < q.card by omega)
          omega
        -- `|K| k |T| D = |S| D`
        have e1 : lieOrder d.val = q.card ^ (n * (n - 1)) * (q.card ^ n - 1) * ((q.card ^ 2 - 1) * P) := by
          rw [hdv, (lieOrder_D hp (by omega)).1, omegaOrder, if_neg (by omega), if_pos trivial,
            ← mul_prod_Ioc_eq_prod_Icc (show 1 ≤ n - 1 by omega), mul_one]
          rfl
        have e2 : lieOrder d'.val * D = q.card ^ ((n - 2) * (n - 1)) * P := by
          rw [hDd, diag_mul _ d'.2, hq']
          simp only [inndiagOrder]
          rw [show n - 2 + 1 = n - 1 by omega, hcq, ← pow_mul,
            Nat.mul_div_cancel' (by
              have := (Nat.even_mul_succ_self (n - 2)).two_dvd
              rwa [show n - 2 + 1 = n - 1 by omega] at this)]
          congr 1
          exact prod_congr rfl fun i _ ↦ by rw [← pow_mul]
        have e3 : K * k = q.card ^ (2 * (n - 1)) * ((q.card ^ n - 1) * (q.card ^ 2 - 1) * D) := by
          have hpos : 0 < q.card ^ ((n - 2) * (n - 1)) * P := Nat.mul_pos (pow_pos (by omega) _) hP0
          refine Nat.eq_of_mul_eq_mul_left hpos ?_
          calc _ = (lieOrder d'.val * D) * (K * k) := by rw [e2]
            _ = (lieOrder d'.val * k * K) * D := by ring
            _ = lieOrder d.val * D := by rw [← hk, hcK]
            _ = q.card ^ ((n - 2) * (n - 1) + 2 * (n - 1)) * (q.card ^ n - 1) * ((q.card ^ 2 - 1) * P) * D := by
                rw [e1]; congr 4
                obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
                rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]; ring
            _ = _ := by rw [pow_add]; ring
        -- an odd prime divisor of `|K|`
        obtain ⟨z, hz, hz2, hzK⟩ : ∃ z, z.Prime ∧ z ≠ 2 ∧ z ∣ K := by
          by_contra hno
          push_neg at hno
          have hK2 : K = 2 ^ K.primeFactorsList.length := by
            refine Nat.eq_prime_pow_of_unique_prime_dvd hKpos.ne' fun {r} hr hrd ↦ ?_
            by_contra hr2
            exact hno r hr hr2 hrd
          have hodd : Nat.Coprime ((q.card ^ n - 1) * (q.card ^ 2 - 1) * D) K := by
            rw [hK2]
            refine Nat.Coprime.pow_right _ (Nat.coprime_two_right.2 ?_)
            have h2q := two_dvd_card hp
            have o1 := odd_m h2q (by omega) (show 1 ≤ n by omega)
            have o2 := odd_m h2q (by omega) (show 1 ≤ 2 by norm_num)
            have o3 : ¬ 2 ∣ D := fun h ↦ o2 (h.trans hDq)
            rw [← Nat.not_even_iff_odd, even_iff_two_dvd, Nat.prime_two.dvd_mul, Nat.prime_two.dvd_mul]
            tauto
          have h5 : (q.card ^ n - 1) * (q.card ^ 2 - 1) * D ∣ k :=
            hodd.dvd_of_dvd_mul_left ⟨q.card ^ (2 * (n - 1)), by rw [e3]; ring⟩
          have h6 := h5.trans hkd
          have h7 : lieOut d'.val = D * (4 * q.exponent) := by
            rw [lieOut, ← hDd, hq']
            simp only [fieldNumber, graphNumber]
            rw [if_neg (by omega), he]; ring
          rw [h7] at h6
          have h8 := Nat.le_of_dvd (Nat.mul_pos hD0 (by omega)) h6
          have h9 : (q.card ^ n - 1) * (q.card ^ 2 - 1) ≤ 4 * q.exponent := by
            refine Nat.le_of_mul_le_mul_left (c := D) ?_ hD0
            rw [mul_comm]; exact h8
          have h10 : 3 * (q.card ^ n - 1) ≤ (q.card ^ n - 1) * (q.card ^ 2 - 1) := by
            rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
          have h11 : q.card ^ 4 ≤ q.card ^ n := Nat.pow_le_pow_right (by omega) hn4
          have h12 : q.exponent < q.card := by
            rw [card_eq_two_pow hp]; exact Nat.lt_two_pow_self
          have h13 : q.card * 8 ≤ q.card ^ 4 := by
            have : 2 ^ 3 ≤ q.card ^ 3 := Nat.pow_le_pow_left hq2 3
            calc q.card * 8 ≤ q.card * q.card ^ 3 := Nat.mul_le_mul_left _ this
              _ = _ := by ring
          omega
        obtain ⟨m, hm1, hmK, hmGL⟩ := chief_GL hG b0 h1.1 h2.1 hz b1 (hsoc ▸ b2) c1 c2
          (a3 u₁ u₂ h1 h2).2.2 hzK
        haveI := Fact.mk hz
        -- the exponent of `z`
        have hzm : z ^ m ∣ (q.card ^ n - 1) * (q.card ^ 2 - 1) * D := by
          have h5 : z ^ m ∣ q.card ^ (2 * (n - 1)) * ((q.card ^ n - 1) * (q.card ^ 2 - 1) * D) := by
            rw [← e3]; exact hmK.mul_right _
          refine (Nat.Coprime.dvd_of_dvd_mul_left ?_ h5)
          rw [card_eq_two_pow hp, ← pow_mul]
          exact Nat.Coprime.pow _ _ ((Nat.coprime_primes hz Nat.prime_two).2 hz2)
        have hnum := num_PSL (n := n) (f := q.exponent) hn4 hf hf2 hz hz2 (D := D) (m := m)
          (by rw [← card_eq_two_pow hp]; exact hDq) (by rintro rfl; exact hDn)
          (by rw [← card_eq_two_pow hp]; exact hzm) hn46
        -- the 2-part of `GL_m(z)`
        have h6 : 2 ^ ((n - 1) * (n - 2) * q.exponent) ≤ rPart 2 (Nat.card (GL (Fin m) (ZMod z))) := by
          refine Nat.le_of_dvd (Nat.pos_of_ne_zero (pow_ne_zero _ two_ne_zero))
            (pow_dvd_rPart Nat.prime_two Nat.card_pos.ne' ?_)
          refine Dvd.dvd.trans ?_ ((Dvd.intro k hk.symm).trans hmGL)
          have h7 := rPart_char d'.val d'.2
          rw [hc', hq'] at h7
          have h8 : LieTypeIndex.fieldExponent (.A (n - 2) q') * lieN (.A (n - 2) q') =
              (n - 1) * (n - 2) * q.exponent := by
            simp only [LieTypeIndex.fieldExponent, lieN]
            rw [he, show n - 2 + 1 = n - 1 by omega]
            have h9 : 2 * ((n - 2) * (n - 1) / 2) = (n - 2) * (n - 1) := Nat.mul_div_cancel' (by
              have := (Nat.even_mul_succ_self (n - 2)).two_dvd
              rwa [show n - 2 + 1 = n - 1 by omega] at this)
            calc _ = q.exponent * (2 * ((n - 2) * (n - 1) / 2)) := by ring
              _ = _ := by rw [h9]; ring
          rw [← h8, ← h7, hq']
          exact rPart_dvd _ _
        have h7 := iii_L6 z m hz hz2 hm1
        have h8 : lg ((2 : ℝ) ^ ((n - 1) * (n - 2) * q.exponent)) ≤
            lg ((z : ℝ) ^ ((if z = 3 then 1.58 else 1.3) * m : ℝ)) :=
          lg_mono (by positivity) (le_trans (by exact_mod_cast h6) h7)
        rw [lg_two_pow, lg, Real.logb_rpow_eq_mul_logb_of_pos (by exact_mod_cast hz.pos)] at h8
        have h9 : (((n - 1) * (n - 2) * q.exponent : ℕ) : ℝ) = ((n : ℝ) - 1) * (n - 2) * q.exponent := by
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          push_cast; ring
        rw [h9] at h8
        rw [← mul_assoc] at hnum
        exact absurd hnum (not_lt.2 h8)
      · -- `Ω^-_{2n-2}(q)`
        have hp' := hc'p q' (.inr (.inl hq'))
        rw [X1, hq'] at t3
        have hqq : q' = q := by
          refine PP_ext (hp'.trans hp.symm) ?_
          simp only [topOne, topIndex, LieTypeIndex.fieldExponent] at t3
          rw [show 2 * (n - 1) = 2 * n - 2 by omega] at t3
          exact Nat.eq_of_mul_eq_mul_right (by omega) t3
        subst hqq
        exact n1 (hq' ▸ b2.trans hin)
      · -- `PSU_4(q)`
        have hp' := hc'p q' (.inr (.inr hq'))
        rw [X1, hq'] at t3
        have hqq : q' = q := by
          refine PP_ext (hp'.trans hp.symm) ?_
          change q'.exponent * 6 = _ at t3
          omega
        subst hqq
        exact (n2 rfl).1 (hq' ▸ b2.trans hin)
    · have hwS : w ∣ Nat.card d.Group := by
        rw [hO d, hdv]
        exact table_dvd' _ hv hch (by rintro ⟨⟩) hw (.inr rfl) how
      rcases hn46 with rfl | hn6
      · -- `n = 4`
        have hc := iii_count_D4 hO hS d q hdv hp w hw hwq
        have hNle : Nat.card {x : d.Group // orderOf x = w} ≤ Nat.card (solvableRadical G) :=
          count_S hG hw hwR fun x hx r hr hrd ↦ by
            rw [hx] at hrd; exact (Nat.prime_dvd_prime_iff_eq hr hw).1 hrd
        refine d4_small hp (hf2 rfl) hctx d'.2 hc' hRpos hw (by rw [how, Y1]) ?_ h2.1 (a2 u₂ h2).1
          (by simpa using huq) (by rw [ho2', hfe] at ho2; simpa using ho2) (hsoc ▸ b2)
        refine Nat.le_of_mul_le_mul_right ?_ hKpos
        rw [hSeq] at hc
        calc _ = Nat.card (Rbar G) * Nat.card (solvableRadical G) * (w - 1) := by ring
          _ ≤ _ := hc
          _ ≤ _ := Nat.mul_le_mul_left _ hNle
      · have hl : Nat.lcm 2 (2 * n - 4) = 2 * n - 4 := Nat.lcm_eq_right ⟨n - 2, by omega⟩
        have hc := iii_count_BD hO hS d n hBD w hw hwS (by rw [hfo, hwq, hl]; omega)
          (by rw [hfo, hwq, hl]; omega)
        have hcv : centOrder (.D n q) (2 * n - 4) =
            (q.card ^ (n - 2) + 1) * (q.card ^ 2 * (q.card ^ 2 + 1) * (q.card ^ 2 - 1)) := by
          have he : Even (2 * n - 4) := ⟨n - 2, by omega⟩
          simp only [centOrder, cycOrder]
          rw [hl, if_pos he, show (2 * n - 4) / 2 = n - 2 by omega, show n - (n - 2) = 2 by omega,
            omegaOrder, if_neg (by norm_num), if_neg (Nat.not_odd_iff_even.2 he)]
          simp
        rw [hfo, hwq, hdv, hcv, hSeq] at hc
        have hle := R_le rfl hKpos hc (hcnt hw hwR)
        have h3 := hbig.1
        rw [X1, two_pow_card hp] at h3
        -- `(q^{n-2}+1) q² (q⁴-1) ≤ q^{n+4}`
        have h5 : (q.card ^ (n - 2) + 1) * (q.card ^ 2 * (q.card ^ 2 + 1) * (q.card ^ 2 - 1)) ≤
            q.card ^ (2 * n - 2) := by
          have e0 := Nat.sq_sub_sq (q.card ^ 2) 1
          rw [one_pow, ← pow_mul] at e0
          have e1 : (q.card ^ (n - 2) + 1) * (q.card ^ 4 - 1) ≤ q.card ^ (n + 2) := by
            have a1 : q.card ^ 4 ≤ q.card ^ (n - 2) := Nat.pow_le_pow_right (by omega) (by omega)
            have a2 : 1 ≤ q.card ^ 4 := Nat.one_le_pow _ _ (by omega)
            have a3 : (q.card ^ (n - 2) + 1) * (q.card ^ 4 - 1) + (q.card ^ (n - 2) + 1) =
                q.card ^ (n + 2) + q.card ^ 4 := by
              calc _ = (q.card ^ (n - 2) + 1) * (q.card ^ 4 - 1 + 1) := by ring
                _ = q.card ^ (n - 2 + 4) + q.card ^ 4 := by rw [Nat.sub_add_cancel a2, pow_add]; ring
                _ = _ := by congr 2; omega
            omega
          calc _ = (q.card ^ (n - 2) + 1) * ((q.card ^ 2 + 1) * (q.card ^ 2 - 1)) * q.card ^ 2 := by ring
            _ = (q.card ^ (n - 2) + 1) * (q.card ^ 4 - 1) * q.card ^ 2 := by rw [← e0]
            _ ≤ q.card ^ (n + 2) * q.card ^ 2 := Nat.mul_le_mul_right _ e1
            _ = q.card ^ (n + 4) := by rw [← pow_add]
            _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
        omega
  | _ => rw [hdv] at hd; exact hd.elim

end Kourovka.Blueprint
