import KourovkaLean.TrackD.BSmall
import KourovkaLean.TrackD.PSLGrp

/-!
# TEXT B, section 4: `B_4_lie`, `B_4`

`B_4` is conditional on `III_centralizers_A` (proved in `TrackB/CentA.lean`).
-/

namespace Kourovka.Blueprint.TD

open Allowed Subgroup
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower SporadicName)

theorem oc_dvd {a b : ℕ} (h : a ∣ b) : oc a ∣ oc b := Nat.ordCompl_dvd_ordCompl_of_dvd h 2

theorem oc_mul_self (n : ℕ) : rPart 2 n * oc n = n := Nat.ordProj_mul_ordCompl_eq_self n 2

theorem two_pow_gt1 : ∀ q : ℕ, 13 ≤ q → 2 * (q + 1) ^ 3 < 2 ^ q := by
  intro q hq
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ q hq ih =>
    rw [pow_succ 2]
    have : (q + 1 + 1) ^ 3 ≤ 2 * (q + 1) ^ 3 := by nlinarith [sq_nonneg (q : ℤ)]
    omega

theorem two_pow_gt2 : ∀ q : ℕ, 11 ≤ q → 8 * (q + 1) ^ 2 < 2 ^ q := by
  intro q hq
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ q hq ih =>
    rw [pow_succ 2]
    have : (q + 1 + 1) ^ 2 ≤ 2 * (q + 1) ^ 2 := by nlinarith
    omega

theorem nine_pow (m : ℕ) (hm : 1 ≤ m) : 6 * m ^ 3 ≤ 9 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ 9]
    have : (m + 1) ^ 3 ≤ 9 * m ^ 3 := by
      have : (m + 1) ^ 3 ≤ (2 * m) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      rw [mul_pow] at this; omega
    omega

/-- `2^L ≤ 2^e` with a bound. -/
theorem pow_le_exp {L e : ℕ} (h : 2 ^ L ≤ 2 ^ e) : L ≤ e := (Nat.pow_le_pow_iff_right (by norm_num)).1 h

/-! The inequalities of (i), (ii), and of `r = 2` for large `q`, with `x = q`, `X = |T|_r = r^L`. -/

theorem ineq_i {x X L M : ℕ} (hx : 3 ≤ x) (hX : X ≤ x ^ 2 + x + 1) (h6 : 5 * L ≤ X)
    (h1 : x ^ 6 ≤ M) (h : M < X ^ 2 * L) : False := by
  have h7 : 5 * x ^ 6 < X ^ 3 := by
    calc 5 * x ^ 6 ≤ 5 * M := Nat.mul_le_mul_left _ h1
      _ < 5 * (X ^ 2 * L) := by omega
      _ = X ^ 2 * (5 * L) := by ring
      _ ≤ X ^ 2 * X := Nat.mul_le_mul_left _ h6
      _ = X ^ 3 := by ring
  have h8 : 9 * X ≤ 13 * x ^ 2 := by nlinarith
  have h10 := Nat.pow_le_pow_left h8 3
  rw [mul_pow, mul_pow, ← pow_mul] at h10
  norm_num at h10
  omega

theorem ineq_ii {x X L c : ℕ} (hx : 3 ≤ x) (hc0 : 0 < c) (hc : x ^ 2 + 1 ≤ 3 * c + x)
    (hX8 : 8 * X ≤ 3 * (x + 1) ^ 3) (h3 : 3 ^ L ≤ X) (h1 : x ^ 6 * c < X ^ 2 * L) : False := by
  have h2 : 9 * X ≤ 8 * x ^ 3 := by
    have h3 : (3 * (x + 1)) ^ 3 ≤ (4 * x) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    rw [mul_pow, mul_pow] at h3
    omega
  have h4 : (9 * X) ^ 2 ≤ (8 * x ^ 3) ^ 2 := Nat.pow_le_pow_left h2 2
  have h5 : c < L := by
    by_contra h6
    have h7 : x ^ 6 * (81 * c) < x ^ 6 * (64 * L) := by
      calc x ^ 6 * (81 * c) = 81 * (x ^ 6 * c) := by ring
        _ < 81 * (X ^ 2 * L) := by omega
        _ = (9 * X) ^ 2 * L := by ring
        _ ≤ (8 * x ^ 3) ^ 2 * L := Nat.mul_le_mul_right _ h4
        _ = _ := by ring
    have := Nat.lt_of_mul_lt_mul_left h7
    omega
  have h6 : 7 * x ^ 2 ≤ 27 * c := by nlinarith
  have h7 := Nat.pow_le_pow_left h6 3
  have hq6 : x ^ 6 = (x ^ 2) ^ 3 := by ring
  rw [mul_pow, mul_pow, ← hq6] at h7
  have h8 := nine_pow c hc0
  have h10 : 9 ^ (c + 1) ≤ X ^ 2 := by
    calc 9 ^ (c + 1) ≤ 9 ^ L := Nat.pow_le_pow_right (by norm_num) h5
      _ = (3 ^ L) ^ 2 := by rw [← pow_mul, mul_comm L 2, pow_mul]; norm_num
      _ ≤ _ := Nat.pow_le_pow_left h3 2
  rw [pow_succ] at h10
  have h11 : (9 * X) ^ 2 = 81 * X ^ 2 := by ring
  have h12 : (8 * x ^ 3) ^ 2 = 64 * x ^ 6 := by ring
  rw [h11, h12] at h4
  have h13 : 0 < c ^ 3 := pow_pos hc0 3
  omega

theorem ineq_two_a {x L c : ℕ} (hs : 13 ≤ x) (hc : 2 * c = x ^ 2 + 1) (h2 : 2 ^ L ≤ 2 * (x + 1) ^ 3)
    (h1 : x ^ 6 * c < (2 ^ L) ^ 2 * L) : False := by
  have h3 : L ≤ x - 1 := by
    by_contra h4
    have := Nat.pow_le_pow_right two_pos (by omega : x ≤ L)
    have := two_pow_gt1 _ hs
    omega
  have h4 : (2 ^ L) ^ 2 ≤ 4 * (x + 1) ^ 6 :=
    (Nat.pow_le_pow_left h2 2).trans (le_of_eq (by ring))
  have h5 : (13 * (x + 1)) ^ 6 ≤ (14 * x) ^ 6 := Nat.pow_le_pow_left (by omega) 6
  rw [mul_pow, mul_pow] at h5
  have h6 : x ^ 6 * (13 ^ 6 * (2 * c)) < x ^ 6 * (8 * 14 ^ 6 * (x - 1)) := by
    calc x ^ 6 * (13 ^ 6 * (2 * c)) = 13 ^ 6 * 2 * (x ^ 6 * c) := by ring
      _ < 13 ^ 6 * 2 * ((2 ^ L) ^ 2 * L) := Nat.mul_lt_mul_of_pos_left h1 (by norm_num)
      _ ≤ 13 ^ 6 * 2 * (4 * (x + 1) ^ 6 * (x - 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h4 h3)
      _ = 8 * (13 ^ 6 * (x + 1) ^ 6) * (x - 1) := by ring
      _ ≤ 8 * (14 ^ 6 * x ^ 6) * (x - 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h5)
      _ = _ := by ring
  rw [hc] at h6
  have h7 := Nat.lt_of_mul_lt_mul_left h6
  obtain ⟨t, rfl⟩ : ∃ t, x = 13 + t := ⟨x - 13, by omega⟩
  rw [show 13 + t - 1 = 12 + t by omega] at h7
  norm_num at h7
  nlinarith

theorem ineq_two_b {x L c : ℕ} (hs : 11 ≤ x) (hc : x ^ 2 + 1 ≤ 3 * c + x)
    (h2 : 2 ^ L ≤ 8 * (x + 1) ^ 2) (h1 : x ^ 6 * c < (2 ^ L) ^ 2 * L) : False := by
  have h3 : L ≤ x - 1 := by
    by_contra h4
    have := Nat.pow_le_pow_right two_pos (by omega : x ≤ L)
    have := two_pow_gt2 _ hs
    omega
  have h4 : (2 ^ L) ^ 2 ≤ 64 * (x + 1) ^ 4 :=
    (Nat.pow_le_pow_left h2 2).trans (le_of_eq (by ring))
  have h5 : (x + 1) ^ 4 ≤ 2 * x ^ 4 := by
    have h6 : (11 * (x + 1)) ^ 4 ≤ (12 * x) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    rw [mul_pow, mul_pow] at h6; norm_num at h6; omega
  have h6 : x ^ 4 * (x ^ 2 * c) < x ^ 4 * (128 * (x - 1)) := by
    calc _ = x ^ 6 * c := by ring
      _ < (2 ^ L) ^ 2 * L := h1
      _ ≤ 64 * (2 * x ^ 4) * (x - 1) := Nat.mul_le_mul (h4.trans (Nat.mul_le_mul_left _ h5)) h3
      _ = _ := by ring
  have h7 := Nat.lt_of_mul_lt_mul_left h6
  have h8 : 121 ≤ x ^ 2 := by nlinarith
  have h10 : 2 * x ≤ c := by nlinarith
  have h11 := Nat.mul_le_mul h8 h10
  omega

set_option maxHeartbeats 1600000 in
theorem b_4_lie : B_4_lie := by
  intro d d' hd hd' hch k hk hdiv hcon
  obtain ⟨q, hq, h⟩ := hd.typeA
  obtain ⟨hq3, ho, b0, b1, k7, k2, k4, k4o⟩ := data4 hq h
  obtain ⟨-, -, b2, -⟩ := ordBase_abs h
  obtain ⟨-, -, o3, -, -, -, -, hc, hr1, hr2⟩ := b_0 d hd
  obtain ⟨p2, podd⟩ := b_04 d hd
  have hst := h.standard le_rfl
  have hS0 := (order_pos d hst).ne'
  rw [b2] at hch podd
  rw [b1] at hcon podd
  set r := d'.characteristic with hrdef
  have hr : r.Prime := d'.characteristic_prime
  set L := d'.fieldExponent * lieN d' with hL
  obtain ⟨m, hm, hrm⟩ := order_form d' hd'
  rw [← hrdef, ← hL] at hm
  rw [← hrdef] at hrm
  have hX3 := lie_cube d' hd'
  rw [rPart_char d' hd', ← hrdef, ← hL, hm] at hX3
  have hX0 : 0 < r ^ L := pow_pos hr.pos _
  have hmX : m < (r ^ L) ^ 2 := by
    refine Nat.lt_of_mul_lt_mul_left (a := r ^ L) ?_
    calc _ < (r ^ L) ^ 3 := hX3
      _ = _ := by ring
  have hT0 := order_pos d' hd'
  have hk0 : 0 < k := Nat.pos_of_dvd_of_pos hk (lieOut_pos d')
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hm; omega
  -- the odd part of `k` is at most `L`
  have hok : oc k ≤ L := by
    have h1 : 0 < oc (lieOut d') := by
      refine Nat.pos_of_ne_zero fun h0 ↦ ?_
      have := oc_mul_self (lieOut d'); rw [h0, mul_zero] at this
      exact (lieOut_pos d').ne this
    exact (Nat.le_of_dvd h1 (oc_dvd hk)).trans (oc_out_le d' hd')
  have hok0 : 0 < oc k := by
    refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    have := oc_mul_self k; rw [h0, mul_zero] at this; omega
  have hXS : r ^ L ≤ rPart r (lieOrder d) := by
    have h1 : lieOrder d' ∣ lieOrder d := (dvd_mul_right _ _).trans hdiv
    have h2 := rPart_mono hr hS0 h1
    rwa [rPart_of_form hr hm hrm] at h2
  have hcUodd : cU d % 2 = 1 := by
    unfold cU; split_ifs
    · exact k4o
    · exact Nat.odd_iff.1 o3
  have hcU : q.card ^ 2 + 1 ≤ 3 * cU d + q.card ∧ cU d ≤ q.card ^ 2 + q.card + 1 := by
    obtain ⟨c1, c2⟩ := qc_bounds b0
    unfold cU; split_ifs
    · omega
    · exact ⟨c2, c1⟩
  have hM2 : Nat.Coprime (q.card ^ 6 * cU d) 2 := by
    refine Nat.Coprime.mul_left (Nat.Coprime.pow_left _ ?_) ?_ <;>
      rw [Nat.coprime_comm, Nat.coprime_two_left, Nat.odd_iff] <;> assumption
  have hcon1 : q.card ^ 6 * cU d ∣ r ^ L * (m * oc k) := by
    refine (hM2.pow_right (k.factorization 2)).dvd_of_dvd_mul_left ?_
    refine hcon.trans (dvd_of_eq ?_)
    rw [hm]; conv_lhs => rw [← oc_mul_self k]
    rw [rPart]; ring
  have hqr : Nat.Coprime (q.card ^ 6) (r ^ L) := by
    rw [q.card_def]
    exact Nat.Coprime.pow _ _ (Nat.Coprime.pow_left _ ((Nat.coprime_primes q.prime_p hr).2 (Ne.symm hch)))
  have hq0 : 0 < q.card ^ 6 := by positivity
  have hmk : m * oc k < (r ^ L) ^ 2 * L := Nat.mul_lt_mul_of_lt_of_le hmX hok (by omega)
  have h9 : 9 ≤ q.card ^ 2 := by nlinarith
  have hq6 : q.card ^ 6 = (q.card ^ 2) ^ 3 := by ring
  by_cases hrc : r ∣ cU d
  · -- (i)
    have h1 : q.card ^ 6 ≤ m * oc k := Nat.le_of_dvd (Nat.mul_pos hm0 hok0)
      (hqr.dvd_of_dvd_mul_left ((dvd_mul_right _ _).trans hcon1))
    have hr5 : IsU1 d r ∨ IsU2 d r := by
      unfold cU at hrc; split_ifs at hrc
      · exact .inl ((hc r hr).1.1 hrc)
      · exact .inr ((hc r hr).2.1 hrc)
    have h5 : 5 ≤ r := ((psl_primes d hd.inPSL).2.2 r hr5).1
    have hXq : r ^ L ≤ q.card ^ 2 + q.card + 1 := by
      refine hXS.trans ?_
      rcases hr5 with h6 | h6
      · rw [hr1 r h6]; exact (rPart_le (by omega)).trans (by omega)
      · rw [hr2 r h6]
        exact (rPart_le (show c3 d ≠ 0 from (by omega : qc (ordBase d) ≠ 0))).trans (qc_bounds b0).1
    have h6 : 5 * L ≤ r ^ L := by
      refine le_trans ?_ (Nat.pow_le_pow_left h5 L)
      have : ∀ L : ℕ, 5 * L ≤ 5 ^ L := fun L ↦ by
        induction L with
        | zero => norm_num
        | succ L ih =>
          rw [pow_succ]
          have := Nat.one_le_pow L 5 (by norm_num); omega
      exact this L
    exact ineq_i hq3 hXq h6 h1 hmk
  · -- `r` does not divide `c_u`
    have hco : Nat.Coprime (q.card ^ 6 * cU d) (r ^ L) :=
      hqr.mul_left (Nat.Coprime.pow_right _ (hr.coprime_iff_not_dvd.2 hrc).symm)
    have h1 : q.card ^ 6 * cU d < (r ^ L) ^ 2 * L :=
      (Nat.le_of_dvd (Nat.mul_pos hm0 hok0) (hco.dvd_of_dvd_mul_left hcon1)).trans_lt hmk
    by_cases hr2 : r = 2
    · -- (iii)
      rw [hr2] at hXS h1
      rw [p2] at hXS
      have cardS : ∀ x : ℕ × ℕ, x ∈ list5 → lieOrder d = x.1 → q.card ^ 6 * cU d = x.2 → L ≤ 10 →
          False := fun x hx e1 e2 e3 ↦ small5 hd' (hrdef ▸ hr2) (hL ▸ e3) hx
            ⟨e1 ▸ (dvd_mul_right _ _).trans hdiv, by
              rw [← e2]; exact hcon.trans (Nat.mul_dvd_mul_left _ hk)⟩
      split_ifs at hXS with hQ
      · -- `Q ≡ 1 mod 4`
        have hcU4 : 2 * cU d = q.card ^ 2 + 1 := by rw [cU, if_pos hQ]; exact k4
        rcases Nat.lt_or_ge q.card 13 with hs | hs
        · have hq' : q.card = 3 ∨ q.card = 5 ∨ q.card = 7 ∨ q.card = 9 ∨ q.card = 11 := by omega
          have hval : ∀ (a e : ℕ), (ordBase d - 1).natAbs = 2 ^ e * a → ¬ 2 ∣ a → L ≤ 3 * e + 1 := by
            intro a e h2 h3
            rw [rPart_of_form Nat.prime_two h2 h3] at hXS
            refine pow_le_exp (hXS.trans (le_of_eq ?_)); ring
          have mono : ∀ e, L ≤ e → (2 ^ L) ^ 2 * L ≤ (2 ^ e) ^ 2 * e := fun e he ↦
            Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.pow_le_pow_right two_pos he) 2) he
          rcases hq' with e | e | e | e | e
          · have hb : ordBase d = -3 := by omega
            have hL7 := hval 1 2 (by rw [hb]; norm_num) (by norm_num)
            refine cardS (3265920, 3 ^ 6 * 5) (by simp [list5]) ?_ ?_ (by omega)
            · rcases h with rfl | rfl
              · exfalso
                have h9 : ordBase (.A 3 q) = q.card := rfl
                omega
              · simp only [lieOrder, inndiagOrder, diagNumber, e]; decide +kernel
            · rw [e] at hcU4 ⊢; rw [show cU d = 5 by omega]
          · have hb : ordBase d = 5 := by omega
            have hL7 := mono 7 (hval 1 2 (by rw [hb]; norm_num) (by norm_num))
            rw [e] at h1 hcU4
            rw [show cU d = 13 by omega] at h1
            norm_num at h1 hL7; omega
          · have hb : ordBase d = -7 := by omega
            have hL7 := hval 1 3 (by rw [hb]; norm_num) (by norm_num)
            refine cardS (1165572172800, 7 ^ 6 * 25) (by simp [list5]) ?_ ?_ (by omega)
            · rcases h with rfl | rfl
              · exfalso
                have h9 : ordBase (.A 3 q) = q.card := rfl
                omega
              · simp only [lieOrder, inndiagOrder, diagNumber, e]; decide +kernel
            · rw [e] at hcU4 ⊢; rw [show cU d = 25 by omega]
          · have hb : ordBase d = 9 := by omega
            have hL7 := mono 10 (hval 1 3 (by rw [hb]; norm_num) (by norm_num))
            rw [e] at h1 hcU4
            rw [show cU d = 41 by omega] at h1
            norm_num at h1 hL7; omega
          · have hb : ordBase d = -11 := by omega
            have hL7 := mono 7 (hval 3 2 (by rw [hb]; norm_num) (by norm_num))
            rw [e] at h1 hcU4
            rw [show cU d = 61 by omega] at h1
            norm_num at h1 hL7; omega
        · have h2 : 2 ^ L ≤ 2 * (q.card + 1) ^ 3 := hXS.trans (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_left ((rPart_le (by omega)).trans (by omega)) 3))
          exact ineq_two_a hs hcU4 h2 h1
      · -- `Q ≡ 3 mod 4`
        have hcU3 : cU d = qc (ordBase d) := by rw [cU, if_neg hQ]; rfl
        rcases Nat.lt_or_ge q.card 11 with hs | hs
        · have hq' : q.card = 3 ∨ q.card = 5 ∨ q.card = 7 ∨ q.card = 9 := by omega
          have hval : ∀ (a e : ℕ), (ordBase d + 1).natAbs = 2 ^ e * a → ¬ 2 ∣ a → L ≤ 2 * e + 3 := by
            intro a e h2 h3
            rw [rPart_of_form Nat.prime_two h2 h3] at hXS
            refine pow_le_exp (hXS.trans (le_of_eq ?_)); ring
          have mono : ∀ e, L ≤ e → (2 ^ L) ^ 2 * L ≤ (2 ^ e) ^ 2 * e := fun e he ↦
            Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.pow_le_pow_right two_pos he) 2) he
          have ho1 : ordBase d % 4 = 3 := by omega
          rcases hq' with e | e | e | e
          · have hb : ordBase d = 3 := by omega
            have hL7 := hval 1 2 (by rw [hb]; norm_num) (by norm_num)
            refine cardS (6065280, 3 ^ 6 * 13) (by simp [list5]) ?_ ?_ (by omega)
            · rcases h with rfl | rfl
              · simp only [lieOrder, inndiagOrder, diagNumber, e]; decide +kernel
              · exfalso
                have h9 : ordBase (.twistedA 3 q) = -q.card := rfl
                omega
            · rw [hcU3, hb, e]; decide +kernel
          · have hb : ordBase d = -5 := by omega
            have hL7 := hval 1 2 (by rw [hb]; norm_num) (by norm_num)
            refine cardS (14742000000, 5 ^ 6 * 7) (by simp [list5]) ?_ ?_ (by omega)
            · rcases h with rfl | rfl
              · exfalso
                have h9 : ordBase (.A 3 q) = q.card := rfl
                omega
              · simp only [lieOrder, inndiagOrder, diagNumber, e]; decide +kernel
            · rw [hcU3, hb, e]; decide +kernel
          · have hb : ordBase d = 7 := by omega
            have hL7 := hval 1 3 (by rw [hb]; norm_num) (by norm_num)
            refine cardS (2317591180800, 7 ^ 6 * 19) (by simp [list5]) ?_ ?_ (by omega)
            · rcases h with rfl | rfl
              · simp only [lieOrder, inndiagOrder, diagNumber, e]; decide +kernel
              · exfalso
                have h9 : ordBase (.twistedA 3 q) = -q.card := rfl
                omega
            · rw [hcU3, hb, e]; decide +kernel
          · have hb : ordBase d = -9 := by omega
            have hL7 := mono 9 (hval 1 3 (by rw [hb]; norm_num) (by norm_num))
            rw [e, hcU3, hb, show qc (-9) = 73 by decide +kernel] at h1
            norm_num at h1 hL7; omega
        · have h2 : 2 ^ L ≤ 8 * (q.card + 1) ^ 2 := hXS.trans (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_left ((rPart_le (by omega)).trans (by omega)) 2))
          exact ineq_two_b hs hcU.1 h2 h1
    · -- (ii)
      exact ineq_ii hq3 (by omega) hcU.1
        ((Nat.mul_le_mul_left 8 hXS).trans (podd r hr hr2 hch))
        (Nat.pow_le_pow_left (by have := hr.two_le; omega) L) h1

/-- `|G/K|` is divisible by `q^6 c_u`. -/
theorem dvd_card_Rbar (hA : III_centralizers_A) (hO : Ext_Orders) {d : ValidLieTypeIndex}
    (hd : In4 d.val) {G : Type} [Group G] (hG : InOmega G d.Group) :
    d.val.fieldOrder ^ 6 * cU d.val ∣ Nat.card (Rbar G) ∧
      (∀ u : ℕ, u.Prime → u ∣ cU d.val → IsU1 d.val u ∨ IsU2 d.val u) ∧
      ∀ u : ℕ, u.Prime → u ∣ cU d.val → u ∣ Nat.card (Rbar G) := by
  haveI := finite_lie hO d
  haveI := hG.finite
  obtain ⟨q, hq, h⟩ := hd.typeA
  obtain ⟨hq3, ho, b0, b1, k7, k2, k4, k4o⟩ := data4 hq h
  obtain ⟨-, -, b2, -⟩ := ordBase_abs h
  obtain ⟨-, -, -, h1c, h1c', -, -, hc, hr1, hr2⟩ := b_0 d.val hd
  have hS0 := order_pos d.val d.2.1
  have hU : ∀ u : ℕ, u.Prime → u ∣ cU d.val → IsU1 d.val u ∨ IsU2 d.val u := by
    intro u hu h1
    unfold cU at h1; split_ifs at h1
    · exact .inl ((hc u hu).1.1 h1)
    · exact .inr ((hc u hu).2.1 h1)
  have hcG : Nat.card (Rbar G) * Nat.card (solvableRadical G) = lieOrder d.val := by
    rw [card_Rbar, hG.1, hO d]
  have hpK := psl_31 hA hO d hd.inPSL G hG
  have huK := psl_32 hA hO d hd.inPSL G hG
  rw [b2] at hpK
  have hcU0 : cU d.val ≠ 0 := by unfold cU; split_ifs <;> omega
  -- `c_u ∣ |S|`
  have h2 : cU d.val ∣ lieOrder d.val := by
    refine (Nat.factorization_le_iff_dvd hcU0 hS0.ne').1 fun u ↦ ?_
    by_cases hu : u.Prime ∧ u ∣ cU d.val
    · have h3 : rPart u (lieOrder d.val) = rPart u (cU d.val) := by
        obtain ⟨hu, h1⟩ := hu
        unfold cU at h1 ⊢; split_ifs at h1 ⊢
        · exact hr1 u ((hc u hu).1.1 h1)
        · exact hr2 u ((hc u hu).2.1 h1)
      exact (Nat.pow_right_injective hu.1.two_le h3).ge
    · rw [Nat.factorization_eq_zero_iff _ _ |>.2 (by tauto)]; exact Nat.zero_le _
  have h3 : cU d.val ∣ Nat.card (Rbar G) := by
    refine Nat.Coprime.dvd_of_dvd_mul_right ?_ (hcG ▸ h2)
    exact Nat.coprime_of_dvd fun u hu h4 h5 ↦ huK u (hU u hu h4) h5
  have h4 : q.card ^ 6 ∣ Nat.card (Rbar G) := by
    have hco : Nat.Coprime (q.card ^ 6) (Nat.card (solvableRadical G)) := by
      rw [q.card_def]
      exact Nat.Coprime.pow_left _ (Nat.Coprime.pow_left _ (q.prime_p.coprime_iff_not_dvd.2 hpK))
    refine hco.dvd_of_dvd_mul_right ?_
    obtain ⟨m, hm, -⟩ := card_form hO h hG
    rw [card_Rbar, hm, q.card_def, ← pow_mul]
    exact dvd_mul_right _ _
  rw [b1]
  refine ⟨Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ h4 h3, hU, fun u _ hu ↦ hu.trans h3⟩
  rw [q.card_def]
  refine Nat.Coprime.pow_left _ (Nat.Coprime.pow_left _ (q.prime_p.coprime_iff_not_dvd.2 fun h5 ↦ ?_))
  exact ((psl_primes d.val hd.inPSL).2.2 _ (hU _ q.prime_p h5)).2.2.1 b2.symm

theorem b_4 (hA : III_centralizers_A) : B_4 := by
  intro hC hO hS hOut hFT hCA d hd G _ hG
  haveI := finite_lie hO d
  haveI := hG.finite
  obtain ⟨-, hAS, -⟩ := psl_41 hA hO hFT hCA d hd.inPSL G hG
  obtain ⟨hdv, -, -⟩ := dvd_card_Rbar hA hO hd hG
  obtain ⟨q, hq, h⟩ := hd.typeA
  obtain ⟨hq3, ho, b0, b1, -⟩ := data4 hq h
  have hT := nonabSimple_soc hAS
  haveI := hT.1
  haveI := hT.2.1
  have hcG : Nat.card (Rbar G) ∣ lieOrder d.val := by
    rw [← hO d, ← hG.1]; exact ⟨_, (card_Rbar G).symm⟩
  have hTS : Nat.card (Soc G) ∣ lieOrder d.val := (card_subgroup_dvd_card _).trans hcG
  have hq2 : Nat.Coprime (d.val.fieldOrder ^ 6) 2 := by
    rw [b1]; refine Nat.Coprime.pow_left _ ?_
    rw [Nat.coprime_comm, Nat.coprime_two_left, Nat.odd_iff]; exact ho
  have hlie : ∀ d' : ValidLieTypeIndex, Nonempty (Soc G ≃* d'.Group) →
      d'.val.characteristic = d.val.characteristic := by
    rintro d' ⟨e⟩
    by_contra hne
    obtain ⟨k, h1, h2⟩ := index_lie hO hS hOut d' e
    exact b_4_lie d.val d'.val hd d'.2.1 hne k h2 (h1 ▸ hcG) (h1 ▸ hdv)
  refine ⟨?_, hlie⟩
  rcases hC (Soc G) with ⟨hcy, -⟩ | ⟨m, hm5, ⟨e⟩⟩ | h' | ⟨s, hs⟩
  · obtain ⟨-, -, a, b, hab⟩ := hT
    exact absurd ((IsCyclic.commGroup (α := Soc G)).mul_comm a b) hab
  · exfalso
    have hN : NonabSimple (alternatingGroup (Fin m)) := by
      refine ⟨inferInstance, isSimpleGroup_congr e.symm hT.2.1, ?_⟩
      obtain ⟨-, -, x, y, hxy⟩ := hT
      exact ⟨e x, e y, fun h ↦ hxy (e.injective (by rw [map_mul, map_mul, h]))⟩
    obtain ⟨k, h2, h3⟩ := index_gen hN e
    rw [hOut.2 m hm5] at h3
    have hcA : Nat.card (alternatingGroup (Fin m)) = m.factorial / 2 := card_Alt m (by omega)
    refine b_4_alt d.val hd m hm5 ?_ ?_
    · have h4 : k ∣ 2 ^ 2 := by split_ifs at h3 <;> [exact h3; exact h3.trans (by norm_num)]
      have h5 : d.val.fieldOrder ^ 6 ∣ m.factorial / 2 * k := by
        rw [← hcA, ← h2]; exact (dvd_mul_right _ _).trans hdv
      have h6 : d.val.fieldOrder ^ 6 ∣ m.factorial / 2 :=
        (hq2.pow_right 2).dvd_of_dvd_mul_right (h5.trans (Nat.mul_dvd_mul_left _ h4))
      exact h6.trans (Nat.div_dvd_of_dvd (Nat.dvd_factorial two_pos (by omega)))
    · rw [← hcA, ← Nat.card_congr e.toEquiv]; exact hTS
  · exact h'
  · exfalso
    obtain ⟨k, h2, h3⟩ := index_gen hT (MulEquiv.refl _)
    rw [hs.2.1] at h3
    refine b_4_spor d.val hd s ?_ (hs.1 ▸ hTS)
    have h4 : k ∣ 2 := h3.trans (by cases s <;> decide)
    rw [← hs.1]
    refine hq2.dvd_of_dvd_mul_right ?_
    refine Dvd.dvd.trans ?_ (Nat.mul_dvd_mul_left _ h4)
    rw [← h2]; exact (dvd_mul_right _ _).trans hdv

end Kourovka.Blueprint.TD
