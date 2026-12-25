import KourovkaLean.TrackA.AltIsolated

/-!
# Vol. II, Part II, section II.3: n = 5, 6, 7, 8, 11, 12, and the radical for n = 9
-/

namespace Kourovka.Blueprint

open Allowed Subgroup TauCeti

set_option maxRecDepth 100000

/-- Two primes are not adjacent in `A_n`, by 1.2. -/
def Nadj (n a b : ℕ) : Prop := a ∈ PSet n ∧ b ≠ a ∧ (if b = 2 then n < a + 4 else n < a + b)

instance (n a b : ℕ) : Decidable (Nadj n a b) := by unfold Nadj; infer_instance

theorem Nadj.not_exists {n a b : ℕ} (hn : 5 ≤ n) (hb : b.Prime) (h : Nadj n a b) {G : Type} [Group G]
    (hG : Item4.InCl G (Alt n)) : ¬ ∃ x : G, orderOf x = a * b := by
  rintro ⟨x, hx⟩
  obtain ⟨y, hy⟩ := InCl.exists_order hG x dvd_rfl
  obtain ⟨h1, h2, h3⟩ := h
  have h12 := alt_1_2 n a hn h1
  split_ifs at h3 with hb2
  · subst hb2
    have := h12.2.2.2.1.1 ⟨y, hy.trans hx⟩
    omega
  · have := (h12.2.2.1 b hb hb2 h2).1 ⟨y, hy.trans hx⟩
    omega

theorem PSet.isolated {n p : ℕ} (hn : 5 ≤ n) (hp : p ∈ PSet n) (h : n ≤ p + 2) {G : Type} [Group G]
    (hG : Item4.InCl G (Alt n)) : Isolated G p :=
  InCl.isolated hG ((alt_1_2 n p hn hp).2.2.2.2.2 h)

/-- An element of a group of order `r^k` that commutes with an element of order `p ≠ r` is trivial
or gives an element of order `p r`. -/
theorem exists_order_of_commute {G : Type*} [Group G] [Finite G] {p r k : ℕ} (hp : p.Prime)
    (hr : r.Prime) (hpr : p ≠ r) {V : Subgroup G} (hV : Nat.card V = r ^ k) {y v : G}
    (hy : orderOf y = p) (hv : v ∈ V) (hv1 : v ≠ 1) (hc : y * v = v * y) :
    ∃ x : G, orderOf x = p * r := by
  have h1 : orderOf v ∣ r ^ k := by
    have := orderOf_dvd_natCard (⟨v, hv⟩ : V)
    rwa [Subgroup.orderOf_mk, hV] at this
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hr).1 h1
  have hj0 : j ≠ 0 := by
    rintro rfl; exact hv1 (orderOf_eq_one_iff.1 (by simpa using hj))
  have hrd : r ∣ orderOf v := hj ▸ dvd_pow_self r hj0
  exact ⟨y * v ^ (orderOf v / r), orderOf_mul_primes hp hr hpr hy
    (orderOf_pow_orderOf_div (orderOf_pos v).ne' hrd) ((show Commute y v from hc).pow_right _).eq⟩

/-- `r^k ≡ 1 mod p` for a normal subgroup of order `r^k` and a prime `p` not adjacent to `r`. -/
theorem pow_mod_of_nonadjacent {G : Type*} [Group G] [Finite G] {p r k : ℕ} (hp : p.Prime)
    (hr : r.Prime) (hpr : p ≠ r) {V : Subgroup G} (hVn : V.Normal) (hV : Nat.card V = r ^ k)
    (hd : p ∣ Nat.card G) (hna : ¬ ∃ x : G, orderOf x = p * r) : r ^ k % p = 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := G) p hd
  have := card_modEq_one V hp y hy fun v hv hc ↦ by
    by_contra hv1
    exact hna (exists_order_of_commute hp hr hpr hV hy hv hv1 hc)
  rw [hV] at this
  have h1 : r ^ k % p = 1 % p := this
  rw [h1, Nat.mod_eq_of_lt hp.one_lt]

/-- An element of order `q` centralizes a normal subgroup of order `r^k` if no smaller power of `r`
is congruent to `r^k` modulo `q`. -/
theorem commute_of_count {G : Type*} [Group G] [Finite G] {q r k : ℕ} (hq : q.Prime) (hr : r.Prime)
    {V : Subgroup G} [V.Normal] (hV : Nat.card V = r ^ k) {y : G} (hy : orderOf y = q)
    (h : ∀ j ≤ k, r ^ j % q = r ^ k % q → j = k) : ∀ v ∈ V, y * v = v * y := by
  haveI : Fact q.Prime := ⟨hq⟩
  letI : MulAction (zpowers y) V :=
    MulAction.compHom V ((MulAut.conjNormal : G →* MulAut V).comp (zpowers y).subtype)
  have hp : IsPGroup q (zpowers y) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hy, pow_one])
  have h1 := hp.card_modEq_card_fixedPoints V
  let F : Subgroup V := (centralizer {y}).subgroupOf V
  have h2 : Nat.card (MulAction.fixedPoints (zpowers y) V) = Nat.card F := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun v ↦ ?_)
    rw [mem_subgroupOf, mem_centralizer_singleton_iff]
    constructor
    · intro hv
      have h3 := congrArg (Subtype.val : V → G) (hv ⟨y, mem_zpowers y⟩)
      have h4 : y * v * y⁻¹ = v := h3
      exact (mul_inv_eq_iff_eq_mul.1 h4).symm
    · intro hv g
      obtain ⟨g, i, rfl⟩ := g
      have h5 : Commute (y ^ i) (v : G) := Commute.zpow_left (show Commute y (v : G) from Eq.symm hv) i
      apply Subtype.ext
      change y ^ i * v * (y ^ i)⁻¹ = v
      rw [h5.eq, mul_inv_cancel_right]
  obtain ⟨j, hj, hj'⟩ := (Nat.dvd_prime_pow hr).1 (hV ▸ card_subgroup_dvd_card F)
  rw [h2, hj', hV] at h1
  have hjk := h j hj h1.symm
  have hF : F = ⊤ := eq_top_of_card_eq _ (by rw [hj', hjk, hV])
  intro v hv
  have : (⟨v, hv⟩ : V) ∈ F := hF ▸ mem_top _
  exact (mem_centralizer_singleton_iff.1 (mem_subgroupOf.1 this)).symm

/-- For every prime power `r^k > 1` dividing `n!/2`: `(r, k)` is an exception, or some prime `p` not
adjacent to `r` has `r^k ≢ 1 mod p`. -/
def radCheck (n : ℕ) (E : ℕ → ℕ → Bool) : Bool :=
  (List.range (n + 1)).all fun r ↦ (List.range n).all fun k ↦
    !decide r.Prime || decide (k = 0) || !decide (r ^ k ∣ n.factorial / 2) || E r k ||
      (List.range (n + 1)).any fun p ↦ decide p.Prime && decide (r ^ k % p ≠ 1) &&
        (decide (Nadj n p r) || decide (Nadj n r p))

theorem radCheck_spec {n : ℕ} {E : ℕ → ℕ → Bool} (h : radCheck n E = true) {r k : ℕ}
    (hr : r ≤ n) (hk : k < n) (hrp : r.Prime) (hk0 : k ≠ 0) (hd : r ^ k ∣ n.factorial / 2) :
    E r k = true ∨ ∃ p ≤ n, p.Prime ∧ r ^ k % p ≠ 1 ∧ (Nadj n p r ∨ Nadj n r p) := by
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 h r (List.mem_range.2 (by omega))) k
    (List.mem_range.2 hk)
  simp only [hrp, hk0, hd, decide_true, decide_false, Bool.not_true, Bool.false_or,
    Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_range] at h1
  rcases h1 with h1 | ⟨p, hp, ⟨h2, h3⟩, h4⟩
  · exact .inl h1
  · exact .inr ⟨p, by omega, h2, h3, h4⟩

/-- The radical is trivial, or it contains a normal abelian subgroup of an exceptional order. -/
theorem radical_cases {n : ℕ} (hn : 5 ≤ n) (E : ℕ → ℕ → Bool) (h : radCheck n E = true)
    {G : Type} [Group G] (hG : Item4.InCl G (Alt n)) : solvableRadical G = ⊥ ∨
      ∃ (r k : ℕ) (V : Subgroup G), E r k = true ∧ r.Prime ∧ k ≠ 0 ∧ V.Normal ∧
        V ≤ solvableRadical G ∧ Nat.card V = r ^ k := by
  haveI := InCl.finite hG
  by_cases hK : solvableRadical G = ⊥
  · exact .inl hK
  right
  obtain ⟨hKn, hKs, -⟩ := solvableRadicalSpec G
  haveI := hKn
  obtain ⟨r, V, hr, hVn, hV1, hVK, hVp, -⟩ := exists_normal_pGroup_le _ hKs hK
  obtain ⟨k, hk⟩ := (haveI : Fact r.Prime := ⟨hr⟩; IsPGroup.iff_card.1 hVp)
  have hk0 : k ≠ 0 := by
    rintro rfl; exact hV1 (Subgroup.card_eq_one.1 (by simpa using hk))
  have hcG : Nat.card G = n.factorial / 2 := by rw [hG.1, card_Alt n (by omega)]
  have hd : r ^ k ∣ n.factorial / 2 := by rw [← hk, ← hcG]; exact card_subgroup_dvd_card V
  have hd2 : r ^ k ∣ n.factorial :=
    hd.trans (Nat.div_dvd_of_dvd (Nat.dvd_factorial two_pos (by omega)))
  have hrn : r ≤ n := (hr.dvd_factorial).1 ((dvd_pow_self r hk0).trans hd2)
  have hkn : k < n := by
    haveI : Fact r.Prime := ⟨hr⟩
    have h1 := (alt_val n (by omega)).1 r hr
    have h2 : k ≤ padicValNat r n.factorial := by
      rw [Nat.padicValNat_def]
      exact (multiplicity_dvd_iff_le n.factorial_ne_zero).1 hd2
    have h3 : 1 * padicValNat r n.factorial ≤ (r - 1) * padicValNat r n.factorial :=
      Nat.mul_le_mul_right _ (by have := hr.two_le; omega)
    omega
  rcases radCheck_spec h hrn hkn hr hk0 hd with hE | ⟨p, hpn, hp, hmod, hna⟩
  · exact ⟨r, k, V, hE, hr, hk0, hVn, hVK, hk⟩
  · exfalso
    have hpr : p ≠ r := by
      rcases hna with h | h
      · exact h.2.1.symm
      · exact h.2.1
    refine hmod (pow_mod_of_nonadjacent hp hr hpr hVn hk ?_ ?_)
    · have h1 : p ∣ n.factorial := Nat.dvd_factorial hp.pos (by omega)
      rw [← card_eq_of_InCl_Alt hn hG] at h1
      rcases hp.dvd_mul.1 h1 with h2 | h2
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h2
        rw [hcG]
        have h4 : (2 : ℕ) ^ 3 ∣ n.factorial :=
          (by decide : 2 ^ 3 ∣ Nat.factorial 4).trans (Nat.factorial_dvd_factorial (by omega))
        obtain ⟨m, hm⟩ := h4
        exact ⟨2 * m, by omega⟩
      · exact h2
    · rcases hna with h | h
      · exact h.not_exists hn hr hG
      · rw [mul_comm]; exact h.not_exists hn hp hG

theorem smallRad_of {n : ℕ} (hn : 5 ≤ n) (h : radCheck n (fun _ _ ↦ false) = true) :
    SmallRad n := by
  intro G _ hG
  rcases radical_cases hn _ h hG with h | ⟨_, _, _, h, _⟩
  · exact h
  · exact absurd h (by simp)

/-- An exceptional `V` centralized by an element of order `q ∈ P` is impossible. -/
theorem no_exceptional (hT : Ext_Thompson) {n p q r k : ℕ} (hn : 5 ≤ n) (hp : p ∈ PSet n)
    (hpn : n ≤ p + 2) (hq : q ∈ PSet n) (hcard : 2 ≤ (PSet n).card) (hr : r.Prime) (hpr : p ≠ r)
    (h : ∀ j ≤ k, r ^ j % q = r ^ k % q → j = k) (hk : k ≠ 0) {G : Type} [Group G]
    (hG : Item4.InCl G (Alt n)) {V : Subgroup G} (hVn : V.Normal) (hV : Nat.card V = r ^ k) :
    False := by
  haveI := InCl.finite hG
  haveI := hVn
  have hq' := (mem_PSet.1 hq).1
  have hp' := (mem_PSet.1 hp).1
  haveI : Fact q.Prime := ⟨hq'⟩
  haveI : Fact p.Prime := ⟨hp'⟩
  have hdp := PSet.dvd_card hn hp hG
  have hiso := PSet.isolated hn hp hpn hG
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := G) q (PSet.dvd_card hn hq hG).1
  have hc := commute_of_count hq' hr hV hy h
  let C := centralizer (V : Set G)
  have hyC : y ∈ C := mem_centralizer_iff.2 fun v hv ↦ (hc v hv).symm
  have hqC : q ∣ Nat.card C := by
    have := orderOf_dvd_natCard (⟨y, hyC⟩ : C)
    rwa [Subgroup.orderOf_mk, hy] at this
  have hpC : ¬ p ∣ Nat.card C := by
    intro hd
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := C) p hd
    have hV1 : V ≠ ⊥ := by
      rintro rfl
      rw [card_bot] at hV
      exact (one_lt_pow₀ hr.one_lt hk).ne hV
    obtain ⟨v, hv, hv1⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hV1 |>.elim
      fun a ha ↦ (⟨a.1, a.2, fun e ↦ ha (Subtype.ext e)⟩ : ∃ v ∈ V, v ≠ 1)
    exact hiso r hr hpr.symm (exists_order_of_commute hp' hr hpr hV
      (by rw [Subgroup.orderOf_coe, hz]) hv hv1 (mem_centralizer_iff.1 z.2 v hv).symm)
  have hCn : C.Normal := inferInstance
  haveI := hiso.isNilpotent hT hp' hdp.1 hdp.2 C hCn hpC
  have hCK : C ≤ solvableRadical G := (solvableRadicalSpec G).2.2 C hCn inferInstance
  exact alt_1_4 n hn hcard G hG q hq (hqC.trans (card_dvd_of_le hCK))

/-- `|N_G(P₀)| = p e`, where `e` is found from (*) and Sylow's congruence. -/
theorem smallNorm_of {n p e : ℕ} (hn : 5 ≤ n) (hp : p ∈ PSet n) (hpn : n ≤ p + 2)
    (h : ∀ e' < p, 2 * e' ≤ (p - 1) * (n - p).factorial → p * e' ∣ n.factorial / 2 →
      n.factorial / 2 / (p * e') % p = 1 → e' = e) : SmallNorm n p e := by
  intro G _ hG P
  haveI := InCl.finite hG
  have hp' := (mem_PSet.1 hp).1
  haveI : Fact p.Prime := ⟨hp'⟩
  obtain ⟨hP, -, hle⟩ := (alt_1_3 n p hn hp).2 G hG P
  have hiso := PSet.isolated hn hp hpn hG
  obtain ⟨e', he', hN'⟩ := card_normalizer_of_centralizer hp' (P : Subgroup G) hP
    (hiso.centralizer_eq hp' P hP)
  have hN : Nat.card (normalizer (P : Set G)) = p * e' := hN'
  have hcG : Nat.card G = n.factorial / 2 := by rw [hG.1, card_Alt n (by omega)]
  have hmul := (normalizer (P : Set G)).card_mul_index
  rw [hN, hcG] at hmul
  have hpos : 0 < p * e' := hN ▸ Nat.card_pos
  have hs : (normalizer (P : Set G)).index % p = 1 := by
    rw [← P.card_eq_index_normalizer]
    have h1 : Nat.card (Sylow p G) % p = 1 % p := card_sylow_modEq_one p G
    rw [h1, Nat.mod_eq_of_lt hp'.one_lt]
  have : e' = e := by
    refine h e' ?_ ?_ ⟨_, hmul.symm⟩ ?_
    · have := Nat.le_of_dvd (by have := hp'.two_le; omega) he'
      have := hp'.two_le
      omega
    · rw [hN] at hle
      refine Nat.le_of_mul_le_mul_left ?_ hp'.pos
      calc p * (2 * e') = 2 * (p * e') := by ring
        _ ≤ _ := hle
        _ = _ := by ring
    · rw [← hmul, Nat.mul_div_cancel_left _ hpos, hs]
  rw [hN, this]

/-- The end of the argument: Lemma 3.1 with `K = 1`. -/
theorem index_socle (hT : Ext_Thompson) {n p e : ℕ} (hn : 5 ≤ n) (hp : p ∈ PSet n)
    (hpn : n ≤ p + 2) (hN : SmallNorm n p e) (hK : SmallRad n) {G : Type} [Group G]
    (hG : Item4.InCl G (Alt n)) : NonabSimple (socle G) ∧ ∃ e', 1 < e' ∧ e' ∣ e ∧
      (socle G).index = e / e' := by
  haveI := InCl.finite hG
  have hp' := (mem_PSet.1 hp).1
  haveI : Fact p.Prime := ⟨hp'⟩
  have hd := PSet.dvd_card hn hp hG
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  obtain ⟨-, -, e₁, -, he, hs⟩ := alt_3_1 hT G p hp' hd.1 hd.2 (PSet.isolated hn hp hpn hG) P
  obtain ⟨hsi, -, -, e', h1e, hd, -, hi⟩ := hs (hK G hG)
  have : e₁ = e := Nat.eq_of_mul_eq_mul_left hp'.pos (he.symm.trans (hN G hG P))
  subst this
  exact ⟨hsi, e', h1e, hd, hi⟩

theorem isSimpleGroup_of_index {G : Type} [Group G] {T : Subgroup G} (hT : IsSimpleGroup T)
    (h : T.index = 1) : IsSimpleGroup G :=
  isSimpleGroup_congr ((MulEquiv.subgroupCongr (index_eq_one.1 h)).trans topEquiv).symm hT

theorem good_of (hT : Ext_Thompson) {n p e : ℕ} (hn : 5 ≤ n) (hp : p ∈ PSet n)
    (hpn : n ≤ p + 2) (he : e.Prime) (hN : SmallNorm n p e) (hK : SmallRad n) : Good (Alt n) := by
  intro G _ hG
  obtain ⟨hs, e', h1, h2, h3⟩ := index_socle hT hn hp hpn hN hK hG
  obtain rfl := ((Nat.dvd_prime he).1 h2).resolve_left (by omega)
  exact isSimpleGroup_of_index hs.2.1 (h3.trans (Nat.div_self he.pos))

theorem smallRad_5 : SmallRad 5 := smallRad_of (by norm_num) (by decide +kernel)
theorem smallRad_6 : SmallRad 6 := smallRad_of (by norm_num) (by decide +kernel)
theorem smallRad_7 : SmallRad 7 := smallRad_of (by norm_num) (by decide +kernel)
theorem smallRad_8 : SmallRad 8 := smallRad_of (by norm_num) (by decide +kernel)
theorem smallRad_11 : SmallRad 11 := smallRad_of (by norm_num) (by decide +kernel)

theorem alt_n5_n6 : Alt_n5_n6 := by
  intro hT
  have h5 : SmallNorm 5 5 2 :=
    smallNorm_of (by norm_num) (by decide) (by norm_num) (by decide +kernel)
  have h6 : SmallNorm 6 5 2 :=
    smallNorm_of (by norm_num) (by decide) (by norm_num) (by decide +kernel)
  exact ⟨h5, h6, good_of hT (by norm_num) (by decide) (by norm_num) Nat.prime_two h5 smallRad_5,
    good_of hT (by norm_num) (by decide) (by norm_num) Nat.prime_two h6 smallRad_6⟩

theorem alt_n7 : Alt_n7 := by
  intro hT
  have h : SmallNorm 7 7 3 :=
    smallNorm_of (by norm_num) (by decide) (by norm_num) (by decide +kernel)
  exact ⟨h, smallRad_7,
    good_of hT (by norm_num) (by decide) (by norm_num) Nat.prime_three h smallRad_7⟩

theorem alt_n8 : Alt_n8 := by
  intro hT
  have h : SmallNorm 8 7 3 :=
    smallNorm_of (by norm_num) (by decide) (by norm_num) (by decide +kernel)
  exact ⟨h, smallRad_8,
    good_of hT (by norm_num) (by decide) (by norm_num) Nat.prime_three h smallRad_8⟩

theorem alt_n11 : Alt_n11 := by
  intro hT
  have h : SmallNorm 11 11 5 :=
    smallNorm_of (by norm_num) (by decide) (by norm_num) (by decide +kernel)
  exact ⟨h, smallRad_11,
    good_of hT (by norm_num) (by decide) (by norm_num) Nat.prime_five h smallRad_11⟩

theorem alt_n12 : Alt_n12 := by
  intro hT
  have h : SmallNorm 12 11 5 :=
    smallNorm_of (by norm_num) (by decide) (by norm_num) (by decide +kernel)
  have hK : SmallRad 12 := by
    intro G _ hG
    rcases radical_cases (n := 12) (by norm_num) (fun r k ↦ decide (r = 3 ∧ k = 5)) (by decide +kernel)
      hG with h | ⟨r, k, V, hE, hr, hk, hVn, -, hV⟩
    · exact h
    obtain ⟨rfl, rfl⟩ := of_decide_eq_true hE
    exact (no_exceptional hT (n := 12) (p := 11) (q := 7) (by norm_num) (by decide) (by norm_num)
      (by decide) (by decide) hr (by norm_num) (by decide) hk hG hVn hV).elim
  exact ⟨h, hK, good_of hT (by norm_num) (by decide) (by norm_num) Nat.prime_five h hK⟩

theorem alt_n9_rad : Alt_n9_rad := by
  intro hT hFT
  refine ⟨smallNorm_of (by norm_num) (by decide) (by norm_num) (by decide +kernel), ?_⟩
  intro G _ hG
  haveI := InCl.finite hG
  rcases radical_cases (n := 9) (by norm_num) (fun r k ↦ decide (r = 2 ∧ (k = 3 ∨ k = 6)))
    (by decide +kernel) hG with h | ⟨r, k, V, hE, hr, hk0, hVn, -, hV⟩
  · exact h
  obtain ⟨rfl, hk⟩ := of_decide_eq_true hE
  exfalso
  rcases hk with rfl | rfl
  · exact no_exceptional hT (n := 9) (p := 7) (q := 5) (by norm_num) (by decide) (by norm_num)
      (by decide) (by decide) hr (by norm_num) (by decide) hk0 hG hVn hV
  · haveI := hVn
    haveI : Fact (Nat.Prime 2) := ⟨hr⟩
    have hcG : Nat.card G = 181440 := by
      rw [hG.1, card_Alt 9 (by norm_num)]; decide +kernel
    have h1 := V.card_eq_card_quotient_mul_card_subgroup
    rw [hcG, hV] at h1
    haveI : Group.IsSolvable (G ⧸ V) := hFT _ (by
      rw [show Nat.card (G ⧸ V) = 2835 by omega]; decide)
    haveI : Group.IsNilpotent V := (IsPGroup.of_card hV).isNilpotent
    have hs : Group.IsSolvable G := Group.isSolvable_of_ker_le_range V.subtype (QuotientGroup.mk' V)
      (by rw [QuotientGroup.ker_mk', range_subtype])
    haveI := hs
    have hK : (⊤ : Subgroup G) ≤ solvableRadical G :=
      (solvableRadicalSpec G).2.2 ⊤ inferInstance inferInstance
    refine alt_1_4 9 (by norm_num) (by decide) G hG 7 (by decide) ?_
    rw [top_le_iff.1 hK, card_top, hcG]
    norm_num

end Kourovka.Blueprint
