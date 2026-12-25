import KourovkaLean.TrackG.GNum

/-!
# TEXT G, section 6, numbers: `G_64`, `G_6`

`same_top` gives `aE = Hf`, `2N = RE`. One more exponent `e` of `T` decides every type except `D4` for
`F4(q)`, which is excluded by its order, and `D4`, `F4` for `2E6(q)`, which need a second exponent.
-/

namespace Kourovka.Blueprint.TG

open Allowed TD Finset
open TauCeti (LieTypeIndex PrimePower)

/-- `R = 2M/H`. -/
def gR : LieTypeIndex → ℕ
  | .F4 _ | .twistedE6 _ => 4
  | .E6 _ => 6
  | .E7 _ => 7
  | .E8 _ => 8
  | _ => 0

/-- The exponents `j` of `S`: `q^j - 1`, and `2i` for `q^i + 1`. -/
def gExp : LieTypeIndex → List ℕ
  | .F4 _ => [2, 6, 8, 12]
  | .E6 _ => [2, 5, 6, 8, 9, 12]
  | .twistedE6 _ => [2, 10, 6, 8, 18, 12]
  | .E7 _ => [2, 6, 8, 10, 12, 14, 18]
  | .E8 _ => [2, 8, 12, 14, 18, 20, 24, 30]
  | _ => []

theorem g_top {d : LieTypeIndex} (hd : InG d) : 2 * lieN d = gR d * J1 d ∧ J1 d ∈ gClass d ∧ 3 ≤ gR d := by
  cases d <;> simp only [InG] at hd <;> exact ⟨rfl, by simp only [J1, gClass]; decide, by simp only [gR]; norm_num⟩

theorem g6_same {d d' : LieTypeIndex} {k : ℕ} (h : G6Hyp d d' k) :
    d'.fieldExponent * J1 d' = d.fieldExponent * J1 d ∧ 2 * lieN d' = gR d * J1 d' ∧
      d'.fieldExponent * lieN d' = d.fieldExponent * lieN d ∧ ¬ d.characteristic ∣ k := by
  obtain ⟨hd, hd', hch, hk, hdiv, hcon, hU⟩ := h
  obtain ⟨hst, ht, hc, -, -⟩ := g_std hd
  obtain ⟨hN, hJ, -⟩ := g_top hd
  obtain ⟨-, h2, h3⟩ := g_primes d hd
  obtain ⟨u, hu, huo⟩ := h2 _ hJ
  refine TrackE.same_top hst ht hc hN (by have := (g_class_bd hJ).1; omega) hd' hch hk hdiv hcon
    ⟨u, hu.2.1, (h3 _ u hu).2.2.1, hU _ u hu, ?_⟩
  rw [huo, mul_comm]

theorem g_64 : G_64 := by
  intro d d' k h
  obtain ⟨h1, -, h2, h3⟩ := g6_same h
  obtain ⟨hst, ht, hc, -, -⟩ := g_std h.1
  have hc2 : d'.characteristic ≠ 2 := by rw [h.2.2.1]; exact hc
  have ht' : d' ≠ .tits := by rintro rfl; simp at hc2
  exact ⟨by rw [TrackE.topOne_top _ hc2, TrackE.topOne_top _ hc, h1],
    by rw [topM_eq _ ht', topM_eq _ ht, h2], h3⟩

theorem g_ord {d : LieTypeIndex} (hd : InG d) {r : ℕ} (hr : r.Prime) (hrp : r ≠ d.characteristic)
    (h : r ∣ lieOrder d) : ∃ j ∈ gExp d, orderOf (d.characteristic : ZMod r) ∣ d.fieldExponent * j := by
  replace h : r ∣ inndiagOrder d := by rw [← order_mul_diag d (g_std hd).1]; exact h.mul_right _
  have hnp : ∀ (q : PrimePower) (k : ℕ), r ≠ q.p → ¬ r ∣ q.card ^ k := fun q k h1 h2 ↦
    h1 ((Nat.prime_dvd_prime_iff_eq hr q.prime_p).1 (hr.dvd_of_dvd_pow (hr.dvd_of_dvd_pow
      (pp_card q ▸ h2))))
  have hm : ∀ (q : PrimePower) (i : ℕ), r ∣ q.card ^ i - 1 →
      orderOf (q.p : ZMod r) ∣ q.exponent * i := fun q i h ↦ em q.prime_p.pos (pp_card q ▸ h)
  have hpl : ∀ (q : PrimePower) (i : ℕ), r ∣ q.card ^ i + 1 →
      orderOf (q.p : ZMod r) ∣ q.exponent * (2 * i) := fun q i h ↦ ep (pp_card q ▸ h)
  cases d <;> simp only [InG] at hd <;> rename_i q <;>
    simp only [LieTypeIndex.characteristic_F4, LieTypeIndex.characteristic_E6,
      LieTypeIndex.characteristic_twistedE6, LieTypeIndex.characteristic_E7, LieTypeIndex.characteristic_E8,
      LieTypeIndex.fieldExponent_F4, LieTypeIndex.fieldExponent_E6, LieTypeIndex.fieldExponent_twistedE6,
      LieTypeIndex.fieldExponent_E7, LieTypeIndex.fieldExponent_E8] at hrp ⊢ <;>
    simp only [inndiagOrder] at h <;>
    have h := (hr.dvd_mul.1 h).resolve_left (hnp q _ hrp) <;>
    simp only [hr.dvd_mul, or_assoc] at h <;> simp only [gExp]
  case twistedE6 =>
    rcases h with h | h | h | h | h | h
    · exact ⟨_, by simp, hm q _ h⟩
    · exact ⟨10, by simp, hpl q _ h⟩
    · exact ⟨_, by simp, hm q _ h⟩
    · exact ⟨_, by simp, hm q _ h⟩
    · exact ⟨18, by simp, hpl q _ h⟩
    · exact ⟨_, by simp, hm q _ h⟩
  all_goals
    casesm* _ ∨ _ <;> refine ⟨_, ?_, hm q _ (by assumption)⟩ <;> simp

/-- The type `d'`, `c = 2N/E`, `J = E` and one more exponent `e`: `TrackE.Row` with the type in every row. -/
inductive GRow (d' : LieTypeIndex) (c : ℕ) : ℕ → ℕ → Prop
  | A (q) : d' = .A c q → GRow d' c (c + 1) c
  | Ue (q) : d' = .twistedA (2 * c) q → GRow d' c (4 * c + 2) (4 * c - 2)
  | Uo (q) : d' = .twistedA (2 * c - 1) q → GRow d' c (4 * c - 2) (4 * c - 6)
  | B (q) : d' = .B c q ∨ d' = .C c q → GRow d' c (2 * c) (2 * c - 2)
  | D (q) : d' = .D c q → GRow d' c (2 * c - 2) (2 * c - 4)
  | twistedD (q) : d' = .twistedD (c + 1) q → GRow d' c (2 * c + 2) (2 * c)
  | F4 (q) : c = 4 → d' = .F4 q → GRow d' c 12 6
  | twistedE6 (q) : c = 4 → d' = .twistedE6 q → GRow d' c 18 10
  | E6 (q) : c = 6 → d' = .E6 q → GRow d' c 12 9
  | E7 (q) : c = 7 → d' = .E7 q → GRow d' c 18 14
  | E8 (q) : c = 8 → d' = .E8 q → GRow d' c 30 24

theorem grow_prime (d' : LieTypeIndex) (hd' : d'.InStandardRange) (hc2 : d'.characteristic ≠ 2) {c : ℕ}
    (hc3 : 3 ≤ c) (hc : 2 * lieN d' = c * J1 d') :
    ∃ e, GRow d' c (J1 d') e ∧ ∃ r, r.Prime ∧ r ≠ d'.characteristic ∧ r ∣ lieOrder d' ∧
      orderOf (d'.characteristic : ZMod r) = d'.fieldExponent * e := by
  have a0 := d'.fieldExponent_pos
  have fin : ∀ e, 3 ≤ e → GRow d' c (J1 d') e →
      (∀ r : ℕ, r.Prime → orderOf (d'.characteristic : ZMod r) = d'.fieldExponent * e →
        r ∣ inndiagOrder d') →
      ∃ e, GRow d' c (J1 d') e ∧ ∃ r, r.Prime ∧ r ≠ d'.characteristic ∧ r ∣ lieOrder d' ∧
        orderOf (d'.characteristic : ZMod r) = d'.fieldExponent * e := by
    intro e he hR hm
    refine ⟨e, hR, ex_prime d' hd' hc2 (by nlinarith) (.inl fun h1 ↦ ?_) hm⟩
    have := Nat.le_of_dvd two_pos (Nat.dvd_of_mul_dvd_mul_left a0 h1); omega
  have odd : ∀ m, ¬ Even (2 * m + 1) := fun m h ↦ by rw [Nat.even_iff] at h; omega
  have hr' := (LieTypeIndex.inStandardRange_iff _).1 hd'
  cases d' with
  | A l q' =>
    simp only [LieTypeIndex.characteristic_A, LieTypeIndex.fieldExponent_A, J1, lieN] at *
    obtain rfl : l = c := by
      rw [Nat.mul_div_cancel' (Nat.even_mul_succ_self l).two_dvd] at hc
      exact Nat.eq_of_mul_eq_mul_right (by omega) hc
    exact fin l hc3 (.A q' rfl) fun r hr hro ↦
      (mem_prod (i := l) (mem_Icc.2 ⟨by omega, by omega⟩) (TrackE.hmi q' _ r rfl hro)).mul_left _
  | twistedA l q' =>
    simp only [LieTypeIndex.characteristic_twistedA, LieTypeIndex.fieldExponent_twistedA, J1, lieN]
      at *
    rw [Nat.mul_div_cancel' (Nat.even_mul_succ_self l).two_dvd] at hc
    by_cases hl : Even l
    · rw [if_pos hl] at hc fin ⊢
      obtain rfl : l = 2 * c := Nat.eq_of_mul_eq_mul_right (by omega : 0 < l + 1) (by rw [hc]; ring)
      refine fin (2 * (2 * c - 1)) (by omega) ?_ fun r hr hro ↦
        (mem_prod (i := 2 * c - 1) (mem_Icc.2 ⟨by omega, by omega⟩) (by
          rw [twistedFactor, if_neg (by
            have := odd (c - 1); rwa [show 2 * (c - 1) + 1 = 2 * c - 1 by omega] at this)]
          exact TrackE.hpi q' _ r rfl hr (by omega) hro)).mul_left _
      rw [show 2 * (2 * c) + 2 = 4 * c + 2 by ring, show 2 * (2 * c - 1) = 4 * c - 2 by omega]
      exact .Ue q' rfl
    · rw [if_neg hl] at hc fin ⊢
      have hl2 : l + 1 = 2 * c := Nat.eq_of_mul_eq_mul_left (by omega : 0 < l) (by rw [hc]; ring)
      obtain rfl : l = 2 * c - 1 := by omega
      refine fin (2 * (2 * c - 1 - 2)) (by omega) ?_ fun r hr hro ↦
        (mem_prod (i := 2 * c - 1 - 2) (mem_Icc.2 ⟨by omega, by omega⟩) (by
          rw [twistedFactor, if_neg (by
            have := odd (c - 2); rwa [show 2 * (c - 2) + 1 = 2 * c - 1 - 2 by omega] at this)]
          exact TrackE.hpi q' _ r rfl hr (by omega) hro)).mul_left _
      rw [show 2 * (2 * c - 1) = 4 * c - 2 by omega, show 2 * (2 * c - 1 - 2) = 4 * c - 6 by omega]
      exact .Uo q' rfl
  | B l q' | C l q' =>
    simp only [LieTypeIndex.characteristic_B, LieTypeIndex.fieldExponent_B,
      LieTypeIndex.characteristic_C, LieTypeIndex.fieldExponent_C, J1, lieN] at *
    obtain rfl : l = c := Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2 * l) (by linarith [sq l])
    exact fin (2 * l - 2) (by omega) (.B q' (by simp)) fun r hr hro ↦
      (mem_prod (g := fun i ↦ q'.card ^ (2 * i) - 1) (i := l - 1) (mem_Icc.2 ⟨by omega, by omega⟩)
        (TrackE.hmi q' _ r rfl (by rw [hro]; congr 1; omega))).mul_left _
  | D l q' =>
    simp only [LieTypeIndex.characteristic_D, LieTypeIndex.fieldExponent_D, J1, lieN] at *
    obtain rfl : l = c := by
      refine Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2 * l - 2) ?_
      rw [← hc, show 2 * l - 2 = 2 * (l - 1) by omega]; ring
    exact fin (2 * l - 4) (by omega) (.D q' rfl) fun r hr hro ↦
      (mem_prod (g := fun i ↦ q'.card ^ (2 * i) - 1) (i := l - 2) (mem_Icc.2 ⟨by omega, by omega⟩)
        (TrackE.hmi q' _ r rfl (by rw [hro]; congr 1; omega))).mul_left _
  | twistedD l q' =>
    simp only [LieTypeIndex.characteristic_twistedD, LieTypeIndex.fieldExponent_twistedD, J1, lieN]
      at *
    have hl : l - 1 = c := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * l) (by linarith)
    obtain rfl : l = c + 1 := by omega
    exact fin (2 * c) (by omega) (.twistedD q' rfl) fun r hr hro ↦
      (mem_prod (g := fun i ↦ q'.card ^ (2 * i) - 1) (i := c) (mem_Icc.2 ⟨by omega, by omega⟩)
        (TrackE.hmi q' _ r rfl hro)).mul_left _
  | F4 q' =>
    simp only [LieTypeIndex.characteristic_F4, LieTypeIndex.fieldExponent_F4, J1, lieN] at *
    exact fin 6 (by norm_num) (.F4 q' (by omega) rfl) fun r hr hro ↦
      ((((TrackE.hmi q' _ r rfl hro).mul_left _).mul_right _).mul_right _).mul_left _
  | E6 q' =>
    simp only [LieTypeIndex.characteristic_E6, LieTypeIndex.fieldExponent_E6, J1, lieN] at *
    exact fin 9 (by norm_num) (.E6 q' (by omega) rfl) fun r hr hro ↦
      (((TrackE.hmi q' _ r rfl hro).mul_left _).mul_right _).mul_left _
  | E7 q' =>
    simp only [LieTypeIndex.characteristic_E7, LieTypeIndex.fieldExponent_E7, J1, lieN] at *
    exact fin 14 (by norm_num) (.E7 q' (by omega) rfl) fun r hr hro ↦
      (((TrackE.hmi q' _ r rfl hro).mul_left _).mul_right _).mul_left _
  | E8 q' =>
    simp only [LieTypeIndex.characteristic_E8, LieTypeIndex.fieldExponent_E8, J1, lieN] at *
    exact fin 24 (by norm_num) (.E8 q' (by omega) rfl) fun r hr hro ↦
      (((TrackE.hmi q' _ r rfl hro).mul_left _).mul_right _).mul_left _
  | twistedE6 q' =>
    simp only [LieTypeIndex.characteristic_twistedE6, LieTypeIndex.fieldExponent_twistedE6, J1, lieN]
      at *
    exact fin 10 (by norm_num) (.twistedE6 q' (by omega) rfl) fun r hr hro ↦
      (((((TrackE.hpi q' 5 r rfl hr (by norm_num) hro).mul_left _).mul_right _).mul_right _).mul_right
        _).mul_right _ |>.mul_left _
  | G2 q' => simp only [J1, lieN] at hc; omega
  | trialityD4 q' => simp only [J1, lieN] at hc; omega
  | reeG2 m => simp only [J1, lieN] at hc; omega
  | suzuki m => simp at hc2
  | reeF4 m => simp at hc2
  | tits => simp at hc2

/-- `9 ∉ 𝓔` for `2E6`. -/
theorem no_nine {q : PrimePower} {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hrp : r ≠ q.p)
    (ho : orderOf (q.p : ZMod r) = q.exponent * 9) : ¬ r ∣ lieOrder (.twistedE6 q) := by
  intro h
  replace h : r ∣ inndiagOrder (.twistedE6 q) := by
    rw [← order_mul_diag _ (by rw [LieTypeIndex.inStandardRange_iff]; trivial)]; exact h.mul_right _
  have f0 := q.exponent_pos
  have hm : ∀ i, r ∣ q.card ^ i - 1 → 9 ∣ i := fun i h ↦
    Nat.dvd_of_mul_dvd_mul_left f0 (ho ▸ em q.prime_p.pos (pp_card q ▸ h))
  have hpl : ∀ i, r ∣ q.card ^ i + 1 → 9 ∣ 2 * i := fun i h ↦
    Nat.dvd_of_mul_dvd_mul_left f0 (ho ▸ ep (p := q.p) (h := q.exponent) (i := i) (pp_card q ▸ h))
  simp only [inndiagOrder] at h
  have h := (hr.dvd_mul.1 h).resolve_left fun h ↦ hrp ((Nat.prime_dvd_prime_iff_eq hr q.prime_p).1
    (hr.dvd_of_dvd_pow (hr.dvd_of_dvd_pow (pp_card q ▸ h))))
  simp only [hr.dvd_mul, or_assoc] at h
  rcases h with h | h | h | h | h | h
  · have := hm _ h; omega
  · have := hpl _ h; omega
  · have := hm _ h; omega
  · have := hm _ h; omega
  · have h1 : r ∣ q.card ^ 9 - 1 := by
      rw [pp_card q]; exact dm q.prime_p.pos ho.dvd
    have h2 := Nat.one_le_pow 9 q.card (by have := two_le_card q; omega)
    have h3 := Nat.dvd_sub h h1
    rw [show q.card ^ 9 + 1 - (q.card ^ 9 - 1) = 2 by omega] at h3
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 h3)
  · have := hm _ h; omega

/-- `|PΩ₈⁺(q²)| > |F4(q)|`. -/
theorem D4_large {q q' : PrimePower} (hq : q.p ≠ 2) (hQ : q'.card = q.card ^ 2) :
    lieOrder (.F4 q) < lieOrder (.D 4 q') := by
  have h1 := order_mul_diag (.D 4 q') (by rw [LieTypeIndex.inStandardRange_iff])
  have h2 : diagNumber (.D 4 q') ≤ 4 := Nat.gcd_le_left _ (by norm_num)
  have h3 : lieOrder (.F4 q) = inndiagOrder (.F4 q) := TB4.order_eq rfl
  have hx := three_le_card hq
  have h4 : inndiagOrder (.D 4 q') = q.card ^ 24 * ((q.card ^ 4 - 1) * (q.card ^ 8 - 1) *
      ((q.card ^ 8 - 1) * (q.card ^ 12 - 1))) := by
    simp only [inndiagOrder]
    rw [show Icc 1 (4 - 1) = {1, 2, 3} by decide, prod_insert (by decide), prod_pair (by norm_num), hQ]
    simp only [← pow_mul]
    norm_num
    ring
  have h5 : inndiagOrder (.F4 q) = q.card ^ 24 * ((q.card ^ 2 - 1) * (q.card ^ 6 - 1) *
      ((q.card ^ 8 - 1) * (q.card ^ 12 - 1))) := by
    simp only [inndiagOrder]; ring
  have p : ∀ i, 1 ≤ q.card ^ i := fun i ↦ Nat.one_le_pow _ _ (by omega)
  have p' : ∀ i, i ≠ 0 → 1 < q.card ^ i := fun i hi ↦ Nat.one_lt_pow hi (by omega)
  have h6 : 4 * ((q.card ^ 2 - 1) * (q.card ^ 6 - 1)) < (q.card ^ 4 - 1) * (q.card ^ 8 - 1) := by
    have h9 : 9 ≤ q.card ^ 2 := by nlinarith
    have k1 : 4 * (q.card ^ 2 - 1) ≤ q.card ^ 4 - 1 := by
      have : 9 * q.card ^ 2 ≤ q.card ^ 4 := by
        rw [show q.card ^ 4 = q.card ^ 2 * q.card ^ 2 by ring]; exact Nat.mul_le_mul_right _ h9
      omega
    have k2 : q.card ^ 6 - 1 < q.card ^ 8 - 1 := by
      have : 9 * q.card ^ 6 ≤ q.card ^ 8 := by
        rw [show q.card ^ 8 = q.card ^ 2 * q.card ^ 6 by ring]; exact Nat.mul_le_mul_right _ h9
      have := p' 6 (by norm_num); omega
    calc _ = 4 * (q.card ^ 2 - 1) * (q.card ^ 6 - 1) := by ring
      _ ≤ (q.card ^ 4 - 1) * (q.card ^ 6 - 1) := Nat.mul_le_mul_right _ k1
      _ < _ := Nat.mul_lt_mul_of_pos_left k2 (by have := p' 4 (by norm_num); omega)
  by_contra h7
  push Not at h7
  have h8 : inndiagOrder (.D 4 q') ≤ 4 * inndiagOrder (.F4 q) := by
    rw [← h1, mul_comm, ← h3]; exact Nat.mul_le_mul h2 h7
  have hP : 0 < (q.card ^ 8 - 1) * (q.card ^ 12 - 1) := Nat.mul_pos
    (by have := p' 8 (by norm_num); omega) (by have := p' 12 (by norm_num); omega)
  rw [h4, h5, show 4 * (q.card ^ 24 * ((q.card ^ 2 - 1) * (q.card ^ 6 - 1) *
      ((q.card ^ 8 - 1) * (q.card ^ 12 - 1)))) = q.card ^ 24 * (4 * ((q.card ^ 2 - 1) * (q.card ^ 6 - 1)) *
      ((q.card ^ 8 - 1) * (q.card ^ 12 - 1))) by ring] at h8
  have h9 := Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_left h8 (by positivity)) hP
  omega

theorem g_6 : G_6 := by
  intro d d' k h
  obtain ⟨hE, hc, -, -⟩ := g6_same h
  obtain ⟨hd, hd', hch, hk, hdiv, -, -⟩ := h
  obtain ⟨hst, ht, hc2', -, -⟩ := g_std hd
  obtain ⟨-, -, hR3⟩ := g_top hd
  have hTS : lieOrder d' ∣ lieOrder d := (dvd_mul_right _ _).trans hdiv
  have hc2 : d'.characteristic ≠ 2 := by rw [hch]; exact hc2'
  obtain ⟨e, hR, r, hr, hrp, hrT, hro⟩ := grow_prime d' hd' hc2 hR3 hc
  rw [hch] at hrp hro
  obtain ⟨j, hj, hjo⟩ := g_ord hd hr hrp (hrT.trans hTS)
  rw [hro] at hjo
  obtain ⟨k', hk'⟩ := TrackE.index_test hE d.fieldExponent_pos (by
    have := (g_class_bd (g_top hd).2.1).1; omega) hjo
  obtain ⟨J, hJJ⟩ : ∃ J, J = J1 d' := ⟨_, rfl⟩
  rw [← hJJ] at hR hE hk'
  have same : ∀ q q' : PrimePower, q'.p = q.p → q'.exponent = q.exponent → q' = q := fun q q' h1 h2 ↦
    PrimePower.ext h1 h2
  cases d <;> simp only [InG] at hd <;> rename_i q <;>
    simp only [gExp, List.mem_cons, List.not_mem_nil, or_false] at hj <;> simp only [gR, J1] at hR hE hk'
  · -- E6
    cases hR with
    | E6 q' _ h =>
      subst h
      exact congrArg LieTypeIndex.E6 (same _ _ hch (Nat.eq_of_mul_eq_mul_right (by norm_num) hE))
    | A => exfalso; omega
    | Ue => exfalso; omega
    | Uo => exfalso; omega
    | B => exfalso; omega
    | D => exfalso; omega
    | twistedD => exfalso; omega
    | F4 _ h => exfalso; omega
    | twistedE6 _ h => exfalso; omega
    | E7 _ h => exfalso; omega
    | E8 _ h => exfalso; omega
  · -- E7
    cases hR with
    | E7 q' _ h =>
      subst h
      exact congrArg LieTypeIndex.E7 (same _ _ hch (Nat.eq_of_mul_eq_mul_right (by norm_num) hE))
    | A => exfalso; omega
    | Ue => exfalso; omega
    | Uo => exfalso; omega
    | B => exfalso; omega
    | D => exfalso; omega
    | twistedD => exfalso; omega
    | F4 _ h => exfalso; omega
    | twistedE6 _ h => exfalso; omega
    | E6 _ h => exfalso; omega
    | E8 _ h => exfalso; omega
  · -- E8
    cases hR with
    | E8 q' _ h =>
      subst h
      exact congrArg LieTypeIndex.E8 (same _ _ hch (Nat.eq_of_mul_eq_mul_right (by norm_num) hE))
    | A => exfalso; omega
    | Ue => exfalso; omega
    | Uo => exfalso; omega
    | B => exfalso; omega
    | D => exfalso; omega
    | twistedD => exfalso; omega
    | F4 _ h => exfalso; omega
    | twistedE6 _ h => exfalso; omega
    | E6 _ h => exfalso; omega
    | E7 _ h => exfalso; omega
  · -- F4
    cases hR with
    | F4 q' _ h =>
      subst h
      exact congrArg LieTypeIndex.F4 (same _ _ hch (Nat.eq_of_mul_eq_mul_right (by norm_num) hE))
    | D q' h =>
      exfalso
      subst h
      have h1 : q'.exponent = q.exponent * 2 := by
        simp only [LieTypeIndex.fieldExponent_D, LieTypeIndex.fieldExponent_F4] at hE; omega
      refine absurd (Nat.le_of_dvd (order_pos _ hst) hTS) (not_le.2 (D4_large hd ?_))
      have h2 : q'.p = q.p := hch
      rw [q.card_def, q'.card_def, h1, h2, pow_mul]
    | twistedE6 => exfalso; omega
    | A => exfalso; omega
    | Ue => exfalso; omega
    | Uo => exfalso; omega
    | B => exfalso; omega
    | twistedD => exfalso; omega
    | E6 _ h => exfalso; omega
    | E7 _ h => exfalso; omega
    | E8 _ h => exfalso; omega
  · -- 2E6
    have hnine : ∀ m, m = q.exponent * 9 → ¬ m ∣ d'.fieldExponent * 2 →
        (∀ r : ℕ, r.Prime → orderOf (d'.characteristic : ZMod r) = m → r ∣ inndiagOrder d') → False := by
      intro m hm hnd hdv
      have f0 := q.exponent_pos
      obtain ⟨s, hs, hsp, hsT, hso⟩ := ex_prime d' hd' hc2 (by omega) (.inl hnd) hdv
      rw [hch] at hsp hso
      have hs5 := five_le hs (x := (LieTypeIndex.characteristic (.twistedE6 q) : ZMod s)) (by omega)
      exact no_nine hs (by omega) hsp (hso.trans hm) (hsT.trans hTS)
    cases hR with
    | twistedE6 q' _ h =>
      subst h
      exact congrArg LieTypeIndex.twistedE6 (same _ _ hch (Nat.eq_of_mul_eq_mul_right (by norm_num) hE))
    | D q' h =>
      exfalso
      subst h
      have a0 := q'.exponent_pos
      simp only [LieTypeIndex.fieldExponent_D, LieTypeIndex.fieldExponent_twistedE6] at hE hnine
      refine hnine (q'.exponent * 3) (by omega) (fun h ↦ by
        have := Nat.le_of_dvd two_pos (Nat.dvd_of_mul_dvd_mul_left a0 h); omega) fun r hr hro ↦ ?_
      refine (mem_prod (g := fun i ↦ q'.card ^ (2 * i) - 1) (i := 3)
        (mem_Icc.2 ⟨by norm_num, by norm_num⟩) ?_).mul_left _
      rw [pp_card q']
      refine dm q'.prime_p.pos ?_
      rw [show orderOf ((q'.p : ℕ) : ZMod r) = q'.exponent * 3 from hro]
      exact ⟨2, by ring⟩
    | F4 q' _ h =>
      exfalso
      subst h
      have a0 := q'.exponent_pos
      simp only [LieTypeIndex.fieldExponent_F4, LieTypeIndex.fieldExponent_twistedE6] at hE hnine
      refine hnine (q'.exponent * 6) (by omega) (fun h ↦ by
        have := Nat.le_of_dvd two_pos (Nat.dvd_of_mul_dvd_mul_left a0 h); omega) fun r hr hro ↦
        ((((TrackE.hmi q' 6 r rfl hro).mul_left _).mul_right _).mul_right _).mul_left _
    | A => exfalso; omega
    | Ue => exfalso; omega
    | Uo => exfalso; omega
    | B => exfalso; omega
    | twistedD => exfalso; omega
    | E6 _ h => exfalso; omega
    | E7 _ h => exfalso; omega
    | E8 _ h => exfalso; omega

end Kourovka.Blueprint.TG
