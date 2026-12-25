import KourovkaLean.TrackB.Red
import KourovkaLean.TrackB.Sec4

/-!
# Vol. II, Part III, III.6: Theorem A′
-/

namespace Kourovka.Blueprint

open Allowed Subgroup TauCeti Finset
open TauCeti (SporadicName)

set_option maxRecDepth 100000
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 400000

/-- `(|S|, u, the odd prime powers in |S|)` for the five groups. -/
def five5 : List (ℕ × ℕ × List ℕ) :=
  [(20158709760, 31, [3 ^ 4, 5, 7 ^ 2, 31]), (163849992929280, 127, [3 ^ 4, 5, 7 ^ 2, 31, 127]),
    (197406720, 17, [3 ^ 4, 5, 7, 17]), (174182400, 7, [3 ^ 5, 5 ^ 2, 7]), (1451520, 7, [3 ^ 4, 5, 7])]

theorem p_two {q : PrimePower} (hq : q.card = 2) : q.p = 2 ∧ q.exponent = 1 := by
  have h1 : q.p ∣ 2 := by rw [← hq, q.card_def]; exact dvd_pow_self _ q.exponent_pos.ne'
  have h2 := (Nat.prime_dvd_prime_iff_eq q.prime_p Nat.prime_two).1 h1
  exact ⟨h2, (exp_card h2).1.1 hq⟩

/-- The five groups. -/
theorem five_cases {d : LieTypeIndex} (hd : InA' d) :
    (∃ q, d = .A 5 q ∧ q.card = 2 ∧ lieOrder d = 20158709760 ∧ smallU d = 31) ∨
    (∃ q, d = .A 6 q ∧ q.card = 2 ∧ lieOrder d = 163849992929280 ∧ smallU d = 127) ∨
    (∃ q, d = .twistedD 4 q ∧ q.card = 2 ∧ lieOrder d = 197406720 ∧ smallU d = 17) ∨
    (∃ q, d = .D 4 q ∧ q.card = 2 ∧ lieOrder d = 174182400 ∧ smallU d = 7) ∨
    ∃ q, d = .B 3 q ∧ q.card = 2 ∧ lieOrder d = 1451520 ∧ smallU d = 7 := by
  cases d <;> simp only [InA'] at hd
  case A n q =>
    obtain ⟨rfl | rfl, hq⟩ := hd
    · left
      refine ⟨q, rfl, hq, ?_, rfl⟩
      simp only [lieOrder, inndiagOrder, diagNumber, hq]; decide +kernel
    · right; left
      refine ⟨q, rfl, hq, ?_, rfl⟩
      simp only [lieOrder, inndiagOrder, diagNumber, hq]; decide +kernel
  case twistedD n q =>
    obtain ⟨rfl, hq⟩ := hd
    right; right; left
    refine ⟨q, rfl, hq, ?_, rfl⟩
    simp only [lieOrder, inndiagOrder, diagNumber, hq]; decide +kernel
  case D n q =>
    obtain ⟨rfl, hq⟩ := hd
    right; right; right; left
    refine ⟨q, rfl, hq, ?_, rfl⟩
    simp only [lieOrder, inndiagOrder, diagNumber, hq]; decide +kernel
  case B n q =>
    obtain ⟨rfl, hq⟩ := hd
    right; right; right; right
    refine ⟨q, rfl, hq, ?_, rfl⟩
    simp only [lieOrder, inndiagOrder, diagNumber, hq]; decide +kernel

/-- The arithmetic of the radical: a prime `s = 5` or `7`, and `r^v ≢ 1 mod u`. -/
theorem five_num {d : LieTypeIndex} (hd : InA' d) : ∃ s, s.Prime ∧ s ≠ smallU d ∧
    ¬ s ∣ smallU d - 1 ∧ ¬ smallU d ^ 2 ∣ lieOrder d ∧ s ∣ lieOrder d ∧ s ≠ 2 ∧ 5 ≤ smallU d ∧
      ∀ r, r.Prime → r ≠ 2 → r ≠ smallU d → ∀ v, 1 ≤ v → r ^ v ∣ lieOrder d →
        r ^ v % smallU d ≠ 1 := by
  -- the primes of `N`
  have pr : ∀ N m : ℕ, N ∣ 2 ^ 30 * 3 ^ 30 * 5 ^ 30 * 7 ^ 30 * 17 ^ 30 * 31 ^ 30 * 127 ^ 30 →
      ∀ r v : ℕ, r.Prime → 1 ≤ v → r ^ v ∣ N → r ∈ [2, 3, 5, 7, 17, 31, 127] := by
    intro N _ hN r v hr hv h
    have h1 := ((dvd_pow_self r (by omega)).trans h).trans hN
    have p : ∀ s : ℕ, s.Prime → r ∣ s ^ 30 → r = s := fun s hs h ↦
      (Nat.prime_dvd_prime_iff_eq hr hs).1 (hr.dvd_of_dvd_pow h)
    simp only [hr.dvd_mul] at h1
    rcases h1 with (((((h | h) | h) | h) | h) | h) | h
    · simp [p 2 (by norm_num) h]
    · simp [p 3 (by norm_num) h]
    · simp [p 5 (by norm_num) h]
    · simp [p 7 (by norm_num) h]
    · simp [p 17 (by norm_num) h]
    · simp [p 31 (by norm_num) h]
    · simp [p 127 (by norm_num) h]
  have fin : ∀ N u : ℕ, N ∣ 2 ^ 30 * 3 ^ 30 * 5 ^ 30 * 7 ^ 30 * 17 ^ 30 * 31 ^ 30 * 127 ^ 30 →
      (∀ r ∈ [3, 5, 7, 17, 31, 127], ¬ r ^ 6 ∣ N) →
      (∀ r ∈ [3, 5, 7, 17, 31, 127], r ≠ u → ∀ v < 6, 1 ≤ v → r ^ v ∣ N → r ^ v % u ≠ 1) →
      ∀ r, r.Prime → r ≠ 2 → r ≠ u → ∀ v, 1 ≤ v → r ^ v ∣ N → r ^ v % u ≠ 1 := by
    intro N u hN h6 hh r hr hr2 hru v hv h
    have h1 := pr N 0 hN r v hr hv h
    have h2 : r ∈ [3, 5, 7, 17, 31, 127] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 ⊢; omega
    have h3 : v < 6 := by
      by_contra h3
      exact h6 r h2 ((pow_dvd_pow r (by omega)).trans h)
    exact hh r h2 hru v h3 hv h
  rcases five_cases hd with ⟨q, -, -, h1, h2⟩ | ⟨q, -, -, h1, h2⟩ | ⟨q, -, -, h1, h2⟩ |
    ⟨q, -, -, h1, h2⟩ | ⟨q, -, -, h1, h2⟩ <;> rw [h1, h2]
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      fin _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      fin _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      fin _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      fin _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      fin _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

/-- L5 inside a normal solvable subgroup `R` with `u ∤ |R|`. -/
theorem pow_val_mod {G : Type} [Group G] [Finite G] {R : Subgroup G} (hR : R.Normal)
    (hRs : Group.IsSolvable R) {r u : ℕ} (hr : r.Prime) (hu : u.Prime) (hru : r ≠ u)
    (huG : u ∣ Nat.card G) (huR : ¬ u ∣ Nat.card R) (hn : Nonadjacent G r u) :
    r ^ (Nat.card R).factorization r % u = 1 := by
  have h1 : orderOf (r : ZMod u) ∣ (Nat.card R).factorization r := by
    refine dvd_factorization_card _ G _ hR hRs rfl r _ hr fun A B hA hB hBA hAK m hm ↦ ?_
    exact iii_L5 G r u hr hu hru huG hn A B hA hB hBA
      (fun h ↦ huR (h.trans (Subgroup.card_dvd_of_le (hBA.trans hAK)))) m hm
  have h2 := orderOf_dvd_iff_pow_eq_one.1 h1
  have h3 : ((r ^ (Nat.card R).factorization r : ℕ) : ZMod u) = ((1 : ℕ) : ZMod u) := by
    push_cast; exact h2
  have h4 := (ZMod.natCast_eq_natCast_iff _ _ _).1 h3
  rw [Nat.ModEq, Nat.mod_eq_of_lt hu.one_lt] at h4
  exact h4

theorem iii_6_radical : III_6_radical := by
  intro hO hS hFT hF hCA d hd G _ hG
  haveI := finite_lie hO d
  haveI := InCl.finite hG
  obtain ⟨s1, s2, s3, -, -⟩ := iii_adjacency_small hO hS d (.inl hd)
  obtain ⟨s, n1, n2, n3, n4, n5, n6, n7, n8⟩ := five_num hd
  set u := smallU d.val with hu
  have hcG : Nat.card G = lieOrder d.val := hG.1.trans (hO d)
  have hnon : ∀ r : ℕ, r.Prime → r ≠ u → Nonadjacent G r u := fun r hr hru ↦
    InCl.nonadjacent hG (s3.nonadj s1 hr hru)
  have huG : u ∣ Nat.card G := hG.1 ▸ s2
  have hval : ∀ (R : Subgroup G) (r : ℕ), r.Prime → r ∣ Nat.card R →
      1 ≤ (Nat.card R).factorization r ∧ r ^ (Nat.card R).factorization r ∣ lieOrder d.val := by
    intro R r hr h
    refine ⟨(hr.dvd_iff_one_le_factorization Nat.card_pos.ne').1 h, ?_⟩
    rw [← hcG]
    exact (Nat.ordProj_dvd _ r).trans (Subgroup.card_subgroup_dvd_card R)
  have hns : ¬ Group.IsSolvable G := by
    intro hsol
    have hsolT : Group.IsSolvable (⊤ : Subgroup G) :=
      Group.isSolvable_of_isSolvable_injective (Subgroup.subtype_injective ⊤)
    obtain ⟨R, r1, -, r3, r4⟩ := exists_normal_coprime _ G ⊤ inferInstance hsolT rfl u s s1 n1 n2 n3
      (by rw [Subgroup.card_top, hcG]; exact n4) (by rw [Subgroup.card_top, hcG]; exact n5)
    obtain ⟨v1, v2⟩ := hval R s n1 r4
    exact n8 s n1 n6 n2 _ v1 v2 (pow_val_mod r1
      (Group.isSolvable_of_isSolvable_injective (Subgroup.subtype_injective R)) n1 s1 n2 huG r3 (hnon s n1 n2))
  haveI := Fact.mk Nat.prime_two
  obtain ⟨P⟩ : Nonempty (Sylow 2 d.Group) := inferInstance
  have hn2 : Nonadjacent d.Group 2 u := s3.nonadj s1 Nat.prime_two (by omega)
  have h1 := iii_L3 hFT hF d.Group G hG u P s1 (by omega) s2 hn2
    (iii_twoExponent hO d (.inr (.inl hd)) P) hns
  obtain ⟨h2, h3⟩ := iii_L4 hFT hCA d.Group G hG u s1 n7 s2 hn2 h1 hns
  obtain ⟨k1, k2, -⟩ := solvableRadicalSpec G
  refine ⟨hns, ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' fun {r} hr hrd ↦ ?_⟩, h2, h3⟩
  by_contra hr2
  have hru : r ≠ u := by rintro rfl; exact h1 hrd
  obtain ⟨v1, v2⟩ := hval _ r hr hrd
  exact n8 r hr hr2 hru _ v1 v2 (pow_val_mod k1 k2 hr s1 hru huG h1 (hnon r hr hru))

/-! ### Identification of `T` -/

/-- The conditions of "Identification of T" for a group with order `o` and `|Out| = t`. -/
def Cond5 (x : ℕ × ℕ × List ℕ) (o t : ℕ) : Prop := o ∣ x.1 ∧ x.2.1 ∣ o ∧ ∀ r ∈ x.2.2, r ∣ o * t

instance (x : ℕ × ℕ × List ℕ) (o t : ℕ) : Decidable (Cond5 x o t) := by unfold Cond5; infer_instance

theorem id_A : ∀ x ∈ five5, ∀ r ∈ [2, 3, 5, 7, 17, 31, 127], ∀ n < 7, ∀ a < 22, 1 ≤ n → 1 ≤ a →
    r ^ (a * (n * (n + 1) / 2)) ∣ x.1 →
    (Cond5 x ((r ^ a) ^ (n * (n + 1) / 2) * (∏ i ∈ Icc 2 (n + 1), ((r ^ a) ^ i - 1)) /
        Nat.gcd (n + 1) (r ^ a - 1)) (Nat.gcd (n + 1) (r ^ a - 1) * a * (if n = 1 then 1 else 2)) →
      r = 2 ∧ a = 1 ∧ (x.1 = 20158709760 ∧ n = 5 ∨ x.1 = 163849992929280 ∧ n = 6)) ∧
    ¬ Cond5 x ((r ^ a) ^ (n * (n + 1) / 2) * (∏ i ∈ Icc 2 (n + 1), twistedFactor (r ^ a) i) /
        Nat.gcd (n + 1) (r ^ a + 1)) (Nat.gcd (n + 1) (r ^ a + 1) * (2 * a) * 1) := by decide +kernel

theorem id_B : ∀ x ∈ five5, ∀ r ∈ [2, 3, 5, 7, 17, 31, 127], ∀ n < 5, ∀ a < 22, 2 ≤ n → 1 ≤ a →
    r ^ (a * n ^ 2) ∣ x.1 → ∀ g ∈ [1, 2],
    (Cond5 x ((r ^ a) ^ n ^ 2 * (∏ i ∈ Icc 1 n, ((r ^ a) ^ (2 * i) - 1)) /
        Nat.gcd 2 (r ^ a - 1)) (Nat.gcd 2 (r ^ a - 1) * a * g) →
      r = 2 ∧ a = 1 ∧ x.1 = 1451520 ∧ n = 3) := by decide +kernel

theorem id_D : ∀ x ∈ five5, ∀ r ∈ [2, 3, 5, 7, 17, 31, 127], ∀ n < 6, ∀ a < 22, 4 ≤ n → 1 ≤ a →
    r ^ (a * (n * (n - 1))) ∣ x.1 →
    (Cond5 x ((r ^ a) ^ (n * (n - 1)) * ((r ^ a) ^ n - 1) *
        (∏ i ∈ Icc 1 (n - 1), ((r ^ a) ^ (2 * i) - 1)) / Nat.gcd 4 ((r ^ a) ^ n - 1))
        (Nat.gcd 4 ((r ^ a) ^ n - 1) * a * (if n = 4 then 6 else 2)) →
      r = 2 ∧ a = 1 ∧ x.1 = 174182400 ∧ n = 4) ∧
    (Cond5 x ((r ^ a) ^ (n * (n - 1)) * ((r ^ a) ^ n + 1) *
        (∏ i ∈ Icc 1 (n - 1), ((r ^ a) ^ (2 * i) - 1)) / Nat.gcd 4 ((r ^ a) ^ n + 1))
        (Nat.gcd 4 ((r ^ a) ^ n + 1) * (2 * a) * 1) →
      r = 2 ∧ a = 1 ∧ x.1 = 197406720 ∧ n = 4) := by decide +kernel

theorem id_G : ∀ x ∈ five5, ∀ r ∈ [2, 3, 5, 7, 17, 31, 127], ∀ a < 22, 1 ≤ a →
    (r ^ (a * 6) ∣ x.1 → ∀ g ∈ [1, 2],
      ¬ Cond5 x ((r ^ a) ^ 6 * (((r ^ a) ^ 2 - 1) * ((r ^ a) ^ 6 - 1)) / 1) (1 * a * g)) ∧
    (r ^ (a * 12) ∣ x.1 → ¬ Cond5 x ((r ^ a) ^ 12 * (((r ^ a) ^ 8 + (r ^ a) ^ 4 + 1) * ((r ^ a) ^ 6 - 1) *
      ((r ^ a) ^ 2 - 1)) / 1) (1 * (3 * a) * 1)) ∧
    (¬ r ^ (a * 24) ∣ x.1) := by
  decide +kernel

theorem id_S : ∀ x ∈ five5, (∀ a < 22, 1 ≤ a →
    ¬ Cond5 x ((2 ^ a) ^ 2 * (((2 ^ a) ^ 2 + 1) * (2 ^ a - 1)) / 1) (1 * a * 1)) ∧ ¬ 3 ^ 9 ∣ x.1 ∧
      ¬ 13 ∣ x.1 ∧ ¬ 2 ^ 22 ∣ x.1 := by
  decide +kernel

theorem id_spor : ∀ x ∈ five5, ∀ s : SporadicName, ¬ Cond5 x (sporadicOrder s) (sporadicOut s) := by
  intro x hx s
  revert x
  cases s <;> decide +kernel

theorem id_alt : ∀ x ∈ five5, ¬ 11 ∣ x.1 ∧ ∀ m < 11, 5 ≤ m → m ≠ 6 →
    Cond5 x (m.factorial / 2) 2 → x.1 = 1451520 ∧ m = 9 := by decide +kernel

theorem id_primes : ∀ x ∈ five5,
    x.1 ∣ 2 ^ 30 * 3 ^ 30 * 5 ^ 30 * 7 ^ 30 * 17 ^ 30 * 31 ^ 30 * 127 ^ 30 ∧
      (∀ r ∈ [2, 3, 5, 7, 17, 31, 127], ¬ r ^ 22 ∣ x.1) ∧ x.1 ≠ 0 ∧ 7 ≤ x.2.1 := by decide +kernel

/-- The Lie types with the conditions. -/
theorem id_lie {x : ℕ × ℕ × List ℕ} (hx : x ∈ five5) (d : LieTypeIndex) (hv : d.Valid)
    (h : Cond5 x (lieOrder d) (lieOut d)) :
    d.characteristic = 2 ∧ d.fieldExponent = 1 ∧
      ((x.1 = 20158709760 ∧ ∃ q, d = .A 5 q) ∨ (x.1 = 163849992929280 ∧ ∃ q, d = .A 6 q) ∨
        (x.1 = 197406720 ∧ ∃ q, d = .twistedD 4 q) ∨ (x.1 = 174182400 ∧ ∃ q, d = .D 4 q) ∨
        (x.1 = 1451520 ∧ ∃ q, d = .B 3 q)) := by
  have hr := d.characteristic_prime
  have hs := hv.1
  rw [LieTypeIndex.inStandardRange_iff] at hs
  obtain ⟨p1, p2, p3, -⟩ := id_primes x hx
  obtain ⟨m, hm, -⟩ := lieOrder_form d hv
  have hdv : d.characteristic ^ (d.fieldExponent * lieN d) ∣ x.1 := (Dvd.intro _ hm.symm).trans h.1
  have ha := fieldExponent_pos d
  have hN := lieN_pos d hv
  have hmem : d.characteristic ∈ [2, 3, 5, 7, 17, 31, 127] := by
    have h1 := ((dvd_pow_self d.characteristic (Nat.mul_pos ha hN).ne').trans hdv).trans p1
    have p : ∀ s : ℕ, s.Prime → d.characteristic ∣ s ^ 30 → d.characteristic = s := fun s hs h ↦
      (Nat.prime_dvd_prime_iff_eq hr hs).1 (hr.dvd_of_dvd_pow h)
    simp only [hr.dvd_mul] at h1
    rcases h1 with (((((h | h) | h) | h) | h) | h) | h
    · simp [p 2 (by norm_num) h]
    · simp [p 3 (by norm_num) h]
    · simp [p 5 (by norm_num) h]
    · simp [p 7 (by norm_num) h]
    · simp [p 17 (by norm_num) h]
    · simp [p 31 (by norm_num) h]
    · simp [p 127 (by norm_num) h]
  have hlt : d.fieldExponent * lieN d < 22 := by
    by_contra h4
    exact p2 _ hmem ((pow_dvd_pow _ (by omega)).trans hdv)
  clear hm
  cases d <;> simp only [LieTypeIndex.characteristic, LieTypeIndex.fieldExponent, lieN] at hdv hmem hlt ⊢ <;>
    simp only [lieOrder, inndiagOrder, lieOut, diagNumber, fieldNumber, graphNumber] at h <;>
    (try rw [PrimePower.card_def] at h)
  case A n q =>
    have hf := q.exponent_pos
    have h2 : 1 * 2 ≤ n * (n + 1) := Nat.mul_le_mul hs.1 (by omega)
    have hn : n < 7 := by
      by_contra hn
      have : 7 * 8 ≤ n * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
      have : 1 * 28 ≤ q.exponent * (n * (n + 1) / 2) := Nat.mul_le_mul hf (by omega)
      omega
    have ha' : q.exponent < 22 := by nlinarith [show 1 ≤ n * (n + 1) / 2 by omega]
    obtain ⟨b1, b2, b3⟩ := (id_A x hx _ hmem n hn _ ha' hs.1 hf hdv).1 h
    refine ⟨b1, b2, ?_⟩
    rcases b3 with ⟨b3, rfl⟩ | ⟨b3, rfl⟩
    · exact .inl ⟨b3, q, rfl⟩
    · exact .inr (.inl ⟨b3, q, rfl⟩)
  case twistedA n q =>
    have hf := q.exponent_pos
    have h2 : 2 * 3 ≤ n * (n + 1) := Nat.mul_le_mul hs.1 (by omega)
    have hn : n < 7 := by
      by_contra hn
      have : 7 * 8 ≤ n * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
      have : 1 * 28 ≤ q.exponent * (n * (n + 1) / 2) := Nat.mul_le_mul hf (by omega)
      omega
    have ha' : q.exponent < 22 := by nlinarith [show 1 ≤ n * (n + 1) / 2 by omega]
    exact absurd h (id_A x hx _ hmem n hn _ ha' (by omega) hf hdv).2
  case B n q =>
    have hf := q.exponent_pos
    have h2 : 2 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hs.1 2
    have hn : n < 5 := by
      by_contra hn
      have : 5 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have : 1 * 25 ≤ q.exponent * n ^ 2 := Nat.mul_le_mul hf (by omega)
      omega
    have ha' : q.exponent < 22 := by nlinarith
    have hg : (if n = 2 ∧ q.p = 2 then 2 else 1) ∈ [1, 2] := by split_ifs <;> decide
    obtain ⟨b1, b2, b3, rfl⟩ := id_B x hx _ hmem n hn _ ha' hs.1 hf hdv _ hg h
    exact ⟨b1, b2, .inr (.inr (.inr (.inr ⟨b3, q, rfl⟩)))⟩
  case C n q =>
    exfalso
    have hf := q.exponent_pos
    have h2 : 3 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hs.1 2
    have hn : n < 5 := by
      by_contra hn
      have : 5 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have : 1 * 25 ≤ q.exponent * n ^ 2 := Nat.mul_le_mul hf (by omega)
      omega
    have ha' : q.exponent < 22 := by nlinarith
    obtain ⟨b1, -⟩ := id_B x hx _ hmem n hn _ ha' (by omega) hf hdv 1 (by decide) h
    exact hs.2 b1
  case D n q =>
    have hf := q.exponent_pos
    have h2 : 4 * 3 ≤ n * (n - 1) := Nat.mul_le_mul hs (by omega)
    have hn : n < 6 := by
      by_contra hn
      have : 6 * 5 ≤ n * (n - 1) := Nat.mul_le_mul (by omega) (by omega)
      have : 1 * 30 ≤ q.exponent * (n * (n - 1)) := Nat.mul_le_mul hf (by omega)
      omega
    have ha' : q.exponent < 22 := by nlinarith
    obtain ⟨b1, b2, b3, rfl⟩ := (id_D x hx _ hmem n hn _ ha' hs hf hdv).1 h
    exact ⟨b1, b2, .inr (.inr (.inr (.inl ⟨b3, q, rfl⟩)))⟩
  case twistedD n q =>
    have hf := q.exponent_pos
    have h2 : 4 * 3 ≤ n * (n - 1) := Nat.mul_le_mul hs (by omega)
    have hn : n < 6 := by
      by_contra hn
      have : 6 * 5 ≤ n * (n - 1) := Nat.mul_le_mul (by omega) (by omega)
      have : 1 * 30 ≤ q.exponent * (n * (n - 1)) := Nat.mul_le_mul hf (by omega)
      omega
    have ha' : q.exponent < 22 := by nlinarith
    obtain ⟨b1, b2, b3, rfl⟩ := (id_D x hx _ hmem n hn _ ha' hs hf hdv).2 h
    exact ⟨b1, b2, .inr (.inr (.inl ⟨b3, q, rfl⟩))⟩
  case G2 q =>
    have hg : (if q.p = 3 then 2 else 1) ∈ [1, 2] := by split_ifs <;> decide
    exact absurd h ((id_G x hx _ hmem q.exponent (by omega) q.exponent_pos).1 hdv _ hg)
  case trialityD4 q =>
    exact absurd h ((id_G x hx _ hmem q.exponent (by omega) q.exponent_pos).2.1 hdv)
  case suzuki m =>
    exact absurd h ((id_S x hx).1 (2 * m + 1) (by omega) (by omega))
  case reeG2 m =>
    have : 1 ≤ m := hs
    exact absurd ((pow_dvd_pow 3 (by omega)).trans hdv) (id_S x hx).2.1
  case reeF4 m => have : 1 ≤ m := hs; omega
  case tits => exact absurd ((by norm_num : 13 ∣ 17971200 / 1).trans h.1) (id_S x hx).2.2.1
  all_goals rename_i q; have := q.exponent_pos; omega

theorem iii_6_identify : III_6_identify := by
  intro hC hO hS hOut d hd T _ hT hdvd hu hpart
  haveI := hT.1
  haveI := hT.2.1
  -- the entry of the list
  obtain ⟨x, hx, x1, x2, x3⟩ : ∃ x ∈ five5, x.1 = lieOrder d.val ∧ x.2.1 = smallU d.val ∧
      ∀ r ∈ x.2.2, ∃ p v, p.Prime ∧ p ≠ 2 ∧ r = p ^ v ∧ r ∣ x.1 := by
    have pp : ∀ x ∈ five5, ∀ r ∈ x.2.2, ∃ p v, p.Prime ∧ p ≠ 2 ∧ r = p ^ v ∧ r ∣ x.1 := by
      intro x hx r hr
      have h1 : r ∈ [3 ^ 4, 3 ^ 5, 5, 5 ^ 2, 7, 7 ^ 2, 17, 31, 127] :=
        (by decide +kernel : ∀ x ∈ five5, ∀ r ∈ x.2.2,
          r ∈ [3 ^ 4, 3 ^ 5, 5, 5 ^ 2, 7, 7 ^ 2, 17, 31, 127]) x hx r hr
      have h2 : r ∣ x.1 := (by decide +kernel : ∀ x ∈ five5, ∀ r ∈ x.2.2, r ∣ x.1) x hx r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with h | h | h | h | h | h | h | h | h
      · exact ⟨3, 4, by norm_num, by norm_num, h, h2⟩
      · exact ⟨3, 5, by norm_num, by norm_num, h, h2⟩
      · exact ⟨5, 1, by norm_num, by norm_num, by rw [h]; norm_num, h2⟩
      · exact ⟨5, 2, by norm_num, by norm_num, h, h2⟩
      · exact ⟨7, 1, by norm_num, by norm_num, by rw [h]; norm_num, h2⟩
      · exact ⟨7, 2, by norm_num, by norm_num, h, h2⟩
      · exact ⟨17, 1, by norm_num, by norm_num, by rw [h]; norm_num, h2⟩
      · exact ⟨31, 1, by norm_num, by norm_num, by rw [h]; norm_num, h2⟩
      · exact ⟨127, 1, by norm_num, by norm_num, by rw [h]; norm_num, h2⟩
    have mk : ∀ x ∈ five5, x.1 = lieOrder d.val → x.2.1 = smallU d.val → _ := fun x hx h1 h2 ↦
      (⟨x, hx, h1, h2, pp x hx⟩ : ∃ x ∈ five5, x.1 = lieOrder d.val ∧ x.2.1 = smallU d.val ∧
        ∀ r ∈ x.2.2, ∃ p v, p.Prime ∧ p ≠ 2 ∧ r = p ^ v ∧ r ∣ x.1)
    rcases five_cases hd with ⟨q, -, -, h1, h2⟩ | ⟨q, -, -, h1, h2⟩ | ⟨q, -, -, h1, h2⟩ |
      ⟨q, -, -, h1, h2⟩ | ⟨q, -, -, h1, h2⟩
    · exact mk (20158709760, 31, [3 ^ 4, 5, 7 ^ 2, 31]) (by simp [five5]) h1.symm h2.symm
    · exact mk (163849992929280, 127, [3 ^ 4, 5, 7 ^ 2, 31, 127]) (by simp [five5]) h1.symm h2.symm
    · exact mk (197406720, 17, [3 ^ 4, 5, 7, 17]) (by simp [five5]) h1.symm h2.symm
    · exact mk (174182400, 7, [3 ^ 5, 5 ^ 2, 7]) (by simp [five5]) h1.symm h2.symm
    · exact mk (1451520, 7, [3 ^ 4, 5, 7]) (by simp [five5]) h1.symm h2.symm
  have hcond : ∀ t, (Inn T).index = t → Cond5 x (Nat.card T) t := by
    rintro t rfl
    refine ⟨x1 ▸ hdvd, x2 ▸ hu, fun r hr ↦ ?_⟩
    obtain ⟨p, v, hp, hp2, rfl, hrx⟩ := x3 r hr
    refine Dvd.dvd.trans ?_ (hpart p hp hp2)
    rw [← x1]
    exact pow_dvd_rPart hp (id_primes x hx).2.2.1 hrx
  rcases hC T with ⟨h, -⟩ | ⟨m, hm, ⟨e⟩⟩ | ⟨d', ⟨e⟩⟩ | ⟨s, hs⟩
  · obtain ⟨a, b, hab⟩ := hT.2.2
    exact absurd ((IsCyclic.commGroup (α := T)).mul_comm a b) hab
  · right
    have hc2 : 2 * Nat.card T = m.factorial := by
      rw [Nat.card_congr e.toEquiv]; exact two_mul_card_Alt m (by omega)
    obtain ⟨a11, aa⟩ := id_alt x hx
    have hm11 : m < 11 := by
      by_contra h
      have h3 : 11 ∣ 2 * Nat.card T := hc2 ▸ Nat.dvd_factorial (by norm_num) (by omega)
      have h4 : 11 ∣ Nat.card T := (Nat.Coprime.dvd_mul_left (by norm_num)).1 h3
      exact a11 (h4.trans (hcond _ rfl).1)
    have hm6 : m ≠ 6 := by
      rintro rfl
      have h3 : Nat.card T = 360 := by
        have : (6 : ℕ).factorial = 720 := rfl
        omega
      have h4 := (hcond _ rfl).2.1
      have h5 := (id_primes x hx).2.2.2
      have h6 : ∀ x ∈ five5, ¬ x.2.1 ∣ 360 := by decide +kernel
      exact h6 x hx (h3 ▸ h4)
    have h1 := hcond 2 (by rw [index_Inn_congr e, hOut.2 m hm, if_neg hm6])
    rw [show Nat.card T = m.factorial / 2 by omega] at h1
    obtain ⟨b1, rfl⟩ := aa m hm11 hm hm6 h1
    refine ⟨?_, ⟨e⟩⟩
    rcases five_cases hd with ⟨q, -, -, h1, h2⟩ | ⟨q, -, -, h1, h2⟩ | ⟨q, -, -, h1, h2⟩ |
      ⟨q, -, -, h1, h2⟩ | ⟨q, h, -, h1, h2⟩
    · omega
    · omega
    · omega
    · omega
    · exact ⟨q, h⟩
  · left
    have h1 := hcond (lieOut d'.val) (by rw [index_Inn_congr e, out_index hOut d'])
    rw [Nat.card_congr e.toEquiv, hO d'] at h1
    obtain ⟨b1, b2, b3⟩ := id_lie hx d'.val d'.2 h1
    have hdd : d'.val = d.val := by
      have fin : ∀ q q' : PrimePower, q'.card = 2 → q.p = 2 → q.exponent = 1 → q = q' := by
        intro q q' h h1 h2
        obtain ⟨h3, h4⟩ := p_two h
        exact PP_ext (h1.trans h3.symm) (h2.trans h4.symm)
      rcases b3 with ⟨b3, q, hq⟩ | ⟨b3, q, hq⟩ | ⟨b3, q, hq⟩ | ⟨b3, q, hq⟩ | ⟨b3, q, hq⟩ <;>
        rw [hq] at b1 b2 <;>
        simp only [LieTypeIndex.characteristic, LieTypeIndex.fieldExponent] at b1 b2 <;>
        rcases five_cases hd with ⟨q', h, h2, h1, -⟩ | ⟨q', h, h2, h1, -⟩ | ⟨q', h, h2, h1, -⟩ |
          ⟨q', h, h2, h1, -⟩ | ⟨q', h, h2, h1, -⟩ <;>
        first
          | (exfalso; omega)
          | rw [hq, h, fin q q' h2 b1 b2]
    have hdd' : d' = d := Subtype.ext hdd
    subst hdd'
    exact ⟨e⟩
  · exfalso
    have h1 := hcond _ hs.2.1
    rw [hs.1] at h1
    exact id_spor x hx s h1

theorem iii_TheoremA' : III_TheoremA' := by
  intro hC hO hS hOut hCA hFT hF d hd G _ hG
  haveI := finite_lie hO d
  haveI := InCl.finite hG
  obtain ⟨-, ⟨k, hk⟩, h2, h3⟩ := iii_6_radical hO hS hFT hF hCA d hd G hG
  obtain ⟨hT, j, hj, hjd⟩ := index_gen h2
  have hcG : Nat.card (Rbar G) * Nat.card (solvableRadical G) = lieOrder d.val := by
    rw [← hO d, ← hG.1, ← Subgroup.card_eq_card_quotient_mul_card_subgroup]
  rw [hj, hk] at hcG
  have hpos := lieOrder_pos' d.val d.2
  haveI := hT.1
  have hid := iii_6_identify hC hO hS hOut d hd (Soc G) hT ⟨j * 2 ^ k, by rw [← hcG]; ring⟩ h3 (by
    intro r hr hr2
    have h4 : rPart r (lieOrder d.val) ∣ Nat.card (Soc G) * j * 2 ^ k := by
      rw [hcG]; exact rPart_dvd _ _
    refine (Nat.Coprime.dvd_of_dvd_mul_right ?_ h4).trans (Nat.mul_dvd_mul_left _ hjd)
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes hr Nat.prime_two).2 hr2))
  rcases hid with ⟨⟨e⟩⟩ | ⟨⟨q, hq⟩, ⟨e⟩⟩
  · have hsoc : Nat.card (Soc G) = lieOrder d.val := by rw [← hO d, Nat.card_congr e.toEquiv]
    rw [hsoc, mul_assoc] at hcG
    have h5 : j * 2 ^ k = 1 := Nat.eq_of_mul_eq_mul_left hpos (by rw [hcG, mul_one])
    have hj1 : j = 1 := Nat.eq_one_of_mul_eq_one_right h5
    have hk1 : 2 ^ k = 1 := Nat.eq_one_of_mul_eq_one_left h5
    rw [hj1, mul_one] at hj
    have hK : solvableRadical G = ⊥ := Subgroup.card_eq_one.1 (hk.trans hk1)
    haveI := (solvableRadicalSpec G).1
    have htop : Subgroup.socle (Rbar G) = ⊤ := Subgroup.eq_top_of_card_eq _ hj.symm
    exact ⟨((rbarEquiv hK).symm.trans
      (Subgroup.topEquiv.symm.trans (MulEquiv.subgroupCongr htop.symm))).trans e⟩
  · -- `T = A_9`, `S = Sp_6(2)`
    exfalso
    have hdat : lieOrder d.val = 1451520 ∧ smallU d.val = 7 := by
      rcases five_cases hd with ⟨q, h, -⟩ | ⟨q, h, -⟩ | ⟨q, h, -⟩ | ⟨q, h, -⟩ | ⟨q, -, -, h1, h2⟩
      · rw [hq] at h; cases h
      · rw [hq] at h; cases h
      · rw [hq] at h; cases h
      · rw [hq] at h; cases h
      · exact ⟨h1, h2⟩
    obtain ⟨hdo, hdu⟩ := hdat
    have hc2 : 2 * Nat.card (Soc G) = (9 : ℕ).factorial := by
      rw [Nat.card_congr e.toEquiv]; exact two_mul_card_Alt 9 (by norm_num)
    have hcT : Nat.card (Soc G) = 181440 := by
      have : (9 : ℕ).factorial = 362880 := rfl
      omega
    rw [hcT, hdo, mul_assoc] at hcG
    have h8 : j * 2 ^ k = 8 := by omega
    rw [index_Inn_congr e, hOut.2 9 (by norm_num), if_neg (by norm_num)] at hjd
    obtain ⟨s1, s2, s3, -, -⟩ := iii_adjacency_small hO hS d (.inl hd)
    rw [hdu] at s1 s2 s3
    have hn : Nonadjacent G 2 7 := InCl.nonadjacent hG (s3.nonadj s1 Nat.prime_two (by norm_num))
    have h7G : 7 ∣ Nat.card G := hG.1 ▸ s2
    have h7K : ¬ 7 ∣ Nat.card (solvableRadical G) := by
      rw [hk]; intro h
      have := (Nat.prime_dvd_prime_iff_eq s1 Nat.prime_two).1 (s1.dvd_of_dvd_pow h); omega
    have hk0 : k ≠ 0 := by
      rintro rfl
      have := Nat.le_of_dvd two_pos hjd
      omega
    have hKne : solvableRadical G ≠ ⊥ := by
      intro h
      rw [h, Subgroup.card_bot] at hk
      exact hk0 ((Nat.pow_eq_one.1 hk.symm).resolve_left (by norm_num))
    obtain ⟨-, hKs, -⟩ := solvableRadicalSpec G
    obtain ⟨V, hV, hVK⟩ := Subgroup.exists_isMinimalNormal_le hKne
    haveI := hV.normal
    haveI := hKs
    haveI : Group.IsSolvable V := Group.isSolvable_of_isSolvable_injective (inclusion_injective hVK)
    obtain ⟨r, hr, m, ⟨f⟩⟩ := hV.exists_prime_mulEquiv_pi_zmod
    haveI := Fact.mk hr
    have hc : Nat.card V = r ^ m := by
      rw [Nat.card_congr f.toEquiv, Nat.card_fun]
      simp [Nat.card_congr Multiplicative.toAdd]
    have hm : m ≠ 0 := by
      rintro rfl
      exact hV.ne_bot (Subgroup.card_eq_one.1 (by simpa using hc))
    have hVd : r ^ m ∣ 2 ^ k := by rw [← hc, ← hk]; exact Subgroup.card_dvd_of_le hVK
    have hr2 : r = 2 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1
      (hr.dvd_of_dvd_pow ((dvd_pow_self r hm).trans hVd))
    subst hr2
    have hmk := (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 hVd
    have hk3 : k ≤ 3 := by
      by_contra h
      have : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right two_pos (by omega)
      have : 1 ≤ j := Nat.pos_of_ne_zero (by rintro rfl; omega)
      nlinarith
    have h3m := iii_L5 G 2 7 Nat.prime_two s1 (by norm_num) h7G hn V ⊥ hV.normal inferInstance bot_le
      (by rw [Subgroup.card_bot]; norm_num) m (by rw [relIndex_bot_left, hc])
    have h3m' : 3 ∣ m := by
      have := ord_seven
      rw [show ((2 : ℕ) : ZMod 7) = 2 by norm_num, this] at h3m
      exact h3m
    obtain rfl : m = 3 := by omega
    obtain ⟨ρ, hρ⟩ := exists_hom_GL V f
    have hC' : centralizer (V : Set G) ≤ solvableRadical G := by
      intro g hg
      refine iii_centralizer G h2 2 7 Nat.prime_two s1 (hdu ▸ h3) h7K hn V ⊥ hV.normal
        inferInstance hV.ne_bot.bot_lt hVK 3 (by rw [relIndex_bot_left, hc]) g fun a ha ↦ ?_
      rw [Subgroup.mem_bot, mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
      exact (mem_centralizer_iff.1 hg a ha).symm
    haveI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    have h5G : 5 ∣ Nat.card G := by rw [hG.1, hO d, hdo]; norm_num
    obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' 5 h5G
    have hGL : Nat.card (GL (Fin 3) (ZMod 2)) = 168 := by rw [card_GL]; decide +kernel
    have h9 : orderOf (ρ y) ∣ 5 := hy ▸ orderOf_map_dvd ρ y
    have h10 : orderOf (ρ y) ∣ 168 := hGL ▸ orderOf_dvd_natCard _
    have h11 : orderOf (ρ y) = 1 := Nat.dvd_one.1 (Nat.dvd_gcd h9 h10)
    have h12 : y ∈ solvableRadical G := hC' (hρ ▸ MonoidHom.mem_ker.2 (orderOf_eq_one_iff.1 h11))
    have h13 : 5 ∣ 2 ^ k := by
      rw [← hk, ← hy, ← Subgroup.orderOf_mk y h12]; exact orderOf_dvd_natCard _
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five Nat.prime_two).1 (Nat.prime_five.dvd_of_dvd_pow h13)
    omega

end Kourovka.Blueprint
