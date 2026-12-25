import KourovkaLean.Blueprint.TextE
import KourovkaLean.TrackB.IV.PowerNum
import KourovkaLean.TrackD.BFive

/-!
# TEXT E, numbers: `E_1_num`, `E_2_num`

`q = a + 1` for `G2`, `3D4`; `3^m = s + 1`, `q = 3(s+1)²` for `2G2`.
-/

namespace Kourovka.Blueprint.TG

open Allowed TD
open TauCeti (LieTypeIndex PrimePower)

theorem q_form {q : PrimePower} (h : q.p ≠ 2) : ∃ a, q.card = a + 1 ∧ a % 2 = 0 ∧ 2 ≤ a := by
  have h1 := odd_card h
  have h2 := three_le_card h
  exact ⟨q.card - 1, by omega, by omega, by omega⟩

theorem p_ge {q : PrimePower} (h : q.p ≠ 2) : 3 ≤ q.p := by have := q.prime_p.two_le; omega

/-- `q`, `√(3q)` for `2G2`. -/
theorem s_form {m : ℕ} (hm : 1 ≤ m) : ∃ s, s + 1 = 3 ^ m ∧ s % 2 = 0 ∧ 2 ≤ s ∧ (s + 1) % 3 = 0 ∧
    3 ^ (2 * m + 1) = 3 * (s + 1) ^ 2 ∧ 3 ^ (m + 1) = 3 * (s + 1) := by
  have h1 : 3 ^ 1 ≤ 3 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have h2 : 3 ^ m % 2 = 1 := by rw [Nat.pow_mod]; norm_num
  have h3 : 3 ^ m % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 (by omega))
  refine ⟨3 ^ m - 1, by omega, by omega, by omega, ?_, ?_, ?_⟩
  · rw [Nat.sub_add_cancel (by omega)]; exact h3
  · rw [Nat.sub_add_cancel (by omega)]; ring
  · rw [Nat.sub_add_cancel (by omega)]; ring

/-- the numbers of `2G2` -/
theorem data_R {m s : ℕ} (h1 : 3 ^ (2 * m + 1) = 3 * (s + 1) ^ 2) (h2 : 3 ^ (m + 1) = 3 * (s + 1)) :
    3 ^ (2 * m + 1) + 3 ^ (m + 1) + 1 = 3 * s ^ 2 + 9 * s + 7 ∧
    3 ^ (2 * m + 1) + 1 - 3 ^ (m + 1) = 3 * s ^ 2 + 3 * s + 1 ∧
    lieOrder (.reeG2 m) = (3 * (s + 1) ^ 2) ^ 3 * ((3 * s ^ 2 + 6 * s + 2) * (3 * s ^ 2 + 6 * s + 4)) *
      ((3 * s ^ 2 + 9 * s + 7) * (3 * s ^ 2 + 3 * s + 1)) := by
  refine ⟨by rw [h1, h2]; ring, ?_, ?_⟩
  · rw [h1, h2]
    have : 3 * (s + 1) ^ 2 = 3 * s ^ 2 + 3 * s + 3 * (s + 1) := by ring
    omega
  · rw [TB4.order_eq rfl, inndiagOrder, h1]
    have e : 3 * (s + 1) ^ 2 - 1 = 3 * s ^ 2 + 6 * s + 2 := by
      have : 3 * (s + 1) ^ 2 = 3 * s ^ 2 + 6 * s + 2 + 1 := by ring
      omega
    rw [e]; ring

section
variable {r : ℕ} [hr : Fact r.Prime] {s : ℕ}

theorem r_dvd_six (h : (6 : ZMod r) = 0) : r = 2 ∨ r = 3 := by
  have h1 : ((6 : ℕ) : ZMod r) = 0 := by exact_mod_cast h
  have h2 : r ∣ 2 * 3 := (ZMod.natCast_eq_zero_iff _ _).1 h1
  rcases hr.out.dvd_mul.1 h2 with h | h
  · exact .inl ((Nat.prime_dvd_prime_iff_eq hr.out Nat.prime_two).1 h)
  · exact .inr ((Nat.prime_dvd_prime_iff_eq hr.out Nat.prime_three).1 h)

/-- `q ± √(3q) + 1`, `x = ±1`, is prime to `q`, to `q - 1`, and up to 3 to `q + 1`. -/
theorem ree_cop {c : ℕ} (hc : c = 3 * s ^ 2 + 9 * s + 7 ∨ c = 3 * s ^ 2 + 3 * s + 1) (h : r ∣ c) :
    (¬ r ∣ 3 * (s + 1) ^ 2) ∧ (¬ r ∣ 3 * s ^ 2 + 6 * s + 2) ∧ (r ∣ 3 * s ^ 2 + 6 * s + 4 → r = 3) := by
  have h1 := TB4.cst h
  have hm : (((3 * s ^ 2 + 9 * s + 7 : ℕ) : ZMod r)) * ((3 * s ^ 2 + 3 * s + 1 : ℕ) : ZMod r) = 0 := by
    rcases hc with hc | hc <;> rw [hc] at h1 <;> rw [h1] <;> ring
  push_cast at hm
  refine ⟨fun h2 ↦ ?_, fun h2 ↦ ?_, fun h2 ↦ ?_⟩
  · have h3 := TB4.cst h2; push_cast at h3
    exact TB4.no1 (r := r) (by linear_combination hm - (3 * ((s : ZMod r) + 1) ^ 2 - 1) * h3)
  · have h3 := TB4.cst h2; push_cast at h3
    exact TB4.no1 (r := r) (by linear_combination hm - (3 * ((s : ZMod r) + 1) ^ 2) * h3)
  · have h3 := TB4.cst h2; push_cast at h3
    exact TB4.three_of (by linear_combination hm - (3 * ((s : ZMod r) + 1) ^ 2 - 2) * h3)

theorem ree_pm (h1 : r ∣ 3 * s ^ 2 + 9 * s + 7) (h2 : r ∣ 3 * s ^ 2 + 3 * s + 1) : r = 2 ∨ r = 3 := by
  have h3 := TB4.cst h1; have h4 := TB4.cst h2
  push_cast at h3 h4
  have h5 : (6 * ((s : ZMod r) + 1)) = 0 := by linear_combination h3 - h4
  -- `r ∣ s + 1` is impossible
  exact r_dvd_six (by linear_combination 6 * h4 - (3 * (s : ZMod r)) * h5)
end

/-- The conclusion of `E_1_num` for one `c`. -/
theorem e_fin {N c R p e B : ℕ} (h2 : N = R * c) (o2 : c % 2 = 1) (o3 : c % 3 ≠ 0) (hc : e + 1 ≤ c)
    (hB : c < B) (hp : ∀ t : ℕ, t.Prime → t ∣ c → t ∣ p → False)
    (hR : ∀ t : ℕ, t.Prime → t ≠ 3 → t ∣ c → t ∣ R → False) :
    c.Coprime (6 * p) ∧ c ∣ N ∧ c.Coprime (N / c) ∧ e + 1 ≤ c ∧ c < B := by
  have h3 : ∀ t : ℕ, t.Prime → t ∣ c → t ≠ 3 := by rintro t - h rfl; omega
  refine ⟨Nat.coprime_of_dvd fun t ht h1 h4 ↦ ?_, h2 ▸ dvd_mul_left _ _, ?_, hc, hB⟩
  · rcases ht.dvd_mul.1 h4 with h | h
    · have h5 : t ∣ 2 * 3 := h
      rcases ht.dvd_mul.1 h5 with h | h
      · rw [(Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).1 h] at h1; omega
      · exact h3 t ht h1 ((Nat.prime_dvd_prime_iff_eq ht Nat.prime_three).1 h)
    · exact hp t ht h1 h
  · rw [h2]
    exact TB4.cop_of (fun t ht h1 h4 ↦ hR t ht (h3 t ht h1) h1 h4) (by omega)

theorem p_dvd_q {q : PrimePower} {t : ℕ} (h : t ∣ q.p) : t ∣ q.card := h.trans (p_dvd_card q)

/-- `a ≡ 0, 1, 2` modulo 3. -/
theorem mod_three (a : ℕ) : (a % 3 = 0 ∧ a ^ 2 % 3 = 0) ∨ (a % 3 = 1 ∧ a ^ 2 % 3 = 1) ∨
    (a % 3 = 2 ∧ a ^ 2 % 3 = 1) := by
  have h : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  rcases h with h | h | h <;> simp [h, Nat.pow_mod]

theorem h_mod {a : ℕ} (he : a % 2 = 0) : (a ^ 4 + 4 * a ^ 3 + 5 * a ^ 2 + 2 * a + 1) % 2 = 1 ∧
    (a ^ 4 + 4 * a ^ 3 + 5 * a ^ 2 + 2 * a + 1) % 3 ≠ 0 := by
  constructor
  · rw [Nat.add_mod, Nat.add_mod (a ^ 4 + 4 * a ^ 3 + 5 * a ^ 2), Nat.add_mod (a ^ 4 + 4 * a ^ 3),
      Nat.add_mod (a ^ 4), Nat.mul_mod 4, Nat.mul_mod 5, Nat.mul_mod 2, Nat.pow_mod a 4,
      Nat.pow_mod a 2, he]
    norm_num
  · have h : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    rw [Nat.add_mod, Nat.add_mod (a ^ 4 + 4 * a ^ 3 + 5 * a ^ 2), Nat.add_mod (a ^ 4 + 4 * a ^ 3),
      Nat.add_mod (a ^ 4), Nat.mul_mod 4, Nat.mul_mod 5, Nat.mul_mod 2, Nat.pow_mod a 4,
      Nat.pow_mod a 3, Nat.pow_mod a 2]
    rcases h with h | h | h <;> rw [h] <;> norm_num <;> omega

theorem e_1_num : E_1_num := by
  intro d hd
  cases d <;> simp only [InE] at hd
  case G2 q =>
    obtain ⟨a, ha, he, h2a⟩ := q_form hd
    obtain ⟨-, h5⟩ := TB4.data_G ha
    have o2 : a ^ 2 % 2 = 0 := by rw [Nat.pow_mod, he]
    refine ⟨?_, ?_, ?_⟩
    · by_cases h : q.card % 3 = 1
      · exact ⟨_, .inr ⟨by omega, rfl⟩⟩
      · exact ⟨_, .inl ⟨h, rfl⟩⟩
    · rw [h5]
      exact ((Nat.even_iff.2 o2).mul_right _ |>.mul_left _).mul_right _
    · intro c hc
      rw [show (if topM (.G2 q) = 12 then 4 else 3) = 3 from rfl]
      simp only [eAut, LieTypeIndex.fieldOrder_G2, LieTypeIndex.characteristic_G2]
      have hq3 : (a + 1) ^ 3 = a ^ 3 + 3 * a ^ 2 + 3 * a + 1 := by ring
      have ha3 : 2 * a ^ 2 ≤ a ^ 3 := by rw [pow_succ a 2, mul_comm]; exact Nat.mul_le_mul_left _ h2a
      have ha2 : 2 * a ≤ a ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ h2a
      rcases hc with ⟨h3, rfl⟩ | ⟨h3, rfl⟩
      · rw [ha] at h3 ⊢
        rw [TB4.tri_c]
        have hm := mod_three a
        refine e_fin (R := (a + 1) ^ 6 * (a ^ 2 * (a + 2) ^ 2) * (a ^ 2 + a + 1)) (by rw [h5]; ring)
          (by omega) (by omega) (by omega) (by omega) (fun t ht h1 h4 ↦ ?_) fun t ht ht3 h1 h4 ↦ ?_
        · exact TB4.no_q ht (ha ▸ p_dvd_q h4) h1 (M := a + 2) (by ring)
        · haveI := Fact.mk ht
          rcases ht.dvd_mul.1 h4 with h | h
          · rcases ht.dvd_mul.1 h with h | h
            · exact TB4.no_q ht (TB4.dvd_pow' ht h) h1 (M := a + 2) (by ring)
            rcases ht.dvd_mul.1 h with h | h
            · exact ht3 (TB4.ac (TB4.dvd_pow' ht h) h1)
            · exact TB4.bc (TB4.dvd_pow' ht h) h1
          · obtain rfl := TB4.ce h1 h; omega
      · rw [ha] at h3 ⊢
        rw [TB4.tri_e]
        have hm := mod_three a
        refine e_fin (R := (a + 1) ^ 6 * (a ^ 2 * (a + 2) ^ 2) * (a ^ 2 + 3 * a + 3)) (by rw [h5]; ring)
          (by omega) (by omega) (by omega) (by omega) (fun t ht h1 h4 ↦ ?_) fun t ht ht3 h1 h4 ↦ ?_
        · exact TB4.no_q ht (ha ▸ p_dvd_q h4) h1 (M := a) (by ring)
        · haveI := Fact.mk ht
          rcases ht.dvd_mul.1 h4 with h | h
          · rcases ht.dvd_mul.1 h with h | h
            · exact TB4.no_q ht (TB4.dvd_pow' ht h) h1 (M := a) (by ring)
            rcases ht.dvd_mul.1 h with h | h
            · exact TB4.ae (TB4.dvd_pow' ht h) h1
            · exact ht3 (TB4.be (TB4.dvd_pow' ht h) h1)
          · obtain rfl := TB4.ce h h1; omega
  case trialityD4 q =>
    obtain ⟨a, ha, he, h2a⟩ := q_form hd
    obtain ⟨-, h5⟩ := TB4.data_D ha
    have o2 : a ^ 2 % 2 = 0 := by rw [Nat.pow_mod, he]
    refine ⟨⟨_, rfl⟩, ?_, ?_⟩
    · rw [h5]
      exact (((Nat.even_iff.2 o2).mul_right _ |>.mul_right _).mul_left _).mul_right _
    · rintro c rfl
      rw [show (if topM (.trialityD4 q) = 12 then 4 else 3) = 4 from rfl]
      simp only [eAut, LieTypeIndex.fieldOrder_trialityD4, LieTypeIndex.characteristic_trialityD4]
      rw [ha, TB4.tri_h]
      obtain ⟨m2, m3⟩ := h_mod he
      have hq4 : (a + 1) ^ 4 = a ^ 4 + 4 * a ^ 3 + 6 * a ^ 2 + 4 * a + 1 := by ring
      have ha2 : 2 * a ≤ a ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ h2a
      have hq : ∀ t : ℕ, t.Prime → t ∣ a ^ 4 + 4 * a ^ 3 + 5 * a ^ 2 + 2 * a + 1 → t ∣ a + 1 → False :=
        fun t ht h1 h4 ↦ TB4.no_q ht h4 h1 (M := (a + 1) ^ 3 - (a + 1)) (by
          have : (a + 1) ^ 3 = a ^ 3 + 3 * a ^ 2 + 2 * a + (a + 1) := by ring
          rw [this, Nat.add_sub_cancel]; ring)
      refine e_fin h5 m2 m3 (by omega) (by omega)
        (fun t ht h1 h4 ↦ hq t ht h1 (ha ▸ p_dvd_q h4)) fun t ht ht3 h1 h4 ↦ ?_
      haveI := Fact.mk ht
      have t2 : t ≠ 2 := by rintro rfl; omega
      rcases ht.dvd_mul.1 h4 with h | h
      · exact hq t ht h1 (TB4.dvd_pow' ht h)
      rcases ht.dvd_mul.1 h with h | h
      · rcases ht.dvd_mul.1 h with h | h
        · exact TB4.ah (TB4.dvd_pow' ht h) h1
        · exact TB4.bh (TB4.dvd_pow' ht h) h1
      · rcases ht.dvd_mul.1 h with h | h
        · exact t2 (TB4.ch (TB4.dvd_pow' ht h) h1)
        · exact t2 (TB4.eh (TB4.dvd_pow' ht h) h1)
  case reeG2 m =>
    obtain ⟨s, -, he, h2s, hs3, e1, e2⟩ := s_form hd
    obtain ⟨d1, d2, h5⟩ := data_R e1 e2
    have o2 : s ^ 2 % 2 = 0 := by rw [Nat.pow_mod, he]
    have hs2 : 2 * s ≤ s ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ h2s
    refine ⟨⟨_, .inl rfl⟩, ?_, ?_⟩
    · rw [h5]
      exact ((Nat.even_iff.2 (by omega : (3 * s ^ 2 + 6 * s + 2) % 2 = 0)).mul_right _ |>.mul_left _).mul_right _
    · intro c hc
      rw [show (if topM (.reeG2 m) = 12 then 4 else 3) = 3 from rfl]
      simp only [eAut, LieTypeIndex.fieldOrder_reeG2, LieTypeIndex.characteristic_reeG2]
      have hc' : c = 3 * s ^ 2 + 9 * s + 7 ∨ c = 3 * s ^ 2 + 3 * s + 1 := by
        rcases hc with h | h
        · exact .inl (h.trans d1)
        · exact .inr (h.trans d2)
      have hB : c < (3 ^ (2 * m + 1)) ^ 3 := by
        have h27 : 27 ≤ 3 * (s + 1) ^ 2 := by nlinarith
        have h1 : c ≤ 3 * (3 * (s + 1) ^ 2) := by
          have : 3 * (3 * (s + 1) ^ 2) = 9 * s ^ 2 + 18 * s + 9 := by ring
          rcases hc' with rfl | rfl <;> omega
        rw [e1]
        generalize 3 * (s + 1) ^ 2 = x at h27 h1
        have : x ^ 3 = x * x * x := by ring
        nlinarith
      have hp : ∀ t : ℕ, t.Prime → t ∣ c → t ∣ 3 → False := fun t ht h1 h4 ↦ by
        rw [(Nat.prime_dvd_prime_iff_eq ht Nat.prime_three).1 h4] at h1; omega
      obtain ⟨c', hcc', hpr⟩ : ∃ c', (c' = 3 * s ^ 2 + 9 * s + 7 ∨ c' = 3 * s ^ 2 + 3 * s + 1) ∧
          (3 * s ^ 2 + 9 * s + 7) * (3 * s ^ 2 + 3 * s + 1) = c' * c ∧
          ∀ t : ℕ, t.Prime → t ∣ c → t ∣ c' → t = 2 ∨ t = 3 := by
        rcases hc' with h | h
        · refine ⟨_, .inr rfl, by rw [h]; ring, fun t ht h1 h4 ↦ ?_⟩
          haveI := Fact.mk ht
          exact ree_pm (h ▸ h1) h4
        · refine ⟨_, .inl rfl, by rw [h], fun t ht h1 h4 ↦ ?_⟩
          haveI := Fact.mk ht
          exact ree_pm h4 (h ▸ h1)
      refine e_fin (R := (3 * (s + 1) ^ 2) ^ 3 * ((3 * s ^ 2 + 6 * s + 2) * (3 * s ^ 2 + 6 * s + 4)) * c')
        (by rw [h5, hpr.1]; ring) (by omega) (by omega) (by omega) hB hp fun t ht ht3 h1 h4 ↦ ?_
      haveI := Fact.mk ht
      obtain ⟨g1, g2, g3⟩ := ree_cop hc' h1
      rcases ht.dvd_mul.1 h4 with h | h
      · rcases ht.dvd_mul.1 h with h | h
        · exact g1 (ht.dvd_of_dvd_pow h)
        rcases ht.dvd_mul.1 h with h | h
        · exact g2 h
        · exact ht3 (g3 h)
      · rcases hpr.2 t ht h1 h with rfl | rfl
        · omega
        · exact ht3 rfl

/-! ### `E_2_num` -/

theorem ord_dvd_exp {p k c u : ℕ} (hp : 1 ≤ p) (hu : u ∣ c) (h : p ^ k ≡ 1 [MOD c]) :
    orderOf (p : ZMod u) ∣ k := by
  refine orderOf_dvd_of_pow_eq_one ?_
  have := (ZMod.natCast_eq_natCast_iff _ _ _).2 (h.of_dvd hu)
  exact_mod_cast this

/-- a prime with `ord_u(p) = 6f` divides `q² - q + 1`; `q = a + 1`. -/
theorem zs6 {p f a : ℕ} (hp : 3 ≤ p) (hf : 1 ≤ f) (ha : p ^ f = a + 1) :
    ∃ u, u.Prime ∧ orderOf (p : ZMod u) = f * 6 ∧ u ∣ a ^ 2 + a + 1 := by
  obtain ⟨u, hu, ho⟩ := exists_primitive_prime hp (m := f * 6) (by omega)
  refine ⟨u, hu, ho, ?_⟩
  have h1 := dp (p := p) (h := f) (i := 3) hu ho (by omega)
  rw [ha, show (a + 1) ^ 3 + 1 = (a + 2) * (a ^ 2 + a + 1) by ring] at h1
  refine (hu.dvd_mul.1 h1).resolve_left fun h2 ↦ ?_
  have h3 := ep (p := p) (h := f) (i := 1) (r := u) (by rw [ha, pow_one]; exact h2)
  rw [ho] at h3
  have := Nat.le_of_dvd (by omega) h3
  omega

theorem zs3 {p f a : ℕ} (hp : 3 ≤ p) (hf : 1 ≤ f) (ha : p ^ f = a + 1) :
    ∃ u, u.Prime ∧ orderOf (p : ZMod u) = f * 3 ∧ u ∣ a ^ 2 + 3 * a + 3 := by
  obtain ⟨u, hu, ho⟩ := exists_primitive_prime hp (m := f * 3) (by omega)
  refine ⟨u, hu, ho, ?_⟩
  have h1 := dm (p := p) (h := f) (i := 3) (r := u) (by omega) ho.dvd
  rw [ha, show (a + 1) ^ 3 - 1 = a * (a ^ 2 + 3 * a + 3) by
    have : (a + 1) ^ 3 = a * (a ^ 2 + 3 * a + 3) + 1 := by ring
    omega] at h1
  refine (hu.dvd_mul.1 h1).resolve_left fun h2 ↦ ?_
  have h3 := em (p := p) (h := f) (i := 1) (r := u) (by omega) (by rw [ha, pow_one]; exact h2)
  rw [ho] at h3
  have := Nat.le_of_dvd (by omega) h3
  omega

theorem zs12 {p f a : ℕ} (hp : 3 ≤ p) (hf : 1 ≤ f) (ha : p ^ f = a + 1) :
    ∃ u, u.Prime ∧ orderOf (p : ZMod u) = f * 12 ∧
      u ∣ a ^ 4 + 4 * a ^ 3 + 5 * a ^ 2 + 2 * a + 1 := by
  obtain ⟨u, hu, ho⟩ := exists_primitive_prime hp (m := f * 12) (by omega)
  refine ⟨u, hu, ho, ?_⟩
  have h1 := dp (p := p) (h := f) (i := 6) hu ho (by omega)
  rw [ha, show (a + 1) ^ 6 + 1 = ((a + 1) ^ 2 + 1) * (a ^ 4 + 4 * a ^ 3 + 5 * a ^ 2 + 2 * a + 1) by ring]
    at h1
  refine (hu.dvd_mul.1 h1).resolve_left fun h2 ↦ ?_
  have h3 := ep (p := p) (h := f) (i := 2) (r := u) (by rw [ha]; exact h2)
  rw [ho] at h3
  have := Nat.le_of_dvd (by omega) h3
  omega

theorem e_standard {d : LieTypeIndex} (hd : InE d) : d.InStandardRange ∧ d ≠ .tits ∧
    d.characteristic ≠ 2 := by
  cases d <;> simp only [InE] at hd <;> refine ⟨?_, by simp, ?_⟩
  · rw [LieTypeIndex.inStandardRange_iff]; exact three_le_card hd
  · exact hd
  · rw [LieTypeIndex.inStandardRange_iff]; trivial
  · exact hd
  · rw [LieTypeIndex.inStandardRange_iff]; exact hd
  · simp

theorem e_2_num : E_2_num := by
  intro d hd k hk hlt hc
  have hst := (e_standard hd).1
  rw [TD.rPart_char d hst] at hlt
  replace hlt := (Nat.pow_lt_pow_iff_right d.characteristic_prime.one_lt).1 hlt
  cases d <;> simp only [InE] at hd <;>
    simp only [LieTypeIndex.characteristic_G2, LieTypeIndex.characteristic_trialityD4,
      LieTypeIndex.characteristic_reeG2, LieTypeIndex.fieldExponent_G2,
      LieTypeIndex.fieldExponent_trialityD4, LieTypeIndex.fieldExponent_reeG2, lieN] at hc hlt
  case G2 q =>
    obtain ⟨a, ha, he, h2a⟩ := q_form hd
    have haf : q.p ^ q.exponent = a + 1 := by rw [← q.card_def, ha]
    have hf := q.exponent_pos
    refine ⟨q, rfl, ?_⟩
    by_cases h3 : q.card % 3 = 2
    · refine ⟨h3, ?_⟩
      obtain ⟨u, hu, ho, hud⟩ := zs3 (p_ge hd) hf haf
      have h4 := ord_dvd_exp q.prime_p.one_le (u := u) (by rw [ha, TB4.tri_c]; exact hud)
        (hc _ (.inl ⟨by omega, rfl⟩))
      rw [ho] at h4
      obtain ⟨j, hj⟩ := h4
      have h5 : j < 2 := by
        by_contra h
        have : q.exponent * 3 * 2 ≤ q.exponent * 3 * j := Nat.mul_le_mul_left _ (by omega)
        omega
      interval_cases j <;> omega
    · exfalso
      obtain ⟨u, hu, ho, hud⟩ := zs6 (p_ge hd) hf haf
      have h4 := ord_dvd_exp q.prime_p.one_le (u := u) (by rw [ha, TB4.tri_e]; exact hud)
        (hc _ (.inr ⟨h3, rfl⟩))
      rw [ho] at h4
      have := Nat.le_of_dvd hk h4
      omega
  case trialityD4 q =>
    exfalso
    obtain ⟨a, ha, he, h2a⟩ := q_form hd
    have haf : q.p ^ q.exponent = a + 1 := by rw [← q.card_def, ha]
    have hf := q.exponent_pos
    obtain ⟨u, hu, ho, hud⟩ := zs12 (p_ge hd) hf haf
    have h4 := ord_dvd_exp q.prime_p.one_le (u := u) (by rw [ha, TB4.tri_h]; exact hud) (hc _ rfl)
    rw [ho] at h4
    have := Nat.le_of_dvd hk h4
    omega
  case reeG2 m =>
    exfalso
    obtain ⟨s, -, he, h2s, hs3, e1, e2⟩ := s_form hd
    obtain ⟨d1, d2, h5⟩ := data_R e1 e2
    obtain ⟨u, hu, ho, hud⟩ := zs6 (p := 3) (f := 2 * m + 1) (a := 3 * s ^ 2 + 6 * s + 2) le_rfl
      (by omega) (by rw [e1]; ring)
    have h6 : (3 * s ^ 2 + 6 * s + 2) ^ 2 + (3 * s ^ 2 + 6 * s + 2) + 1 =
        (3 * s ^ 2 + 9 * s + 7) * (3 * s ^ 2 + 3 * s + 1) := by ring
    rw [h6] at hud
    have h4 : orderOf ((3 : ℕ) : ZMod u) ∣ k := by
      rcases hu.dvd_mul.1 hud with h | h
      · exact ord_dvd_exp (by norm_num) (d1.symm ▸ h) (hc _ (.inl rfl))
      · exact ord_dvd_exp (by norm_num) (d2.symm ▸ h) (hc _ (.inr rfl))
    rw [ho] at h4
    have := Nat.le_of_dvd hk h4
    omega

end Kourovka.Blueprint.TG
