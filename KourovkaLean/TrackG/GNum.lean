import KourovkaLean.Blueprint.TextG
import KourovkaLean.TrackB.V.Primes
import KourovkaLean.TrackB.Sec4
import KourovkaLean.TrackE.OddNum

/-!
# TEXT G, numbers: `G_primes`, `G_01`, `G_B_num`, `G_31_num`
-/

namespace Kourovka.Blueprint.TG

open Allowed TD
open TauCeti (LieTypeIndex PrimePower)

theorem g_std {d : LieTypeIndex} (hd : InG d) : d.InStandardRange ∧ d ≠ .tits ∧ d.characteristic ≠ 2 ∧
    3 ≤ d.fieldOrder ∧ d.fieldOrder % 2 = 1 := by
  cases d <;> simp only [InG] at hd <;>
    exact ⟨by rw [LieTypeIndex.inStandardRange_iff]; trivial, by simp, hd, three_le_card hd, TD.odd_card hd⟩

theorem g_cases {d : LieTypeIndex} (hd : InG d) : ∃ q : PrimePower, q.p ≠ 2 ∧ d.fieldOrder = q.card ∧
    (d = .F4 q ∨ d = .E6 q ∨ d = .twistedE6 q ∨ d = .E7 q ∨ d = .E8 q) := by
  cases d <;> simp only [InG] at hd <;> exact ⟨_, hd, rfl, by simp⟩

theorem g_class_le {d : LieTypeIndex} {e : ℕ} (he : e ∈ gClass d) :
    e ∈ [12, 8, 9, 18, 14, 7, 30, 24, 20, 15] := by
  cases d <;> simp only [gClass, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty] at he <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] <;> omega

theorem g_class_bd {d : LieTypeIndex} {e : ℕ} (he : e ∈ gClass d) : 7 ≤ e ∧ e ≤ 30 := by
  have := g_class_le he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  omega

/-- `ord(q)` from `ord(p)`, `q = p^f`. -/
theorem ord_pow_gen {p u e f : ℕ} (hf : 1 ≤ f) (he : 1 ≤ e) (ho : orderOf (p : ZMod u) = e * f) :
    orderOf ((p ^ f : ℕ) : ZMod u) = e := by
  push_cast
  rw [orderOf_pow_of_dvd (by omega) (ho ▸ dvd_mul_left f e), ho, Nat.mul_div_cancel _ hf]

theorem ord_lt {r e q : ℕ} (hr : r.Prime) (he : 2 ≤ e) (ho : orderOf (q : ZMod r) = e) : e + 1 ≤ r := by
  haveI := Fact.mk hr
  have h0 : (q : ZMod r) ≠ 0 := by intro h; rw [h, orderOf_zero] at ho; omega
  have := Nat.le_of_dvd (by have := hr.two_le; omega) (ZMod.orderOf_dvd_card_sub_one h0)
  have := hr.two_le
  omega

/-- A prime of order `e` divides `Φ_e(q)`. -/
theorem dvd_cyc {r e q : ℕ} (hr : r.Prime) (he : 2 ≤ e) (ho : orderOf (q : ZMod r) = e) :
    r ∣ cycVal e q := by
  haveI := Fact.mk hr
  have h1 := ord_lt hr he ho
  haveI : NeZero (e : ZMod r) := ⟨fun h ↦ by
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 h); omega⟩
  have h2 : (Polynomial.cyclotomic e (ZMod r)).IsRoot (q : ZMod r) :=
    Polynomial.isRoot_cyclotomic_iff.2 (ho ▸ IsPrimitiveRoot.orderOf (q : ZMod r))
  have h3 := Polynomial.eval_intCast_map (Int.castRingHom (ZMod r)) (Polynomial.cyclotomic e ℤ) (q : ℤ)
  rw [Polynomial.map_cyclotomic_int, Int.cast_natCast] at h3
  rw [cycVal, ← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact h3.symm.trans h2

theorem cyc_dvd {e i q : ℕ} (hq : 1 ≤ q) (he : 0 < e) (h : e ∣ i) : cycVal e q ∣ q ^ i - 1 :=
  (Phi_dvd (m := e) hq he).trans (Nat.pow_sub_one_dvd_pow_sub_one _ h)

theorem cyc18_dvd (q : ℕ) : cycVal 18 q ∣ q ^ 9 + 1 := by
  have h : (Polynomial.cyclotomic 18 ℤ).eval (q : ℤ) ∣ ((q ^ 9 + 1 : ℕ) : ℤ) := by
    rw [(TB5.cyc_int q).2.2.2.1]
    exact ⟨(q : ℤ) ^ 3 + 1, by push_cast; ring⟩
  exact Int.natCast_dvd_natCast.1 (Int.natAbs_dvd.2 h)

/-- `Φ_e(q)` divides `|Inndiag S|` for the classes `e`. -/
theorem g_cyc_dvd {d : LieTypeIndex} (hd : InG d) {e : ℕ} (he : e ∈ gClass d) :
    cycVal e d.fieldOrder ∣ inndiagOrder d := by
  obtain ⟨q, hq, hQ, h⟩ := g_cases hd
  have h1 : 1 ≤ q.card := by have := three_le_card hq; omega
  rw [hQ]
  have m : ∀ {e i : ℕ}, 0 < e → e ∣ i → cycVal e q.card ∣ q.card ^ i - 1 := fun h h' ↦ cyc_dvd h1 h h'
  rcases h with rfl | rfl | rfl | rfl | rfl <;>
    simp only [gClass, Finset.mem_insert, Finset.mem_singleton] at he
  · rcases he with rfl | rfl
    · exact ((m (by norm_num) (dvd_refl 12)).mul_left _).mul_left _
    · exact (((m (by norm_num) (dvd_refl 8)).mul_left _).mul_right _).mul_left _
  · rcases he with rfl | rfl
    · exact ((m (by norm_num) (dvd_refl 12)).mul_left _).mul_left _
    · exact (((m (by norm_num) (dvd_refl 9)).mul_left _).mul_right _).mul_left _
  · rcases he with rfl | rfl
    · exact (((cyc18_dvd _).mul_left _).mul_right _).mul_left _
    · exact ((m (by norm_num) (dvd_refl 12)).mul_left _).mul_left _
  · rcases he with rfl | rfl | rfl | rfl
    · exact ((m (by norm_num) (dvd_refl 18)).mul_left _).mul_left _
    · exact (((m (by norm_num) (dvd_refl 14)).mul_left _).mul_right _).mul_left _
    · exact ((m (by norm_num) (show 9 ∣ 18 by norm_num)).mul_left _).mul_left _
    · exact (((m (by norm_num) (show 7 ∣ 14 by norm_num)).mul_left _).mul_right _).mul_left _
  · rcases he with rfl | rfl | rfl | rfl
    · exact ((m (by norm_num) (dvd_refl 30)).mul_left _).mul_left _
    · exact (((m (by norm_num) (dvd_refl 24)).mul_left _).mul_right _).mul_left _
    · exact ((((m (by norm_num) (dvd_refl 20)).mul_left _).mul_right _).mul_right _).mul_left _
    · exact ((m (by norm_num) (show 15 ∣ 30 by norm_num)).mul_left _).mul_left _

theorem g_diag {d : LieTypeIndex} (hd : InG d) : diagNumber d ∣ 6 ∧ 0 < diagNumber d := by
  refine ⟨?_, diag_pos d⟩
  cases d <;> simp only [InG] at hd <;> simp only [diagNumber] <;>
    first | exact one_dvd _ | exact (Nat.gcd_dvd_left _ _).trans (by norm_num)

theorem class_facts {d : LieTypeIndex} (hd : InG d) {e r : ℕ} (h : InClass d e r) :
    e + 1 ≤ r ∧ 8 ≤ e + 1 ∧ r ≠ d.characteristic ∧ r ∣ lieOrder d := by
  obtain ⟨he, hr, ho⟩ := h
  obtain ⟨h7, -⟩ := g_class_bd he
  have h1 := ord_lt hr (by omega) ho
  refine ⟨h1, by omega, ?_, ?_⟩
  · rintro rfl
    have h2 : (d.fieldOrder : ZMod d.characteristic) = 0 := by
      rw [LieTypeIndex.fieldOrder_eq_characteristic_pow, ZMod.natCast_eq_zero_iff]
      exact dvd_pow_self _ d.fieldExponent_pos.ne'
    rw [h2, orderOf_zero] at ho; omega
  · have h2 := (dvd_cyc hr (by omega) ho).trans (g_cyc_dvd hd he)
    rw [← order_mul_diag d (g_std hd).1] at h2
    refine (hr.dvd_mul.1 h2).resolve_right fun h3 ↦ ?_
    have := Nat.le_of_dvd (by norm_num) (h3.trans (g_diag hd).1)
    omega

theorem g_primes : G_primes := by
  intro d hd
  refine ⟨?_, fun e he ↦ ?_, fun e r h ↦ class_facts hd h⟩
  · cases d <;> simp only [InG] at hd <;> simp only [gClass] <;> decide
  · obtain ⟨h7, -⟩ := g_class_bd he
    obtain ⟨-, -, hc, -⟩ := g_std hd
    have hp := d.characteristic_prime
    have hf := d.fieldExponent_pos
    obtain ⟨r, hr, ho⟩ := exists_primitive_prime (a := d.characteristic) (m := e * d.fieldExponent)
      (by have := hp.two_le; omega) (by have := Nat.mul_le_mul h7 hf; omega)
    refine ⟨r, ⟨he, hr, ?_⟩, ho⟩
    rw [LieTypeIndex.fieldOrder_eq_characteristic_pow]
    exact ord_pow_gen hf (by omega) ho

theorem g_01 : G_01 := by
  intro d hd
  obtain ⟨hst, ht, -, hq3, -⟩ := g_std hd
  obtain ⟨q, hq, hQ, h⟩ := g_cases hd
  have hf := d.fieldExponent_pos
  rw [hQ] at hq3
  have s : ∀ i, q.card ^ i - 1 ≤ q.card ^ i := fun i ↦ Nat.sub_le _ _
  have s' : ∀ i, q.card ^ i - 1 < q.card ^ i := fun i ↦ Nat.sub_lt (by positivity) one_pos
  have mlt : ∀ {a b c d : ℕ}, a < c → b ≤ d → 0 < d → a * b < c * d := fun h1 h2 h3 ↦
    Nat.mul_lt_mul_of_lt_of_le h1 h2 h3
  have key : ∀ {N L R : ℕ}, inndiagOrder d = q.card ^ N * R → R < q.card ^ (N + L) →
      lieOrder d < q.card ^ (2 * N + L) := by
    intro N L R h1 h2
    calc lieOrder d ≤ inndiagOrder d := Nat.div_le_self _ _
      _ = q.card ^ N * R := h1
      _ < q.card ^ N * q.card ^ (N + L) := Nat.mul_lt_mul_of_pos_left h2 (by positivity)
      _ = _ := by rw [← pow_add]; congr 1; ring
  rw [hQ]
  rcases h with rfl | rfl | rfl | rfl | rfl
  · refine ⟨key (N := 24) (L := 4) rfl ?_, by change 6 * 4 ≤ 24; norm_num, by change 24 ≤ _ * 24; omega⟩
    calc _ < q.card ^ 2 * q.card ^ 6 * q.card ^ 8 * q.card ^ 12 := by
          iterate 3 refine mlt ?_ (s _) (by positivity)
          exact s' _
      _ = _ := by ring
  · refine ⟨key (N := 36) (L := 6) rfl ?_, by change 6 * 6 ≤ 36; norm_num, by change 24 ≤ _ * 36; omega⟩
    calc _ < q.card ^ 2 * q.card ^ 5 * q.card ^ 6 * q.card ^ 8 * q.card ^ 9 * q.card ^ 12 := by
          iterate 5 refine mlt ?_ (s _) (by positivity)
          exact s' _
      _ = _ := by ring
  · refine ⟨key (N := 36) (L := 6) rfl ?_, by change 6 * 6 ≤ 36; norm_num, by change 24 ≤ _ * 36; omega⟩
    have h1 : (q.card ^ 2 - 1) * (q.card ^ 5 + 1) < q.card ^ 7 := by
      have h2 : q.card ^ 2 ≤ q.card ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have h3 : 1 ≤ q.card ^ 2 := Nat.one_le_pow _ _ (by omega)
      have h4 : q.card ^ 7 = q.card ^ 2 * q.card ^ 5 := by ring
      obtain ⟨x, hx⟩ : ∃ x, q.card ^ 2 = x + 1 := ⟨q.card ^ 2 - 1, by omega⟩
      rw [h4, hx, Nat.add_sub_cancel]
      rw [hx] at h2
      nlinarith
    have h2 := pair_le (q := q.card) (i := 8) (by omega)
    calc _ = (q.card ^ 2 - 1) * (q.card ^ 5 + 1) * (q.card ^ 6 - 1) *
          ((q.card ^ 8 - 1) * (q.card ^ (8 + 1) + 1)) * (q.card ^ 12 - 1) := by ring
      _ < q.card ^ 7 * q.card ^ 6 * q.card ^ (8 + (8 + 1)) * q.card ^ 12 := by
          refine mlt (mlt (mlt h1 (s _) (by positivity)) h2.le (by positivity)) (s _) (by positivity)
      _ = _ := by ring
  · refine ⟨key (N := 63) (L := 7) rfl ?_, by change 6 * 7 ≤ 63; norm_num, by change 24 ≤ _ * 63; omega⟩
    calc _ < q.card ^ 2 * q.card ^ 6 * q.card ^ 8 * q.card ^ 10 * q.card ^ 12 * q.card ^ 14 *
          q.card ^ 18 := by
          iterate 6 refine mlt ?_ (s _) (by positivity)
          exact s' _
      _ = _ := by ring
  · refine ⟨key (N := 120) (L := 8) rfl ?_, by change 6 * 8 ≤ 120; norm_num, by change 24 ≤ _ * 120; omega⟩
    calc _ < q.card ^ 2 * q.card ^ 8 * q.card ^ 12 * q.card ^ 14 * q.card ^ 18 * q.card ^ 20 *
          q.card ^ 24 * q.card ^ 30 := by
          iterate 7 refine mlt ?_ (s _) (by positivity)
          exact s' _
      _ = _ := by ring

/-! ### `G_B_num` -/

/-- the numbers `i` with `Φ_i(q)` a factor of `χ(q)` -/
def gParts : LieTypeIndex → ℕ → List ℕ
  | .E6 _, e => if e = 12 then [12, 3] else [e]
  | .twistedE6 _, e => if e = 12 then [12, 6] else [e]
  | .E7 _, e => [e, if Even e then 2 else 1]
  | _, e => [e]

theorem g_parts {d : LieTypeIndex} (hd : InG d) (e : ℕ) :
    gTorus d e = ((gParts d e).map fun i ↦ cycVal i d.fieldOrder).prod := by
  cases d <;> simp only [InG] at hd <;> simp only [gTorus, gParts] <;> (try split_ifs) <;>
    simp [LieTypeIndex.fieldOrder]

theorem cyc_pos {i q : ℕ} (hq : 2 ≤ q) : 0 < cycVal i q := by
  have := Polynomial.cyclotomic_pos' i (R := ℤ) (x := (q : ℤ)) (by exact_mod_cast (by omega : 1 < q))
  exact Int.natAbs_pos.2 this.ne'

theorem cyc_ndvd {i q p : ℕ} (hp : p.Prime) (hi : 0 < i) (hq : p ∣ q) : ¬ p ∣ cycVal i q := by
  intro h
  have h1 : (p : ℤ) ∣ (Polynomial.cyclotomic i ℤ).eval (q : ℤ) := Int.natCast_dvd.2 h
  have h2 : (p : ℤ) ∣ (q : ℤ) - 0 := by rw [sub_zero]; exact_mod_cast hq
  have h3 := h2.trans (Polynomial.sub_dvd_eval_sub (q : ℤ) 0 (Polynomial.cyclotomic i ℤ))
  have h4 := (dvd_sub_right h1).1 h3
  have h5 : (p : ℤ) ∣ 1 := by
    rcases Nat.lt_or_ge i 2 with h5 | h5
    · obtain rfl : i = 1 := by omega
      simpa using h4
    · rwa [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.cyclotomic_coeff_zero ℤ h5] at h4
  exact hp.one_lt.ne' (Nat.dvd_one.1 (by exact_mod_cast h5))

theorem parts_bd {d : LieTypeIndex} (hd : InG d) {e i : ℕ} (he : e ∈ gClass d) (hi : i ∈ gParts d e) :
    0 < i ∧ i ≤ 30 ∧ (i = e ∨ i ∉ gClass d) := by
  cases d <;> simp only [InG] at hd <;> simp only [gParts] at hi <;>
    simp only [gClass, Finset.mem_insert, Finset.mem_singleton] at he ⊢ <;>
    (try split_ifs at hi) <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega

/-- `3 ∣ Φ_i(q)` and evenness. -/
theorem cyc_mod (q : ℕ) (hq : 1 ≤ q) : (q % 3 = 1 → 3 ∣ cycVal 9 q ∧ 3 ∣ cycVal 3 q) ∧
    (q % 3 = 2 → 3 ∣ cycVal 18 q ∧ 3 ∣ cycVal 6 q) ∧
    (q % 2 = 1 → ¬ 2 ∣ cycVal 12 q ∧ ¬ 2 ∣ cycVal 9 q ∧ ¬ 2 ∣ cycVal 18 q ∧ ¬ 2 ∣ cycVal 30 q) := by
  obtain ⟨-, c12, c9, c18, c3, c6, -⟩ := TB5.cyc_int q
  have dv : ∀ {n i : ℕ}, (n : ℤ) ∣ (Polynomial.cyclotomic i ℤ).eval (q : ℤ) ↔ n ∣ cycVal i q :=
    Int.natCast_dvd
  refine ⟨fun h ↦ ⟨dv.1 ?_, dv.1 ?_⟩, fun h ↦ ⟨dv.1 ?_, dv.1 ?_⟩, fun h ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [c9]
    have h1 := (Int.ModEq.pow 6 (show (q : ℤ) ≡ 1 [ZMOD 3] by change _ % _ = _ % _; omega))
    have h2 := (Int.ModEq.pow 3 (show (q : ℤ) ≡ 1 [ZMOD 3] by change _ % _ = _ % _; omega))
    change _ % 3 = _ % 3 at h1 h2
    norm_num at h1 h2 ⊢; omega
  · rw [c3]
    have h2 := (Int.ModEq.pow 2 (show (q : ℤ) ≡ 1 [ZMOD 3] by change _ % _ = _ % _; omega))
    change _ % 3 = _ % 3 at h2
    norm_num at h2 ⊢; omega
  · rw [c18]
    have h1 := (Int.ModEq.pow 6 (show (q : ℤ) ≡ 2 [ZMOD 3] by change _ % _ = _ % _; omega))
    have h2 := (Int.ModEq.pow 3 (show (q : ℤ) ≡ 2 [ZMOD 3] by change _ % _ = _ % _; omega))
    change _ % 3 = _ % 3 at h1 h2
    norm_num at h1 h2 ⊢; omega
  · rw [c6]
    have h2 := (Int.ModEq.pow 2 (show (q : ℤ) ≡ 2 [ZMOD 3] by change _ % _ = _ % _; omega))
    change _ % 3 = _ % 3 at h2
    norm_num at h2 ⊢; omega
  all_goals
    intro h1
    have h2 : (2 : ℤ) ∣ _ := dv.2 h1
    have h3 : (2 : ℤ) ∣ (q : ℤ) - 1 := by omega
    have h4 := (dvd_sub_right h2).1
      (h3.trans (Polynomial.sub_dvd_eval_sub (q : ℤ) 1 (Polynomial.cyclotomic _ ℤ)))
    revert h4
  · rw [Polynomial.eval_one_cyclotomic_not_prime_pow]
    · norm_num
    · intro p hp k h5
      have a2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 (Nat.prime_two.dvd_of_dvd_pow (h5 ▸ (by norm_num : 2 ∣ 12)))
      have a3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 (Nat.prime_three.dvd_of_dvd_pow (h5 ▸ (by norm_num : 3 ∣ 12)))
      omega
  · have : (Polynomial.cyclotomic 9 ℤ).eval 1 = 3 := by
      haveI := Fact.mk Nat.prime_three
      have := Polynomial.eval_one_cyclotomic_prime_pow (R := ℤ) (p := 3) 1
      simpa using this
    rw [this]; norm_num
  · rw [Polynomial.eval_one_cyclotomic_not_prime_pow]
    · norm_num
    · intro p hp k h5
      have a2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 (Nat.prime_two.dvd_of_dvd_pow (h5 ▸ (by norm_num : 2 ∣ 18)))
      have a3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 (Nat.prime_three.dvd_of_dvd_pow (h5 ▸ (by norm_num : 3 ∣ 18)))
      omega
  · rw [Polynomial.eval_one_cyclotomic_not_prime_pow]
    · norm_num
    · intro p hp k h5
      have a2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 (Nat.prime_two.dvd_of_dvd_pow (h5 ▸ (by norm_num : 2 ∣ 30)))
      have a3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 (Nat.prime_three.dvd_of_dvd_pow (h5 ▸ (by norm_num : 3 ∣ 30)))
      omega

theorem cyc_one_two (q : ℕ) (hq : 1 ≤ q) : cycVal 1 q = q - 1 ∧ cycVal 2 q = q + 1 := by
  obtain ⟨-, -, -, -, -, -, c1, c2, -⟩ := TB5.cyc_int q
  rw [cycVal, cycVal, c1, c2]; omega

theorem g_diag_dvd {d : LieTypeIndex} (hd : InG d) {e : ℕ} (he : e ∈ gClass d) :
    diagNumber d ∣ gTorus d e := by
  obtain ⟨q, hq, -, h⟩ := g_cases hd
  have h3 := three_le_card hq
  have ho := TD.odd_card hq
  obtain ⟨m1, m2, -⟩ := cyc_mod q.card (by omega)
  obtain ⟨c1, c2⟩ := cyc_one_two q.card (by omega)
  have g3 : ∀ {a : ℕ}, (3 ∣ a → 3 ∣ gTorus d e) → Nat.gcd 3 a ∣ gTorus d e := fun h1 ↦ by
    rcases gcd3 _ with ⟨h2, h4⟩ | ⟨h2, -⟩
    · rw [h2]; exact h1 h4
    · rw [h2]; exact one_dvd _
  rcases h with rfl | rfl | rfl | rfl | rfl <;>
    simp only [gClass, Finset.mem_insert, Finset.mem_singleton] at he
  · exact one_dvd _
  · refine g3 fun h ↦ ?_
    obtain ⟨k1, k2⟩ := m1 (by omega)
    rcases he with rfl | rfl
    · change 3 ∣ cycVal 12 q.card * cycVal 3 q.card; exact k2.mul_left _
    · exact k1
  · refine g3 fun h ↦ ?_
    obtain ⟨k1, k2⟩ := m2 (by omega)
    rcases he with rfl | rfl
    · exact k1
    · change 3 ∣ cycVal 12 q.card * cycVal 6 q.card; exact k2.mul_left _
  · refine (Nat.gcd_dvd_left 2 _).trans ?_
    simp only [gTorus]
    refine Dvd.dvd.mul_left ?_ _
    split_ifs
    · rw [c2]; omega
    · rw [c1]; omega
  · exact one_dvd _

theorem g_B_num : G_B_num := by
  intro d hd
  obtain ⟨hst, ht, hc, hq3, hqo⟩ := g_std hd
  refine ⟨?_, ?_, fun e he ↦ ⟨?_, g_diag_dvd hd he, ?_, ?_⟩⟩
  · cases d <;> simp only [InG] at hd <;> simp only [gStar, gClass] <;> (try split_ifs) <;> decide
  · obtain ⟨q, hq, -, h⟩ := g_cases hd
    have h3 := three_le_card hq
    have ho := TD.odd_card hq
    obtain ⟨-, -, m3⟩ := cyc_mod q.card (by omega)
    obtain ⟨k12, k9, k18, k30⟩ := m3 ho
    obtain ⟨c1, c2⟩ := cyc_one_two q.card (by omega)
    have odv : ∀ {x z : ℕ}, z ∣ x → ¬ 2 ∣ x → Odd (x / z) := fun h1 h2 ↦ by
      rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
      exact fun h ↦ h2 (h.trans (Nat.div_dvd_of_dvd h1))
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact odv (one_dvd _) k12
    · exact odv (g_diag_dvd hd (by decide : (9 : ℕ) ∈ ({12, 9} : Finset ℕ))) (by
        change ¬ 2 ∣ cycVal 9 q.card; exact k9)
    · exact odv (g_diag_dvd hd (by decide : (18 : ℕ) ∈ ({18, 12} : Finset ℕ))) (by
        change ¬ 2 ∣ cycVal 18 q.card; exact k18)
    · have hz : diagNumber (.E7 q) = 2 := by
        change Nat.gcd 2 (q.card - 1) = 2
        exact Nat.gcd_eq_left (by omega)
      rw [hz]
      simp only [gStar]
      split_ifs with h4
      · simp only [gTorus]
        rw [if_pos (by decide), c2, Nat.mul_div_assoc _ (by omega : 2 ∣ q.card + 1)]
        refine Odd.mul ?_ (Nat.odd_iff.2 (by omega))
        rw [← Nat.not_even_iff_odd, even_iff_two_dvd]; exact k18
      · simp only [gTorus]
        rw [if_neg (by decide), c1, Nat.mul_div_assoc _ (by omega : 2 ∣ q.card - 1)]
        refine Odd.mul ?_ (Nat.odd_iff.2 (by omega))
        rw [← Nat.not_even_iff_odd, even_iff_two_dvd]; exact k9
    · exact odv (one_dvd _) k30
  · rw [g_parts hd]
    exact List.prod_pos fun x hx ↦ by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      exact cyc_pos (by omega)
  · rw [g_parts hd]
    intro h
    obtain ⟨x, hx, h1⟩ := (Prime.dvd_prod_iff d.characteristic_prime.prime).1 h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    refine cyc_ndvd d.characteristic_prime (parts_bd hd he hi).1 ?_ h1
    rw [LieTypeIndex.fieldOrder_eq_characteristic_pow]
    exact dvd_pow_self _ d.fieldExponent_pos.ne'
  · rintro e' r ⟨he', hr, ho⟩ hne h
    rw [g_parts hd] at h
    obtain ⟨x, hx, h1⟩ := (Prime.dvd_prod_iff hr.prime).1 h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    obtain ⟨p1, p2, p3⟩ := parts_bd hd he hi
    have h8 := ord_lt hr (by have := (g_class_bd he').1; omega) ho
    have h7 := (g_class_bd he').1
    have hri : ¬ r ∣ i := by
      intro h2
      have hi' : i ∈ [12, 8, 9, 18, 14, 7, 30, 24, 20, 15, 3, 6, 2, 1] := by
        rcases p3 with rfl | -
        · have := g_class_le he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢; omega
        · clear h h1 hx
          cases d <;> simp only [InG] at hd <;> simp only [gParts] at hi <;> (try split_ifs at hi) <;>
            have := g_class_le he <;>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hi this ⊢ <;> omega
      have key : ∀ j ∈ [12, 8, 9, 18, 14, 7, 30, 24, 20, 15, 3, 6, 2, 1], j ∣ 2 ^ 3 * 3 ^ 2 * 5 * 7 := by
        decide
      have h9 := h2.trans (key i hi')
      have pe : ∀ p : ℕ, p.Prime → p < 8 → ¬ r ∣ p := fun p hp h h' ↦ by
        have := (Nat.prime_dvd_prime_iff_eq hr hp).1 h'; omega
      rcases hr.dvd_mul.1 h9 with h9 | h9
      · rcases hr.dvd_mul.1 h9 with h9 | h9
        · rcases hr.dvd_mul.1 h9 with h9 | h9
          · exact pe 2 (by norm_num) (by norm_num) (hr.dvd_of_dvd_pow h9)
          · exact pe 3 (by norm_num) (by norm_num) (hr.dvd_of_dvd_pow h9)
        · exact pe 5 (by norm_num) (by norm_num) h9
      · exact pe 7 (by norm_num) (by norm_num) h9
    have h10 := orderOf_of_dvd_Phi hr h1 hri
    rw [ho] at h10
    rcases p3 with h11 | h11
    · exact hne (h10.trans h11)
    · exact h11 (h10 ▸ he')

/-! ### `G_31_num` -/

/-- A divisor of `Φ_e(q)` with primes of class `e` only divides `n`. -/
theorem part_dvd {d : LieTypeIndex} (hd : InG d) {e n A : ℕ} (he : e ∈ gClass d)
    (hn : ∀ r : ℕ, InClass d e r → rPart r (lieOrder d) ∣ n) (hA : A ∣ cycVal e d.fieldOrder)
    (hr : ∀ r : ℕ, r.Prime → r ∣ A → ¬ r ∣ e) :
    A ∣ n ∧ ∀ r : ℕ, r.Prime → r ∣ A → orderOf (d.fieldOrder : ZMod r) = e := by
  have h1 : ∀ r : ℕ, r.Prime → r ∣ A → orderOf (d.fieldOrder : ZMod r) = e := fun r hrp hrA ↦
    orderOf_of_dvd_Phi hrp (hrA.trans hA) (hr r hrp hrA)
  refine ⟨(Nat.dvd_iff_prime_pow_dvd_dvd _ _).2 fun r k hrp hk ↦ ?_, h1⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  have h2 : InClass d e r := ⟨he, hrp, h1 r hrp ((dvd_pow_self r hk0.ne').trans hk)⟩
  refine Dvd.dvd.trans ?_ (hn r h2)
  refine pow_dvd_rPart hrp (order_pos d (g_std hd).1).ne' ?_
  have h3 := (hk.trans hA).trans (g_cyc_dvd hd he)
  rw [← order_mul_diag d (g_std hd).1] at h3
  refine Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.pow_left _ (hrp.coprime_iff_not_dvd.2 fun h ↦ ?_)) h3
  obtain ⟨g1, g2, -⟩ := class_facts hd h2
  have := Nat.le_of_dvd (by norm_num) (h.trans (g_diag hd).1)
  omega

theorem parts_mul_dvd {A B q e e' n : ℕ} (hne : e ≠ e')
    (hA : A ∣ n ∧ ∀ r : ℕ, r.Prime → r ∣ A → orderOf (q : ZMod r) = e)
    (hB : B ∣ n ∧ ∀ r : ℕ, r.Prime → r ∣ B → orderOf (q : ZMod r) = e') : A * B ∣ n :=
  Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.coprime_of_dvd fun r hr h1 h2 ↦
    hne ((hA.2 r hr h1).symm.trans (hB.2 r hr h2))) hA.1 hB.1

theorem cyc_nat (q : ℕ) (hq : 1 ≤ q) : cycVal 8 q = q ^ 4 + 1 ∧ cycVal 12 q = q ^ 4 - q ^ 2 + 1 ∧
    cycVal 9 q = q ^ 6 + q ^ 3 + 1 ∧ cycVal 18 q = q ^ 6 - q ^ 3 + 1 ∧
    cycVal 24 q = q ^ 8 - q ^ 4 + 1 := by
  obtain ⟨c8, c12, c9, c18, -, -, -, -, c24, -⟩ := TB5.cyc_int q
  have p : ∀ i j : ℕ, i ≤ j → q ^ i ≤ q ^ j := fun i j h ↦ Nat.pow_le_pow_right hq h
  have key : ∀ {z : ℤ} {n : ℕ}, z = (n : ℤ) → z.natAbs = n := fun h ↦ by rw [h]; exact Int.natAbs_natCast _
  refine ⟨key ?_, key ?_, key ?_, key ?_, key ?_⟩
  · rw [c8]; push_cast; ring
  · rw [c12]; push_cast [Nat.cast_sub (p 2 4 (by norm_num))]; ring
  · rw [c9]; push_cast; ring
  · rw [c18]; push_cast [Nat.cast_sub (p 3 6 (by norm_num))]; ring
  · rw [c24]; push_cast [Nat.cast_sub (p 4 8 (by norm_num))]; ring

theorem sq_mod12 (x : ℕ) : x ^ 2 % 12 = 0 ∨ x ^ 2 % 12 = 1 ∨ x ^ 2 % 12 = 4 ∨ x ^ 2 % 12 = 9 := by
  have h : x % 12 < 12 := Nat.mod_lt _ (by norm_num)
  rw [Nat.pow_mod]
  interval_cases x % 12 <;> simp

/-- `y^2 - y + 1`, `y` a square, is prime to 6. -/
theorem tri_six {y x : ℕ} (hy : y = x ^ 2) (hx : 1 ≤ x) : (y ^ 2 - y + 1) % 2 = 1 ∧ (y ^ 2 - y + 1) % 3 = 1 := by
  have h1 := sq_mod12 x
  rw [← hy] at h1
  have h2 : y ≤ y ^ 2 := Nat.le_self_pow two_ne_zero _
  have h3 : y ^ 2 % 12 = (y % 12) ^ 2 % 12 := Nat.pow_mod _ _ _
  rcases h1 with h | h | h | h <;> rw [h] at h3 <;> norm_num at h3 <;> omega

theorem coprime_no {r A : ℕ} (hr : r.Prime) (h2 : A % 2 = 1) (h3 : A % 3 ≠ 0) (h : r ∣ A) {e : ℕ}
    (he : e ∣ 72) : ¬ r ∣ e := by
  intro h1
  have h4 : r ∣ 2 ^ 3 * 3 ^ 2 := h1.trans he
  rcases hr.dvd_mul.1 h4 with h5 | h5
  · rw [(Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow h5)] at h; omega
  · rw [(Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).1 (hr.dvd_of_dvd_pow h5)] at h; omega

/-- The part of `n` prime to 3, if `9 ∤ n`. -/
theorem no_three {n : ℕ} (hn : 0 < n) (h9 : ¬ 9 ∣ n) : ∃ A, A ∣ n ∧ A % 3 ≠ 0 ∧ n ≤ 3 * A := by
  by_cases h : 3 ∣ n
  · obtain ⟨A, rfl⟩ := h
    exact ⟨A, dvd_mul_left _ _, fun h ↦ h9 (by
      rw [show 9 = 3 * 3 by norm_num]; exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mod_eq_zero h)), le_rfl⟩
  · exact ⟨n, dvd_rfl, fun h' ↦ h (Nat.dvd_of_mod_eq_zero h'), by omega⟩

theorem g_31_num : G_31_num := by
  intro d hd
  obtain ⟨hst, ht, hc, hq3, hqo⟩ := g_std hd
  refine ⟨?_, ?_, fun hE7 n hn hr ↦ ?_⟩
  · cases d <;> simp only [InG] at hd <;> simp only [topM, gClass] <;> decide
  · rintro ⟨q, rfl⟩; simp only [topM, gClass]; decide
  obtain ⟨q, hq, hQ, h⟩ := g_cases hd
  obtain ⟨c8, c12, c9, c18, c24⟩ := cyc_nat d.fieldOrder (by omega)
  obtain ⟨-, -, m3⟩ := cyc_mod d.fieldOrder (by omega)
  obtain ⟨k12, k9, k18, -⟩ := m3 hqo
  have p12 := tri_six (y := d.fieldOrder ^ 2) rfl (by omega)
  rw [← pow_mul, show 2 * 2 = 4 by norm_num] at p12
  have p24 := tri_six (y := d.fieldOrder ^ 4) (x := d.fieldOrder ^ 2) (by ring) (Nat.one_le_pow _ _ (by omega))
  rw [← pow_mul, show 4 * 2 = 8 by norm_num] at p24
  have hx2 : 9 ≤ d.fieldOrder ^ 2 := by nlinarith
  have e4 : d.fieldOrder ^ 4 = d.fieldOrder ^ 2 * d.fieldOrder ^ 2 := by ring
  have b12 : 73 ≤ d.fieldOrder ^ 4 - d.fieldOrder ^ 2 + 1 := by
    have : 9 * d.fieldOrder ^ 2 ≤ d.fieldOrder ^ 4 := by rw [e4]; exact Nat.mul_le_mul_right _ hx2
    omega
  have six : ∀ {e A : ℕ}, e ∈ gClass d → e ∣ 72 → A ∣ cycVal e d.fieldOrder → A % 2 = 1 → A % 3 ≠ 0 →
      A ∣ n ∧ ∀ r : ℕ, r.Prime → r ∣ A → orderOf (d.fieldOrder : ZMod r) = e := fun he h72 hA h2 h3 ↦
    part_dvd hd he (hr _) hA fun r hrp hrA ↦ coprime_no hrp h2 h3 hrA h72
  have hD12 : 12 ∈ gClass d → _ := fun he ↦ six (e := 12) (A := cycVal 12 d.fieldOrder) he (by norm_num)
    dvd_rfl (by rw [c12]; exact p12.1) (by rw [c12, p12.2]; norm_num)
  have od : ∀ {A B : ℕ}, A ∣ B → ¬ 2 ∣ B → A % 2 = 1 := fun h1 h2 ↦ by
    by_contra h; exact h2 ((Nat.dvd_of_mod_eq_zero (by omega)).trans h1)
  -- `Φ9`, `Φ18` without the factor 3
  have fin36 : ∀ {e : ℕ}, e ∈ gClass d → 12 ∈ gClass d → e ≠ 12 → e ∣ 72 →
      ¬ 9 ∣ cycVal e d.fieldOrder → ¬ 2 ∣ cycVal e d.fieldOrder →
      d.fieldOrder ^ 6 ≤ 2 * cycVal e d.fieldOrder → d.fieldOrder ^ 6 < n := by
    intro e he h12 hne h72 h9 h2 hge
    obtain ⟨A, hA, hA3, hA'⟩ := no_three (cyc_pos (by omega)) h9
    have h1 := Nat.le_of_dvd hn (parts_mul_dvd (Ne.symm hne) (hD12 h12)
      (six he h72 hA (od hA h2) hA3))
    rw [c12] at h1
    have h4 : 73 * A ≤ (d.fieldOrder ^ 4 - d.fieldOrder ^ 2 + 1) * A := Nat.mul_le_mul_right _ b12
    have : 0 < d.fieldOrder ^ 6 := by positivity
    omega
  have hq6 : d.fieldOrder ^ 6 = d.fieldOrder ^ 3 * d.fieldOrder ^ 3 := by ring
  have hq27 : 27 ≤ d.fieldOrder ^ 3 := Nat.pow_le_pow_left hq3 3
  rcases h with rfl | rfl | rfl | rfl | rfl
  · -- F4
    change LieTypeIndex.fieldOrder _ ^ 4 < n
    have h1' : ∀ A, A ∣ cycVal 8 (LieTypeIndex.fieldOrder (.F4 q)) → A % 2 = 1 → A ∣ n ∧
        ∀ r : ℕ, r.Prime → r ∣ A → orderOf ((LieTypeIndex.fieldOrder (.F4 q) : ℕ) : ZMod r) = 8 :=
      fun A hA hA2 ↦ part_dvd hd (e := 8) (by simp [gClass]) (hr 8) hA fun r hrp hrA h ↦ by
        have h2 : r ∣ 2 ^ 3 := h
        rw [(Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).1 (hrp.dvd_of_dvd_pow h2)] at hrA
        omega
    generalize LieTypeIndex.fieldOrder (.F4 q) = x at *
    obtain ⟨y, hy⟩ : ∃ y, x ^ 2 = 2 * y + 1 := ⟨x ^ 2 / 2, by
      have : x ^ 2 % 2 = 1 := by rw [Nat.pow_mod, hqo]
      omega⟩
    have h8 : x ^ 4 + 1 = 2 * (2 * (y ^ 2 + y) + 1) := by rw [e4, hy]; ring
    have h1 := h1' (2 * (y ^ 2 + y) + 1) (by rw [c8, h8]; exact dvd_mul_left _ _) (by omega)
    have h2 := Nat.le_of_dvd hn (parts_mul_dvd (show (12 : ℕ) ≠ 8 by norm_num)
      (hD12 (by simp [gClass])) h1)
    rw [c12] at h2
    have := Nat.mul_le_mul_right (2 * (y ^ 2 + y) + 1) b12
    omega
  · -- E6
    refine fin36 (e := 9) (by simp [gClass]) (by simp [gClass]) (by norm_num) (by norm_num) ?_ k9 (by rw [c9]; omega)
    rw [c9]
    have h1 := TB4.nine_e (LieTypeIndex.fieldOrder (.E6 q) ^ 3)
    rwa [← pow_mul] at h1
  · -- 2E6
    refine fin36 (e := 18) (by simp [gClass]) (by simp [gClass]) (by norm_num) (by norm_num) ?_ k18 (by
      rw [c18]
      have := Nat.mul_le_mul_right (LieTypeIndex.fieldOrder (.twistedE6 q) ^ 3) hq27
      omega)
    rw [c18]
    obtain ⟨a, ha⟩ : ∃ a, LieTypeIndex.fieldOrder (.twistedE6 q) ^ 3 = a + 1 :=
      ⟨LieTypeIndex.fieldOrder (.twistedE6 q) ^ 3 - 1, by omega⟩
    have h1 := TB4.nine_e a
    rw [show 6 = 3 * 2 by norm_num, pow_mul, ha, TB4.tri_e]
    exact h1
  · exact absurd rfl (hE7 q)
  · -- E8
    change LieTypeIndex.fieldOrder _ ^ 8 < n
    obtain ⟨r, hr30, -⟩ := (g_primes _ hd).2.1 30 (by simp [gClass])
    have hpr := hr30.2.1
    have hrc := dvd_cyc hpr (by norm_num) hr30.2.2
    have h1 := part_dvd hd (e := 30) (A := r) (by simp [gClass]) (hr 30) hrc fun s hs hsr ↦ by
      rw [(Nat.prime_dvd_prime_iff_eq hs hpr).1 hsr]
      exact fun h ↦ by
        have := (class_facts hd hr30).1
        have := Nat.le_of_dvd (by norm_num) h; omega
    have h2 := six (e := 24) (A := cycVal 24 (LieTypeIndex.fieldOrder (.E8 q))) (by simp [gClass]) (by norm_num)
      dvd_rfl (by rw [c24]; exact p24.1) (by rw [c24, p24.2]; norm_num)
    have h3 := Nat.le_of_dvd hn (parts_mul_dvd (show (24 : ℕ) ≠ 30 by norm_num) h2 h1)
    have h31 := (class_facts hd hr30).1
    rw [c24] at h3
    have h4 : (LieTypeIndex.fieldOrder (.E8 q) ^ 8 - LieTypeIndex.fieldOrder (.E8 q) ^ 4 + 1) * 31 ≤
        (LieTypeIndex.fieldOrder (.E8 q) ^ 8 - LieTypeIndex.fieldOrder (.E8 q) ^ 4 + 1) * r :=
      Nat.mul_le_mul_left _ h31
    have h5 : 9 * LieTypeIndex.fieldOrder (.E8 q) ^ 4 ≤ LieTypeIndex.fieldOrder (.E8 q) ^ 8 := by
      rw [show LieTypeIndex.fieldOrder (.E8 q) ^ 8 =
        LieTypeIndex.fieldOrder (.E8 q) ^ 4 * LieTypeIndex.fieldOrder (.E8 q) ^ 4 by ring]
      refine Nat.mul_le_mul_right _ ?_
      rw [e4]; nlinarith
    omega

end Kourovka.Blueprint.TG
