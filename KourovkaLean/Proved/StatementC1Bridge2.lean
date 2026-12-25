import KourovkaLean.Proved.StatementC1Bridge1

/-!
# Statement C1: connection to `Tables.lean`, the Lie families

For every constructor of `LieTypeIndex` of odd characteristic: if the order polynomial passed
`tripleCheck`, then `x ∤ |T| d b g`.
-/

namespace Kourovka.Proved.C1

open Finset Kourovka.Allowed TauCeti

theorem sub_one_dvd_sq (Q : ℕ) : Q - 1 ∣ Q ^ 2 - 1 := by
  simpa using Nat.sub_dvd_pow_sub_pow Q 1 2

theorem add_one_dvd_sq (Q : ℕ) : Q + 1 ∣ Q ^ 2 - 1 := by
  have h := Nat.sq_sub_sq Q 1
  rw [one_pow] at h
  rw [h]
  exact dvd_mul_right _ _

theorem pp_facts {q : PrimePower} (h2 : q.p ≠ 2) :
    3 ≤ q.card ∧ q.card % 2 = 1 ∧ 3 ^ q.exponent ≤ q.card := by
  have hp := q.prime_p
  have h3 : 3 ≤ q.p := by have := hp.two_le; omega
  have hodd : Odd q.p := hp.odd_of_ne_two h2
  have hb := q.exponent_pos
  rw [PrimePower.card_def]
  refine ⟨?_, Nat.odd_iff.1 hodd.pow, Nat.pow_le_pow_left h3 _⟩
  calc 3 ≤ q.p := h3
    _ ≤ q.p ^ q.exponent := Nat.le_self_pow (by omega) _

theorem lt_of_pow3 {k M B : ℕ} (h : 3 ^ k ≤ M) (hMB : M < 3 ^ B) : k < B :=
  (Nat.pow_lt_pow_iff_right (a := 3) (by norm_num)).1 (by omega)

theorem exp_lt {Q b h M B : ℕ} (_hQ : 3 ≤ Q) (hb : 3 ^ b ≤ Q) (hh : 1 ≤ h) (hQM : Q ^ h ≤ M)
    (hMB : M < 3 ^ B) : b < B := by
  have : Q ≤ Q ^ h := Nat.le_self_pow (by omega) Q
  exact lt_of_pow3 (by omega) hMB

theorem rank3 {Q l M : ℕ} (hQ : 3 ≤ Q) (hQM : Q ^ l ≤ M) : 3 ^ l ≤ M :=
  (Nat.pow_le_pow_left hQ l).trans hQM

theorem twistedFactor_eq (Q i : ℕ) : twistedFactor Q i = tw Q i := by
  unfold twistedFactor tw
  simp only [Nat.even_iff]

section
variable {sp : Bool} {n f x M B : ℕ} (hx0 : x ≠ 0) (hMB : M < 3 ^ B)
  (hx : Nat.Coprime x (max 6 B).factorial)
  (hcl : classLoop x M (Nat.log2 M) (Nat.log2 x) (extraA sp n f) 64 1 = true)
include hx0 hMB hx hcl

theorem case_A {l : ℕ} {q : PrimePower} (hd : (LieTypeIndex.A l q).InStandardRange)
    (h2 : q.p ≠ 2) (hQ : q.card ^ l ≤ M) (hdvd : lieOrder (.A l q) ∣ ord sp n f)
    (h : x ∣ inndiagOrder (.A l q) / diagNumber (.A l q) * diagNumber (.A l q) * q.exponent * 2) :
    False := by
  obtain ⟨hQ3, hodd, hb⟩ := pp_facts h2
  have hl : 1 ≤ l := hd.1
  have h3l := rank3 hQ3 hQ
  have hlB := lt_of_pow3 h3l hMB
  obtain ⟨hcA, -, -⟩ := classStep_sound (classLoop_sound 64 1 hcl l hl h3l)
  have key := famA hx0 hQ3 hodd hl hcA hQ
  have hI : inndiagOrder (.A l q) = FA l q.card := by
    simp only [inndiagOrder, FA]
    rw [prodR_shift_eq (fun i => q.card ^ i - 1)]
  have hDI : diagNumber (.A l q) ∣ inndiagOrder (.A l q) := by
    rw [hI]
    exact (Nat.gcd_dvd_right _ _).trans ((sub_one_dvd_sq _).trans
      ((dvd_prodR (fun j => q.card ^ (j + 1) - 1) (i := 1) le_rfl hl).trans (dvd_mul_left _ _)))
  have hD1 : 1 ≤ diagNumber (.A l q) := Nat.gcd_pos_of_pos_left _ (by omega)
  have hDB : diagNumber (.A l q) ≤ max 6 B :=
    (Nat.gcd_le_left _ (by omega)).trans (by omega)
  have hxI := dvd_inndiag hx hD1 hDB q.exponent_pos
    (by have := exp_lt hQ3 hb hl hQ hMB; omega) (by norm_num) (by norm_num) hDI h
  rw [hI] at hxI
  rcases key with key | key
  · exact key hxI
  · split_ifs at key with hl1
    · subst hl1
      simp only [extraA, bne_iff_ne, ne_eq] at key
      have hlo : lieOrder (.A 1 q) = FA 1 q.card / Nat.gcd 2 (q.card - 1) := by
        unfold lieOrder
        rw [hI]
        rfl
      rw [hlo] at hdvd
      exact key (Nat.mod_eq_zero_of_dvd hdvd)
    · simp [noExtra] at key

theorem case_2A {l : ℕ} {q : PrimePower} (hd : (LieTypeIndex.twistedA l q).InStandardRange)
    (h2 : q.p ≠ 2) (hQ : q.card ^ l ≤ M)
    (h : x ∣ inndiagOrder (.twistedA l q) / diagNumber (.twistedA l q) *
      diagNumber (.twistedA l q) * q.exponent * 2) : False := by
  obtain ⟨hQ3, hodd, hb⟩ := pp_facts h2
  have hl : 2 ≤ l := hd.1
  have h3l := rank3 hQ3 hQ
  have hlB := lt_of_pow3 h3l hMB
  obtain ⟨-, hc2, -⟩ := classStep_sound (classLoop_sound 64 1 hcl l (by omega) h3l)
  have key := fam2A hx0 hQ3 hodd (by omega) (hc2 hl).1 hQ
  have hI : inndiagOrder (.twistedA l q) = F2A l q.card := by
    simp only [inndiagOrder, F2A, twistedFactor_eq]
    rw [prodR_shift_eq (fun i => tw q.card i)]
  have htw : tw q.card 2 = q.card ^ 2 - 1 := by simp [tw]
  have hDI : diagNumber (.twistedA l q) ∣ inndiagOrder (.twistedA l q) := by
    rw [hI]
    refine (Nat.gcd_dvd_right _ _).trans ((add_one_dvd_sq _).trans ?_)
    rw [← htw]
    exact (dvd_prodR (fun j => tw q.card (j + 1)) (i := 1) le_rfl (by omega)).trans
      (dvd_mul_left _ _)
  have hD1 : 1 ≤ diagNumber (.twistedA l q) := Nat.gcd_pos_of_pos_left _ (by omega)
  have hDB : diagNumber (.twistedA l q) ≤ max 6 B :=
    (Nat.gcd_le_left _ (by omega)).trans (by omega)
  have hxI := dvd_inndiag hx hD1 hDB q.exponent_pos
    (by have := exp_lt hQ3 hb (by omega) hQ hMB; omega) (by norm_num) (by norm_num) hDI h
  rw [hI] at hxI
  exact key hxI

theorem case_BC {l : ℕ} {q : PrimePower} (hl : 2 ≤ l) (h2 : q.p ≠ 2) (hQ : q.card ^ l ≤ M)
    (h : x ∣ (q.card ^ l ^ 2 * ∏ i ∈ Icc 1 l, (q.card ^ (2 * i) - 1)) /
      Nat.gcd 2 (q.card - 1) * Nat.gcd 2 (q.card - 1) * q.exponent * 1) : False := by
  obtain ⟨hQ3, hodd, hb⟩ := pp_facts h2
  have h3l := rank3 hQ3 hQ
  obtain ⟨-, hc2, -⟩ := classStep_sound (classLoop_sound 64 1 hcl l (by omega) h3l)
  have key := famB hx0 hQ3 hodd (by omega) (hc2 hl).2 hQ
  have hI : q.card ^ l ^ 2 * ∏ i ∈ Icc 1 l, (q.card ^ (2 * i) - 1) = FB l q.card := by
    simp only [FB]
    rw [prodR_eq_prod]
  have hDI : Nat.gcd 2 (q.card - 1) ∣ q.card ^ l ^ 2 * ∏ i ∈ Icc 1 l, (q.card ^ (2 * i) - 1) := by
    rw [hI]
    exact (Nat.gcd_dvd_right _ _).trans ((sub_one_dvd_sq _).trans
      ((dvd_prodR (fun i => q.card ^ (2 * i) - 1) (i := 1) le_rfl (by omega)).trans
        (dvd_mul_left _ _)))
  have hD1 : 1 ≤ Nat.gcd 2 (q.card - 1) := Nat.gcd_pos_of_pos_left _ (by omega)
  have hDB : Nat.gcd 2 (q.card - 1) ≤ max 6 B := (Nat.gcd_le_left _ (by omega)).trans (by omega)
  have hxI := dvd_inndiag hx hD1 hDB q.exponent_pos
    (by have := exp_lt hQ3 hb (by omega) hQ hMB; omega) le_rfl (by norm_num) hDI h
  rw [hI] at hxI
  exact key hxI

theorem case_D {l : ℕ} {q : PrimePower} (hl : 4 ≤ l) (h2 : q.p ≠ 2) (hQ : q.card ^ l ≤ M)
    (h : x ∣ inndiagOrder (.D l q) / diagNumber (.D l q) * diagNumber (.D l q) * q.exponent * 6) :
    False := by
  obtain ⟨hQ3, hodd, hb⟩ := pp_facts h2
  have h3l := rank3 hQ3 hQ
  obtain ⟨-, -, hc4⟩ := classStep_sound (classLoop_sound 64 1 hcl l (by omega) h3l)
  have key := famD hx0 hQ3 hodd (by omega) (hc4 hl).1 hQ
  have hI : inndiagOrder (.D l q) = FD l q.card := by
    simp only [inndiagOrder, FD]
    rw [prodR_eq_prod]
  have hDI : diagNumber (.D l q) ∣ inndiagOrder (.D l q) := by
    rw [hI]
    exact (Nat.gcd_dvd_right _ _).trans ((dvd_mul_left _ _).mul_right _)
  have hD1 : 1 ≤ diagNumber (.D l q) := Nat.gcd_pos_of_pos_left _ (by omega)
  have hDB : diagNumber (.D l q) ≤ max 6 B := (Nat.gcd_le_left _ (by omega)).trans (by omega)
  have hxI := dvd_inndiag hx hD1 hDB q.exponent_pos
    (by have := exp_lt hQ3 hb (by omega) hQ hMB; omega) (by norm_num) le_rfl hDI h
  rw [hI] at hxI
  exact key hxI

theorem case_2D {l : ℕ} {q : PrimePower} (hl : 4 ≤ l) (h2 : q.p ≠ 2) (hQ : q.card ^ l ≤ M)
    (h : x ∣ inndiagOrder (.twistedD l q) / diagNumber (.twistedD l q) *
      diagNumber (.twistedD l q) * q.exponent * 6) : False := by
  obtain ⟨hQ3, hodd, hb⟩ := pp_facts h2
  have h3l := rank3 hQ3 hQ
  obtain ⟨-, -, hc4⟩ := classStep_sound (classLoop_sound 64 1 hcl l (by omega) h3l)
  have key := fam2D hx0 hQ3 hodd (by omega) (hc4 hl).2 hQ
  have hI : inndiagOrder (.twistedD l q) = F2D l q.card := by
    simp only [inndiagOrder, F2D]
    rw [prodR_eq_prod]
  have hDI : diagNumber (.twistedD l q) ∣ inndiagOrder (.twistedD l q) := by
    rw [hI]
    exact (Nat.gcd_dvd_right _ _).trans ((dvd_mul_left _ _).mul_right _)
  have hD1 : 1 ≤ diagNumber (.twistedD l q) := Nat.gcd_pos_of_pos_left _ (by omega)
  have hDB : diagNumber (.twistedD l q) ≤ max 6 B :=
    (Nat.gcd_le_left _ (by omega)).trans (by omega)
  have hxI := dvd_inndiag hx hD1 hDB q.exponent_pos
    (by have := exp_lt hQ3 hb (by omega) hQ hMB; omega) (by norm_num) le_rfl hDI h
  rw [hI] at hxI
  exact key hxI

end

/-- The exceptional families: `x ∣ F(Q) * c` is impossible when `F(Q)` is not divisible. -/
theorem case_exc {x I D b g B F : ℕ} (hx : Nat.Coprime x (max 6 B).factorial)
    (hD1 : 1 ≤ D) (hD : D ≤ 6) (hb1 : 1 ≤ b) (hbB : b < B) (hg1 : 1 ≤ g) (hg : g ≤ 6)
    (hDI : D ∣ I) (hIF : I = F) (key : ¬ x ∣ F) (hdv : x ∣ I / D * D * b * g) : False := by
  have := dvd_inndiag hx hD1 (by omega) hb1 (by omega) hg1 hg hDI hdv
  rw [hIF] at this
  exact key this

end Kourovka.Proved.C1
