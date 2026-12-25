import KourovkaLean.Proved.StatementC1Bridge2

/-!
# Statement C1: all constructors of `LieTypeIndex`
-/

namespace Kourovka.Proved.C1

open Finset Kourovka.Allowed TauCeti

theorem dvd_FE6 (Q : ℕ) : Q ^ 2 - 1 ∣ FE6 Q :=
  Dvd.dvd.mul_left ((((((dvd_refl _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _) _

theorem dvd_F2E6 (Q : ℕ) : Q ^ 2 - 1 ∣ F2E6 Q :=
  Dvd.dvd.mul_left ((((((dvd_refl _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _) _

theorem dvd_FE7 (Q : ℕ) : Q ^ 2 - 1 ∣ FE7 Q :=
  Dvd.dvd.mul_left (((((((dvd_refl _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right
    _).mul_right _) _

/-- No group of Lie type of odd characteristic in the range of C1 has `x ∣ |T| d b g`. -/
theorem lie_false {sp : Bool} {n f x M B : ℕ} (hx0 : x ≠ 0) (hMB : M < 3 ^ B)
    (hx : Nat.Coprime x (max 6 B).factorial)
    (hcl : classLoop x M (Nat.log2 M) (Nat.log2 x) (extraA sp n f) 64 1 = true)
    (hexc : excCheck x M (Nat.log2 M) (Nat.log2 x) = true)
    (hree : reeLoop x M 64 1 = true)
    (d : LieTypeIndex) (hd : d.InStandardRange) (hchar : d.characteristic ≠ 2)
    (hQ : d.fieldOrder ^ gapH d ≤ M) (hdvd : lieOrder d ∣ ord sp n f)
    (h : x ∣ lieOrder d * diagNumber d * d.fieldExponent * gapG d) : False := by
  cases d with
  | A l q => exact case_A hx0 hMB hx hcl hd hchar hQ hdvd h
  | twistedA l q => exact case_2A hx0 hMB hx hcl hd hchar hQ h
  | B l q => exact case_BC hx0 hMB hx hcl hd.1 hchar hQ h
  | C l q =>
    have hl : 3 ≤ l := hd.1
    exact case_BC (l := l) (q := q) hx0 hMB hx hcl (by omega) hchar hQ h
  | D l q => exact case_D hx0 hMB hx hcl hd hchar hQ h
  | twistedD l q => exact case_2D hx0 hMB hx hcl hd hchar hQ h
  | E6 q =>
    obtain ⟨hQ3, hodd, hb⟩ := pp_facts hchar
    have hQ' : q.card ^ 10 ≤ M := hQ
    exact case_exc (I := inndiagOrder (.E6 q)) (D := diagNumber (.E6 q)) (b := q.exponent)
      (g := 2) (F := FE6 q.card) hx (Nat.gcd_pos_of_pos_left _ (by norm_num))
      ((Nat.gcd_le_left _ (by norm_num)).trans (by norm_num)) q.exponent_pos
      (exp_lt hQ3 hb (by norm_num) hQ' hMB) (by norm_num) (by norm_num)
      ((Nat.gcd_dvd_right _ _).trans ((sub_one_dvd_sq _).trans (dvd_FE6 _))) rfl
      ((excCheck_all hx0 hexc hQ3 hodd).2.2.2.1 hQ') h
  | E7 q =>
    obtain ⟨hQ3, hodd, hb⟩ := pp_facts hchar
    have hQ' : q.card ^ 16 ≤ M := hQ
    exact case_exc (I := inndiagOrder (.E7 q)) (D := diagNumber (.E7 q)) (b := q.exponent)
      (g := 1) (F := FE7 q.card) hx (Nat.gcd_pos_of_pos_left _ (by norm_num))
      ((Nat.gcd_le_left _ (by norm_num)).trans (by norm_num)) q.exponent_pos
      (exp_lt hQ3 hb (by norm_num) hQ' hMB) le_rfl (by norm_num)
      ((Nat.gcd_dvd_right _ _).trans ((sub_one_dvd_sq _).trans (dvd_FE7 _))) rfl
      ((excCheck_all hx0 hexc hQ3 hodd).2.2.2.2.2.1 hQ') h
  | E8 q =>
    obtain ⟨hQ3, hodd, hb⟩ := pp_facts hchar
    have hQ' : q.card ^ 28 ≤ M := hQ
    exact case_exc (I := inndiagOrder (.E8 q)) (D := 1) (b := q.exponent)
      (g := 1) (F := FE8 q.card) hx le_rfl (by norm_num) q.exponent_pos
      (exp_lt hQ3 hb (by norm_num) hQ' hMB) le_rfl (by norm_num) (one_dvd _) rfl
      ((excCheck_all hx0 hexc hQ3 hodd).2.2.2.2.2.2 hQ') h
  | F4 q =>
    obtain ⟨hQ3, hodd, hb⟩ := pp_facts hchar
    have hQ' : q.card ^ 7 ≤ M := hQ
    exact case_exc (I := inndiagOrder (.F4 q)) (D := 1) (b := q.exponent)
      (g := 1) (F := FF4 q.card) hx le_rfl (by norm_num) q.exponent_pos
      (exp_lt hQ3 hb (by norm_num) hQ' hMB) le_rfl (by norm_num) (one_dvd _) rfl
      ((excCheck_all hx0 hexc hQ3 hodd).2.2.1 hQ') h
  | G2 q =>
    obtain ⟨hQ3, hodd, hb⟩ := pp_facts hchar
    have hQ' : q.card ^ 2 ≤ M := hQ
    exact case_exc (I := inndiagOrder (.G2 q)) (D := 1) (b := q.exponent)
      (g := 2) (F := FG2 q.card) hx le_rfl (by norm_num) q.exponent_pos
      (exp_lt hQ3 hb (by norm_num) hQ' hMB) (by norm_num) (by norm_num) (one_dvd _) rfl
      ((excCheck_all hx0 hexc hQ3 hodd).1 hQ') h
  | twistedE6 q =>
    obtain ⟨hQ3, hodd, hb⟩ := pp_facts hchar
    have hQ' : q.card ^ 10 ≤ M := hQ
    exact case_exc (I := inndiagOrder (.twistedE6 q)) (D := diagNumber (.twistedE6 q))
      (b := q.exponent) (g := 2) (F := F2E6 q.card) hx (Nat.gcd_pos_of_pos_left _ (by norm_num))
      ((Nat.gcd_le_left _ (by norm_num)).trans (by norm_num)) q.exponent_pos
      (exp_lt hQ3 hb (by norm_num) hQ' hMB) (by norm_num) (by norm_num)
      ((Nat.gcd_dvd_right _ _).trans ((add_one_dvd_sq _).trans (dvd_F2E6 _))) rfl
      ((excCheck_all hx0 hexc hQ3 hodd).2.2.2.2.1 hQ') h
  | trialityD4 q =>
    obtain ⟨hQ3, hodd, hb⟩ := pp_facts hchar
    have hQ' : q.card ^ 4 ≤ M := hQ
    exact case_exc (I := inndiagOrder (.trialityD4 q)) (D := 1) (b := q.exponent)
      (g := 3) (F := F3D4 q.card) hx le_rfl (by norm_num) q.exponent_pos
      (exp_lt hQ3 hb (by norm_num) hQ' hMB) (by norm_num) (by norm_num) (one_dvd _) rfl
      ((excCheck_all hx0 hexc hQ3 hodd).2.1 hQ') h
  | suzuki m => exact hchar rfl
  | reeG2 m =>
    have hm : 1 ≤ m := hd
    have h3 : 3 ^ (2 * m + 1) ≤ M := by
      have : (LieTypeIndex.reeG2 m).fieldOrder ^ gapH (.reeG2 m) = 3 ^ (2 * m + 1) := by
        simp [gapH]
      omega
    have key := reeLoop_sound 64 1 hree m hm h3
    exact case_exc (I := inndiagOrder (.reeG2 m)) (D := 1) (b := 2 * m + 1)
      (g := 1) (F := FR (3 ^ (2 * m + 1))) hx le_rfl (by norm_num) (by omega)
      (lt_of_pow3 h3 hMB) le_rfl (by norm_num) (one_dvd _) rfl
      (fun hd => key (Nat.mod_eq_zero_of_dvd hd)) h
  | reeF4 m => exact hchar rfl
  | tits => exact hchar rfl

end Kourovka.Proved.C1
