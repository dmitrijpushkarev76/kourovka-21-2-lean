import KourovkaLean.Proved.StatementC1Sound1

/-!
# Statement C1: the order polynomials

For every family: `F(Q) ≤ Q^D`, `F` is monotone and positive for `Q ≥ 3`, hence `typeCheck`
gives `x ∤ F(Q)` (or the fallback) for every odd `Q ≥ 3` with `Q^h ≤ M`.
-/

namespace Kourovka.Proved.C1

/-! ## Factors -/

theorem psub_mono {a b : ℕ} (hab : a ≤ b) (i : ℕ) : a ^ i - 1 ≤ b ^ i - 1 :=
  Nat.sub_le_sub_right (Nat.pow_le_pow_left hab i) 1

theorem padd_mono {a b : ℕ} (hab : a ≤ b) (i : ℕ) : a ^ i + 1 ≤ b ^ i + 1 :=
  Nat.add_le_add_right (Nat.pow_le_pow_left hab i) 1

theorem psub_pos {Q i : ℕ} (hQ : 2 ≤ Q) (hi : 1 ≤ i) : 0 < Q ^ i - 1 := by
  have : Q ≤ Q ^ i := Nat.le_self_pow (by omega) Q
  omega

theorem padd_le {Q : ℕ} (hQ : 2 ≤ Q) (i : ℕ) : Q ^ i + 1 ≤ Q ^ (i + 1) := by
  rw [pow_succ]
  have : 1 ≤ Q ^ i := Nat.one_le_pow _ _ (by omega)
  nlinarith

theorem tw_le {Q : ℕ} (hQ : 2 ≤ Q) (i : ℕ) : tw Q i ≤ Q ^ (i + 1) := by
  unfold tw
  split_ifs
  · exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  · exact padd_le hQ i

theorem tw_mono {a b : ℕ} (hab : a ≤ b) (i : ℕ) : tw a i ≤ tw b i := by
  unfold tw
  split_ifs
  · exact psub_mono hab i
  · exact padd_mono hab i

theorem tw_pos {Q i : ℕ} (hQ : 2 ≤ Q) (hi : 1 ≤ i) : 0 < tw Q i := by
  unfold tw
  split_ifs
  · exact psub_pos hQ hi
  · omega

/-! ## Classical families -/

theorem FA_bound (l Q : ℕ) : FA l Q ≤ Q ^ DA l := by
  unfold FA DA
  rw [pow_add]
  exact Nat.mul_le_mul le_rfl (prodR_le_pow (fun _ _ => Nat.sub_le _ _) l)

theorem FA_mono (l : ℕ) {a b : ℕ} (hab : a ≤ b) : FA l a ≤ FA l b :=
  Nat.mul_le_mul (Nat.pow_le_pow_left hab _) (prodR_mono (fun _ _ => psub_mono hab _) l)

theorem FA_pos (l : ℕ) {Q : ℕ} (hQ : 2 ≤ Q) : 0 < FA l Q :=
  Nat.mul_pos (pow_pos (by omega) _) (prodR_pos (fun _ _ => psub_pos hQ (by omega)) l)

theorem F2A_bound (l : ℕ) {Q : ℕ} (hQ : 2 ≤ Q) : F2A l Q ≤ Q ^ D2A l := by
  unfold F2A D2A
  rw [pow_add]
  exact Nat.mul_le_mul le_rfl (prodR_le_pow (fun i _ => tw_le hQ (i + 1)) l)

theorem F2A_mono (l : ℕ) {a b : ℕ} (hab : a ≤ b) : F2A l a ≤ F2A l b :=
  Nat.mul_le_mul (Nat.pow_le_pow_left hab _) (prodR_mono (fun _ _ => tw_mono hab _) l)

theorem F2A_pos (l : ℕ) {Q : ℕ} (hQ : 2 ≤ Q) : 0 < F2A l Q :=
  Nat.mul_pos (pow_pos (by omega) _) (prodR_pos (fun _ _ => tw_pos hQ (by omega)) l)

theorem FB_bound (l Q : ℕ) : FB l Q ≤ Q ^ DB l := by
  unfold FB DB
  rw [pow_add]
  exact Nat.mul_le_mul le_rfl (prodR_le_pow (fun _ _ => Nat.sub_le _ _) l)

theorem FB_mono (l : ℕ) {a b : ℕ} (hab : a ≤ b) : FB l a ≤ FB l b :=
  Nat.mul_le_mul (Nat.pow_le_pow_left hab _) (prodR_mono (fun _ _ => psub_mono hab _) l)

theorem FB_pos (l : ℕ) {Q : ℕ} (hQ : 2 ≤ Q) : 0 < FB l Q :=
  Nat.mul_pos (pow_pos (by omega) _) (prodR_pos (fun _ _ => psub_pos hQ (by omega)) l)

theorem FD_bound (l Q : ℕ) : FD l Q ≤ Q ^ DD l := by
  unfold FD DD
  rw [pow_add, pow_add]
  exact Nat.mul_le_mul (Nat.mul_le_mul le_rfl (Nat.sub_le _ _))
    (prodR_le_pow (fun _ _ => Nat.sub_le _ _) _)

theorem FD_mono (l : ℕ) {a b : ℕ} (hab : a ≤ b) : FD l a ≤ FD l b :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hab _) (psub_mono hab _))
    (prodR_mono (fun _ _ => psub_mono hab _) _)

theorem FD_pos {l : ℕ} (hl : 1 ≤ l) {Q : ℕ} (hQ : 2 ≤ Q) : 0 < FD l Q :=
  Nat.mul_pos (Nat.mul_pos (pow_pos (by omega) _) (psub_pos hQ hl))
    (prodR_pos (fun _ _ => psub_pos hQ (by omega)) _)

theorem F2D_bound (l : ℕ) {Q : ℕ} (hQ : 2 ≤ Q) : F2D l Q ≤ Q ^ D2D l := by
  unfold F2D D2D
  rw [pow_add, pow_add]
  exact Nat.mul_le_mul (Nat.mul_le_mul le_rfl (padd_le hQ l))
    (prodR_le_pow (fun _ _ => Nat.sub_le _ _) _)

theorem F2D_mono (l : ℕ) {a b : ℕ} (hab : a ≤ b) : F2D l a ≤ F2D l b :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hab _) (padd_mono hab _))
    (prodR_mono (fun _ _ => psub_mono hab _) _)

theorem F2D_pos (l : ℕ) {Q : ℕ} (hQ : 2 ≤ Q) : 0 < F2D l Q :=
  Nat.mul_pos (Nat.mul_pos (pow_pos (by omega) _) (by omega))
    (prodR_pos (fun _ _ => psub_pos hQ (by omega)) _)

theorem tri_pos {l : ℕ} (hl : 1 ≤ l) : 1 ≤ l * (l + 1) / 2 := by
  have : 2 ≤ l * (l + 1) := by nlinarith
  omega

/-! ## Exceptional families -/

theorem FG2_bound (Q : ℕ) : FG2 Q ≤ Q ^ 14 := by
  unfold FG2
  calc Q ^ 6 * ((Q ^ 2 - 1) * (Q ^ 6 - 1)) ≤ Q ^ 6 * (Q ^ 2 * Q ^ 6) :=
        Nat.mul_le_mul le_rfl (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _))
    _ = Q ^ 14 := by ring

theorem F3D4_bound {Q : ℕ} (hQ : 2 ≤ Q) : F3D4 Q ≤ Q ^ 29 := by
  unfold F3D4
  have h4 : 2 ≤ Q ^ 4 := (Nat.le_self_pow (by norm_num) Q).trans' hQ
  have h8 : Q ^ 8 = Q ^ 4 * Q ^ 4 := by ring
  have h9 : Q ^ 9 = Q * Q ^ 8 := by ring
  have hk : Q ^ 8 + Q ^ 4 + 1 ≤ Q ^ 9 := by
    rw [h9, h8]
    nlinarith
  calc Q ^ 12 * ((Q ^ 8 + Q ^ 4 + 1) * (Q ^ 6 - 1) * (Q ^ 2 - 1))
      ≤ Q ^ 12 * (Q ^ 9 * Q ^ 6 * Q ^ 2) :=
        Nat.mul_le_mul le_rfl (Nat.mul_le_mul (Nat.mul_le_mul hk (Nat.sub_le _ _)) (Nat.sub_le _ _))
    _ = Q ^ 29 := by ring

theorem FF4_bound (Q : ℕ) : FF4 Q ≤ Q ^ 52 := by
  unfold FF4
  calc Q ^ 24 * ((Q ^ 2 - 1) * (Q ^ 6 - 1) * (Q ^ 8 - 1) * (Q ^ 12 - 1))
      ≤ Q ^ 24 * (Q ^ 2 * Q ^ 6 * Q ^ 8 * Q ^ 12) := by
        gcongr <;> exact Nat.sub_le _ _
    _ = Q ^ 52 := by ring

theorem FE6_bound (Q : ℕ) : FE6 Q ≤ Q ^ 78 := by
  unfold FE6
  calc Q ^ 36 * ((Q ^ 2 - 1) * (Q ^ 5 - 1) * (Q ^ 6 - 1) * (Q ^ 8 - 1) * (Q ^ 9 - 1) *
        (Q ^ 12 - 1)) ≤ Q ^ 36 * (Q ^ 2 * Q ^ 5 * Q ^ 6 * Q ^ 8 * Q ^ 9 * Q ^ 12) := by
        gcongr <;> exact Nat.sub_le _ _
    _ = Q ^ 78 := by ring

theorem F2E6_bound {Q : ℕ} (hQ : 2 ≤ Q) : F2E6 Q ≤ Q ^ 80 := by
  unfold F2E6
  calc Q ^ 36 * ((Q ^ 2 - 1) * (Q ^ 5 + 1) * (Q ^ 6 - 1) * (Q ^ 8 - 1) * (Q ^ 9 + 1) *
        (Q ^ 12 - 1)) ≤ Q ^ 36 * (Q ^ 2 * Q ^ (5 + 1) * Q ^ 6 * Q ^ 8 * Q ^ (9 + 1) * Q ^ 12) := by
        gcongr
        all_goals first | exact Nat.sub_le _ _ | exact padd_le hQ _
    _ = Q ^ 80 := by ring

theorem FE7_bound (Q : ℕ) : FE7 Q ≤ Q ^ 133 := by
  unfold FE7
  calc Q ^ 63 * ((Q ^ 2 - 1) * (Q ^ 6 - 1) * (Q ^ 8 - 1) * (Q ^ 10 - 1) * (Q ^ 12 - 1) *
        (Q ^ 14 - 1) * (Q ^ 18 - 1))
      ≤ Q ^ 63 * (Q ^ 2 * Q ^ 6 * Q ^ 8 * Q ^ 10 * Q ^ 12 * Q ^ 14 * Q ^ 18) := by
        gcongr <;> exact Nat.sub_le _ _
    _ = Q ^ 133 := by ring

theorem FE8_bound (Q : ℕ) : FE8 Q ≤ Q ^ 248 := by
  unfold FE8
  calc Q ^ 120 * ((Q ^ 2 - 1) * (Q ^ 8 - 1) * (Q ^ 12 - 1) * (Q ^ 14 - 1) * (Q ^ 18 - 1) *
        (Q ^ 20 - 1) * (Q ^ 24 - 1) * (Q ^ 30 - 1))
      ≤ Q ^ 120 * (Q ^ 2 * Q ^ 8 * Q ^ 12 * Q ^ 14 * Q ^ 18 * Q ^ 20 * Q ^ 24 * Q ^ 30) := by
        gcongr <;> exact Nat.sub_le _ _
    _ = Q ^ 248 := by ring

theorem FG2_mono {a b : ℕ} (hab : a ≤ b) : FG2 a ≤ FG2 b := by
  unfold FG2
  gcongr

theorem F3D4_mono {a b : ℕ} (hab : a ≤ b) : F3D4 a ≤ F3D4 b := by
  unfold F3D4
  gcongr

theorem FF4_mono {a b : ℕ} (hab : a ≤ b) : FF4 a ≤ FF4 b := by
  unfold FF4
  gcongr

theorem FE6_mono {a b : ℕ} (hab : a ≤ b) : FE6 a ≤ FE6 b := by
  unfold FE6
  gcongr

theorem F2E6_mono {a b : ℕ} (hab : a ≤ b) : F2E6 a ≤ F2E6 b := by
  unfold F2E6
  gcongr

theorem FE7_mono {a b : ℕ} (hab : a ≤ b) : FE7 a ≤ FE7 b := by
  unfold FE7
  gcongr

theorem FE8_mono {a b : ℕ} (hab : a ≤ b) : FE8 a ≤ FE8 b := by
  unfold FE8
  gcongr

theorem FG2_pos {Q : ℕ} (hQ : 2 ≤ Q) : 0 < FG2 Q := by
  unfold FG2
  refine Nat.mul_pos (pow_pos (by omega) _) ?_
  repeat' apply Nat.mul_pos
  all_goals exact psub_pos hQ (by norm_num)

theorem F3D4_pos {Q : ℕ} (hQ : 2 ≤ Q) : 0 < F3D4 Q := by
  unfold F3D4
  refine Nat.mul_pos (pow_pos (by omega) _) ?_
  repeat' apply Nat.mul_pos
  all_goals first | exact psub_pos hQ (by norm_num) | positivity

theorem FF4_pos {Q : ℕ} (hQ : 2 ≤ Q) : 0 < FF4 Q := by
  unfold FF4
  refine Nat.mul_pos (pow_pos (by omega) _) ?_
  repeat' apply Nat.mul_pos
  all_goals exact psub_pos hQ (by norm_num)

theorem FE6_pos {Q : ℕ} (hQ : 2 ≤ Q) : 0 < FE6 Q := by
  unfold FE6
  refine Nat.mul_pos (pow_pos (by omega) _) ?_
  repeat' apply Nat.mul_pos
  all_goals exact psub_pos hQ (by norm_num)

theorem F2E6_pos {Q : ℕ} (hQ : 2 ≤ Q) : 0 < F2E6 Q := by
  unfold F2E6
  refine Nat.mul_pos (pow_pos (by omega) _) ?_
  repeat' apply Nat.mul_pos
  all_goals first | exact psub_pos hQ (by norm_num) | positivity

theorem FE7_pos {Q : ℕ} (hQ : 2 ≤ Q) : 0 < FE7 Q := by
  unfold FE7
  refine Nat.mul_pos (pow_pos (by omega) _) ?_
  repeat' apply Nat.mul_pos
  all_goals exact psub_pos hQ (by norm_num)

theorem FE8_pos {Q : ℕ} (hQ : 2 ≤ Q) : 0 < FE8 Q := by
  unfold FE8
  refine Nat.mul_pos (pow_pos (by omega) _) ?_
  repeat' apply Nat.mul_pos
  all_goals exact psub_pos hQ (by norm_num)

/-! ## The conclusions for the families -/

section
variable {x M : ℕ} (hx : x ≠ 0) {Q : ℕ} (hQ : 3 ≤ Q) (hodd : Q % 2 = 1)
include hx hQ hodd

theorem famA {l : ℕ} {extra : ℕ → Bool} (hl : 1 ≤ l)
    (hc : typeCheck (FA l) l (DA l) x M (Nat.log2 M) (Nat.log2 x) extra = true)
    (hQM : Q ^ l ≤ M) : ¬ x ∣ FA l Q ∨ extra Q = true :=
  typeCheck_sound hl ((tri_pos hl).trans (Nat.le_add_right _ _)) hx (fun Q _ => FA_bound l Q)
    (fun _ _ _ h => FA_mono l h) (fun _ h => FA_pos l (by omega)) hc Q hQ hodd hQM

theorem fam2A {l : ℕ} (hl : 1 ≤ l)
    (hc : typeCheck (F2A l) l (D2A l) x M (Nat.log2 M) (Nat.log2 x) noExtra = true)
    (hQM : Q ^ l ≤ M) : ¬ x ∣ F2A l Q := by
  have := typeCheck_sound hl ((tri_pos hl).trans (Nat.le_add_right _ _)) hx
    (fun Q h => F2A_bound l (by omega)) (fun _ _ _ h => F2A_mono l h)
    (fun _ h => F2A_pos l (by omega)) hc Q hQ hodd hQM
  simpa [noExtra] using this

theorem famB {l : ℕ} (hl : 1 ≤ l)
    (hc : typeCheck (FB l) l (DB l) x M (Nat.log2 M) (Nat.log2 x) noExtra = true)
    (hQM : Q ^ l ≤ M) : ¬ x ∣ FB l Q := by
  have := typeCheck_sound hl ((Nat.one_le_pow _ _ (by omega)).trans (Nat.le_add_right _ _)) hx
    (fun Q _ => FB_bound l Q) (fun _ _ _ h => FB_mono l h)
    (fun _ h => FB_pos l (by omega)) hc Q hQ hodd hQM
  simpa [noExtra] using this

theorem famD {l : ℕ} (hl : 1 ≤ l)
    (hc : typeCheck (FD l) l (DD l) x M (Nat.log2 M) (Nat.log2 x) noExtra = true)
    (hQM : Q ^ l ≤ M) : ¬ x ∣ FD l Q := by
  have := typeCheck_sound hl (by unfold DD; omega) hx
    (fun Q _ => FD_bound l Q) (fun _ _ _ h => FD_mono l h)
    (fun _ h => FD_pos hl (by omega)) hc Q hQ hodd hQM
  simpa [noExtra] using this

theorem fam2D {l : ℕ} (hl : 1 ≤ l)
    (hc : typeCheck (F2D l) l (D2D l) x M (Nat.log2 M) (Nat.log2 x) noExtra = true)
    (hQM : Q ^ l ≤ M) : ¬ x ∣ F2D l Q := by
  have := typeCheck_sound hl (by unfold D2D; omega) hx
    (fun Q h => F2D_bound l (by omega)) (fun _ _ _ h => F2D_mono l h)
    (fun _ h => F2D_pos l (by omega)) hc Q hQ hodd hQM
  simpa [noExtra] using this

theorem famExc {F : ℕ → ℕ} {h D : ℕ} (hh : 1 ≤ h) (hD : 1 ≤ D)
    (hbound : ∀ Q, 3 ≤ Q → F Q ≤ Q ^ D) (hmono : ∀ a b, 3 ≤ a → a ≤ b → F a ≤ F b)
    (hpos : ∀ a, 3 ≤ a → 0 < F a)
    (hc : typeCheck F h D x M (Nat.log2 M) (Nat.log2 x) noExtra = true)
    (hQM : Q ^ h ≤ M) : ¬ x ∣ F Q := by
  have := typeCheck_sound hh hD hx hbound hmono hpos hc Q hQ hodd hQM
  simpa [noExtra] using this

end

/-- The seven exceptional families with `excCheck`. -/
theorem excCheck_all {x M : ℕ} (hx : x ≠ 0) (h : excCheck x M (Nat.log2 M) (Nat.log2 x) = true)
    {Q : ℕ} (hQ : 3 ≤ Q) (hodd : Q % 2 = 1) :
    (Q ^ 2 ≤ M → ¬ x ∣ FG2 Q) ∧ (Q ^ 4 ≤ M → ¬ x ∣ F3D4 Q) ∧ (Q ^ 7 ≤ M → ¬ x ∣ FF4 Q) ∧
      (Q ^ 10 ≤ M → ¬ x ∣ FE6 Q) ∧ (Q ^ 10 ≤ M → ¬ x ∣ F2E6 Q) ∧
      (Q ^ 16 ≤ M → ¬ x ∣ FE7 Q) ∧ (Q ^ 28 ≤ M → ¬ x ∣ FE8 Q) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := excCheck_sound h
  refine ⟨famExc hx hQ hodd (by norm_num) (by norm_num) (fun Q _ => FG2_bound Q)
      (fun _ _ _ h => FG2_mono h) (fun _ h => FG2_pos (by omega)) h1,
    famExc hx hQ hodd (by norm_num) (by norm_num) (fun Q h => F3D4_bound (by omega))
      (fun _ _ _ h => F3D4_mono h) (fun _ h => F3D4_pos (by omega)) h2,
    famExc hx hQ hodd (by norm_num) (by norm_num) (fun Q _ => FF4_bound Q)
      (fun _ _ _ h => FF4_mono h) (fun _ h => FF4_pos (by omega)) h3,
    famExc hx hQ hodd (by norm_num) (by norm_num) (fun Q _ => FE6_bound Q)
      (fun _ _ _ h => FE6_mono h) (fun _ h => FE6_pos (by omega)) h4,
    famExc hx hQ hodd (by norm_num) (by norm_num) (fun Q h => F2E6_bound (by omega))
      (fun _ _ _ h => F2E6_mono h) (fun _ h => F2E6_pos (by omega)) h5,
    famExc hx hQ hodd (by norm_num) (by norm_num) (fun Q _ => FE7_bound Q)
      (fun _ _ _ h => FE7_mono h) (fun _ h => FE7_pos (by omega)) h6,
    famExc hx hQ hodd (by norm_num) (by norm_num) (fun Q _ => FE8_bound Q)
      (fun _ _ _ h => FE8_mono h) (fun _ h => FE8_pos (by omega)) h7⟩

end Kourovka.Proved.C1
