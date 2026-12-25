import KourovkaLean.Proved.StatementC1Defs
import Mathlib.Tactic

/-!
# Statement C1: soundness of the generic loops

`downLoop`, `rootHi`, `typeCheck`, `classLoop`, `excCheck`, `reeLoop`, `certLoop`.
-/

namespace Kourovka.Proved.C1

/-! ## `prodR` and `sumR` -/

theorem prodR_le_pow {g e : ℕ → ℕ} {Q : ℕ} (h : ∀ i, 1 ≤ i → g i ≤ Q ^ e i) (k : ℕ) :
    prodR g k ≤ Q ^ sumR e k := by
  induction k with
  | zero => simp [prodR, sumR]
  | succ k ih =>
    simp only [prodR, sumR, pow_add]
    exact Nat.mul_le_mul ih (h _ (by omega))

theorem prodR_mono {g g' : ℕ → ℕ} (h : ∀ i, 1 ≤ i → g i ≤ g' i) (k : ℕ) :
    prodR g k ≤ prodR g' k := by
  induction k with
  | zero => simp [prodR]
  | succ k ih => exact Nat.mul_le_mul ih (h _ (by omega))

theorem prodR_pos {g : ℕ → ℕ} (h : ∀ i, 1 ≤ i → 0 < g i) (k : ℕ) : 0 < prodR g k := by
  induction k with
  | zero => simp [prodR]
  | succ k ih => exact Nat.mul_pos ih (h _ (by omega))

theorem dvd_prodR (g : ℕ → ℕ) {i k : ℕ} (hi : 1 ≤ i) (hk : i ≤ k) : g i ∣ prodR g k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_or_ge i (k + 1) with h | h
    · exact (ih (by omega)).trans (dvd_mul_right _ _)
    · have : i = k + 1 := by omega
      subst this
      exact dvd_mul_left _ _

/-! ## The loop over `Q` -/

theorem downStep_eq_true {x v : ℕ} {ex rest : Bool} (h : downStep x v ex rest = true) :
    v < x ∨ ((v % x ≠ 0 ∨ ex = true) ∧ rest = true) := by
  unfold downStep at h
  split_ifs at h with hv
  · exact .inl hv
  · right
    simpa [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne] using h

theorem downLoop_sound {F : ℕ → ℕ} {x : ℕ} {extra : ℕ → Bool}
    (hmono : ∀ a b, 3 ≤ a → a ≤ b → F a ≤ F b) (hpos : ∀ a, 3 ≤ a → 0 < F a) :
    ∀ k Q, downLoop F x extra k Q = true → ∀ Q', 3 ≤ Q' → Q' ≤ Q → Q' % 2 = Q % 2 →
      ¬ x ∣ F Q' ∨ extra Q' = true := by
  intro k
  induction k with
  | zero =>
    intro Q h Q' h3 hle _
    simp only [downLoop, decide_eq_true_eq] at h
    omega
  | succ k ih =>
    intro Q h Q' h3 hle hpar
    simp only [downLoop] at h
    split_ifs at h with hQ
    · omega
    · rcases downStep_eq_true h with hv | ⟨h1, h2⟩
      · left
        intro hd
        have := Nat.le_of_dvd (hpos Q' h3) hd
        have := hmono Q' Q h3 hle
        omega
      · rcases Nat.eq_or_lt_of_le hle with heq | hlt
        · subst heq
          rcases h1 with h1 | h1
          · exact .inl fun hd => h1 (Nat.mod_eq_zero_of_dvd hd)
          · exact .inr h1
        · exact ih (Q - 2) h2 Q' h3 (by omega) (by omega)

theorem rootHi_spec (M h : ℕ) : ∀ k lo hi, M < hi ^ h → M < (rootHi M h k lo hi) ^ h := by
  intro k
  induction k with
  | zero => intro lo hi hhi; simpa [rootHi] using hhi
  | succ k ih =>
    intro lo hi hhi
    simp only [rootHi]
    split_ifs with h1 h2
    · exact hhi
    · exact ih _ _ hhi
    · exact ih _ _ (by omega)

theorem start_spec {M h : ℕ} (hh : 1 ≤ h) : M < (2 ^ (Nat.log2 M / h + 1)) ^ h := by
  rw [← pow_mul]
  calc M < 2 ^ (Nat.log2 M + 1) := Nat.lt_log2_self
    _ ≤ 2 ^ ((Nat.log2 M / h + 1) * h) := by
      apply Nat.pow_le_pow_right (by norm_num)
      have := Nat.lt_mul_div_succ (Nat.log2 M) (b := h) (by omega)
      rw [Nat.mul_comm] at this
      omega

theorem topOdd_spec {r Q : ℕ} (hQ : Q < r) (hodd : Q % 2 = 1) :
    Q ≤ topOdd r ∧ Q % 2 = topOdd r % 2 := by
  unfold topOdd
  split_ifs with h <;> omega

/-- Soundness of one Lie family. -/
theorem typeCheck_sound {F : ℕ → ℕ} {h D x M : ℕ} {extra : ℕ → Bool}
    (hh : 1 ≤ h) (hD : 1 ≤ D) (hx : x ≠ 0)
    (hbound : ∀ Q, 3 ≤ Q → F Q ≤ Q ^ D)
    (hmono : ∀ a b, 3 ≤ a → a ≤ b → F a ≤ F b) (hpos : ∀ a, 3 ≤ a → 0 < F a)
    (hc : typeCheck F h D x M (Nat.log2 M) (Nat.log2 x) extra = true) :
    ∀ Q, 3 ≤ Q → Q % 2 = 1 → Q ^ h ≤ M → ¬ x ∣ F Q ∨ extra Q = true := by
  intro Q hQ3 hodd hQM
  unfold typeCheck at hc
  split_ifs at hc with hcheap
  · left
    have hlt : Q ^ D < x := by
      by_contra hge
      push Not at hge
      have h1 : x ^ h ≤ (Q ^ D) ^ h := Nat.pow_le_pow_left hge h
      have h2 : (Q ^ D) ^ h = (Q ^ h) ^ D := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      have h3 : (Q ^ h) ^ D ≤ M ^ D := Nat.pow_le_pow_left hQM D
      have h4 : M ^ D < (2 ^ (Nat.log2 M + 1)) ^ D :=
        Nat.pow_lt_pow_left Nat.lt_log2_self (by omega)
      have h5 : (2 ^ (Nat.log2 M + 1)) ^ D ≤ (2 ^ Nat.log2 x) ^ h := by
        rw [← pow_mul, ← pow_mul]
        apply Nat.pow_le_pow_right (by norm_num)
        rw [Nat.mul_comm (Nat.log2 x)]
        linarith [hcheap]
      have h6 : (2 ^ Nat.log2 x) ^ h ≤ x ^ h := Nat.pow_le_pow_left (Nat.log2_self_le hx) h
      omega
    intro hd
    have := Nat.le_of_dvd (hpos Q hQ3) hd
    have := hbound Q hQ3
    omega
  · have hr := rootHi_spec M h 64 0 _ (start_spec (M := M) hh)
    set r := rootHi M h 64 0 (2 ^ (Nat.log2 M / h + 1))
    have hQr : Q < r := by
      by_contra hge
      push Not at hge
      have := Nat.pow_le_pow_left hge h
      omega
    obtain ⟨h1, h2⟩ := topOdd_spec hQr hodd
    exact downLoop_sound hmono hpos _ _ hc Q hQ3 h1 h2

/-! ## Classical families, exceptional families, Ree groups -/

theorem classLoop_sound {x M e s : ℕ} {extra : ℕ → Bool} :
    ∀ k l, classLoop x M e s extra k l = true →
      ∀ l', l ≤ l' → 3 ^ l' ≤ M → classStep x M e s l' extra = true := by
  intro k
  induction k with
  | zero =>
    intro l h l' hl h3
    simp only [classLoop, decide_eq_true_eq] at h
    have := Nat.pow_le_pow_right (show 0 < 3 by norm_num) hl
    omega
  | succ k ih =>
    intro l h l' hl h3
    simp only [classLoop] at h
    split_ifs at h with hM
    · have := Nat.pow_le_pow_right (show 0 < 3 by norm_num) hl
      omega
    · rw [Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hl with heq | hlt
      · subst heq; exact h.1
      · exact ih (l + 1) h.2 l' (by omega) h3

theorem classStep_sound {x M e s l : ℕ} {extra : ℕ → Bool}
    (h : classStep x M e s l extra = true) :
    typeCheck (FA l) l (DA l) x M e s (if l = 1 then extra else noExtra) = true ∧
      (2 ≤ l → typeCheck (F2A l) l (D2A l) x M e s noExtra = true ∧
        typeCheck (FB l) l (DB l) x M e s noExtra = true) ∧
      (4 ≤ l → typeCheck (FD l) l (DD l) x M e s noExtra = true ∧
        typeCheck (F2D l) l (D2D l) x M e s noExtra = true) := by
  simp only [classStep, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, fun hl => ?_, fun hl => ?_⟩
  · rcases h2 with h2 | h2
    · omega
    · exact h2
  · rcases h3 with h3 | h3
    · omega
    · exact h3

theorem excCheck_sound {x M e s : ℕ} (h : excCheck x M e s = true) :
    typeCheck FG2 2 14 x M e s noExtra = true ∧ typeCheck F3D4 4 29 x M e s noExtra = true ∧
      typeCheck FF4 7 52 x M e s noExtra = true ∧ typeCheck FE6 10 78 x M e s noExtra = true ∧
      typeCheck F2E6 10 80 x M e s noExtra = true ∧
      typeCheck FE7 16 133 x M e s noExtra = true ∧
      typeCheck FE8 28 248 x M e s noExtra = true := by
  simp only [excCheck, Bool.and_eq_true] at h
  tauto

theorem reeLoop_sound {x M : ℕ} : ∀ k j, reeLoop x M k j = true →
    ∀ j', j ≤ j' → 3 ^ (2 * j' + 1) ≤ M → FR (3 ^ (2 * j' + 1)) % x ≠ 0 := by
  intro k
  induction k with
  | zero =>
    intro j h j' hj h3
    simp only [reeLoop, decide_eq_true_eq] at h
    have := Nat.pow_le_pow_right (show 0 < 3 by norm_num) (show 2 * j + 1 ≤ 2 * j' + 1 by omega)
    omega
  | succ k ih =>
    intro j h j' hj h3
    simp only [reeLoop] at h
    split_ifs at h with hM
    · have := Nat.pow_le_pow_right (show 0 < 3 by norm_num) (show 2 * j + 1 ≤ 2 * j' + 1 by omega)
      omega
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rcases Nat.eq_or_lt_of_le hj with heq | hlt
      · subst heq; exact h.1
      · exact ih (j + 1) h.2 j' (by omega) h3

/-! ## The certificate for the primitive part -/

theorem certLoop_sound {m q x : ℕ} : ∀ k d0, certLoop m q x k d0 = true →
    ∀ d, d0 ≤ d → d * d ≤ m → d ∣ m →
      (d < m → Nat.gcd x (q ^ d - 1) = 1) ∧ (1 < d → Nat.gcd x (q ^ (m / d) - 1) = 1) := by
  intro k
  induction k with
  | zero =>
    intro d0 h d hd hdm _
    simp only [certLoop, decide_eq_true_eq] at h
    have := Nat.mul_le_mul hd hd
    omega
  | succ k ih =>
    intro d0 h d hd hdm hdvd
    simp only [certLoop] at h
    split_ifs at h with hm
    · have := Nat.mul_le_mul hd hd
      omega
    · simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq,
        beq_iff_eq] at h
      rcases Nat.eq_or_lt_of_le hd with heq | hlt
      · subst heq
        rcases h.1 with h1 | ⟨h1, h2⟩
        · exact absurd (Nat.mod_eq_zero_of_dvd hdvd) h1
        · refine ⟨fun hlt => ?_, fun hlt => ?_⟩
          · rcases h1 with h1 | h1
            · omega
            · exact h1
          · rcases h2 with h2 | h2
            · omega
            · exact h2
      · exact ih (d0 + 1) h.2 d (by omega) hdm hdvd

/-- What `certCheck` gives. -/
theorem certCheck_sound {m q x : ℕ} (hm : 1 ≤ m) (h : certCheck m q x = true) :
    x ∣ q ^ m - 1 ∧ ∀ d, d ∣ m → d < m → Nat.Coprime x (q ^ d - 1) := by
  simp only [certCheck, Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨Nat.dvd_of_mod_eq_zero h.1, fun e he hem => ?_⟩
  have hc := certLoop_sound _ _ h.2
  have he0 : 1 ≤ e := Nat.pos_of_dvd_of_pos he (by omega)
  by_cases hee : e * e ≤ m
  · exact (hc e he0 hee he).1 hem
  · obtain ⟨c, hc'⟩ := he
    have hc0 : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with h0 | h0
      · subst h0; omega
      · exact h0
    have hce : c < e := by
      by_contra hge
      push Not at hge
      have := Nat.mul_le_mul_left e hge
      omega
    have hcc : c * c ≤ m := by
      have := Nat.mul_le_mul_left c hce.le
      rw [hc']
      calc c * c ≤ c * e := this
        _ = e * c := Nat.mul_comm _ _
    have hcm : c ∣ m := ⟨e, by rw [hc', Nat.mul_comm]⟩
    have hc1 : 1 < c := by
      by_contra hle
      have : c = 1 := by omega
      subst this
      omega
    have := (hc c hc0 hcc hcm).2 hc1
    have hme : m / c = e := by
      rw [hc', Nat.mul_div_cancel _ (by omega)]
    rwa [hme] at this

end Kourovka.Proved.C1
