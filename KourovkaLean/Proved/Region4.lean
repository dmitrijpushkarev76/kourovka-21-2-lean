import KourovkaLean.Proved.Region3

/-!
# The region computation, part 4: the numbers `A_n`, `C_n` by recursion

Sums, products and maxima over `{k : η(k) ≤ m}` satisfy a recursion in `m` (`G`), because
`η(k) = m` only for `k = 2 m` and, if `m` is odd, for `k = m`. The set `J` is the difference of two
such sets. The test `bad F n a b P` implies `p < P` for all points `(p, f, n)` of the region with
`a ≤ f ≤ b`.
-/

namespace Kourovka.Proved.Reg

open Finset Allowed Item4

theorem eta_eq (k : ℕ) : eta k = if k % 2 = 1 then k else k / 2 := by
  unfold eta
  simp only [Nat.odd_iff]

/-- `{k : 1 ≤ k ≤ M, η(k) ≤ m}`. -/
def E (M m : ℕ) : Finset ℕ := (Icc 1 M).filter fun k ↦ eta k ≤ m

theorem mem_E {M m k : ℕ} : k ∈ E M m ↔ (1 ≤ k ∧ k ≤ M) ∧ eta k ≤ m := by
  rw [E, mem_filter, mem_Icc]

theorem E_zero (M : ℕ) : E M 0 = ∅ := by
  refine eq_empty_of_forall_notMem fun k hk ↦ ?_
  rw [mem_E, eta_eq] at hk
  split_ifs at hk <;> omega

theorem E_succ {M m : ℕ} (h : 2 * (m + 1) ≤ M) : E M (m + 1) =
    insert (2 * (m + 1)) (if (m + 1) % 2 = 1 then insert (m + 1) (E M m) else E M m) := by
  ext k
  rw [mem_insert, mem_E, eta_eq]
  split_ifs with h1 h2 h2
  · rw [mem_insert, mem_E, eta_eq, ite_eq_left h1]
    omega
  · rw [mem_E, eta_eq, ite_eq_left h1]
    omega
  · rw [mem_insert, mem_E, eta_eq, ite_eq_right h1]
    omega
  · rw [mem_E, eta_eq, ite_eq_right h1]
    omega

/-- `op` over all values `g k`, `η(k) ≤ m`. -/
def G (op : ℕ → ℕ → ℕ) (e : ℕ) (g : ℕ → ℕ) (m : ℕ) : ℕ :=
  Nat.rec e (fun m r ↦ op (g (2 * (m + 1)))
    (cond (Nat.beq ((m + 1) % 2) 1) (op (g (m + 1)) r) r)) m

theorem G_eq {op : ℕ → ℕ → ℕ} {e : ℕ} {g : ℕ → ℕ} (Φ : Finset ℕ → ℕ) (h0 : Φ ∅ = e)
    (h1 : ∀ s a, a ∉ s → Φ (insert a s) = op (g a) (Φ s)) {M : ℕ} :
    ∀ {m : ℕ}, 2 * m ≤ M → Φ (E M m) = G op e g m
  | 0, _ => by rw [E_zero, h0]; rfl
  | m + 1, h => by
    have ih := G_eq Φ h0 h1 (M := M) (m := m) (by omega)
    have h2 : (m + 1) % 2 = 1 → m + 1 ∉ E M m := fun h2 ↦ by
      rw [mem_E, eta_eq, ite_eq_left h2]
      omega
    have h3 : 2 * (m + 1) ∉ E M m := by
      rw [mem_E, eta_eq]
      split_ifs <;> omega
    change _ = op (g (2 * (m + 1)))
      (cond (Nat.beq ((m + 1) % 2) 1) (op (g (m + 1)) (G op e g m)) (G op e g m))
    rw [E_succ h]
    by_cases hm : (m + 1) % 2 = 1
    · rw [ite_eq_left hm, h1 _ _ (by rw [mem_insert]; push Not; exact ⟨by omega, h3⟩),
        h1 _ _ (h2 hm), ih, hm]
      rfl
    · have h4 : Nat.beq ((m + 1) % 2) 1 = false :=
        Bool.eq_false_iff.2 fun h2 ↦ hm (Nat.eq_of_beq_eq_true h2)
      rw [ite_eq_right hm, h1 _ _ h3, ih, h4]
      rfl

theorem Jfin_eq (F : Family) (n : ℕ) : Jfin F n = E (2 * n) (L F n) \ E (2 * n) (n / 2) := by
  ext k
  rw [Jfin, mem_filter, mem_sdiff, mem_E, mem_E, mem_Icc]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h3⟩, fun h ↦ by omega⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, by by_contra h; exact h3 ⟨h1, by omega⟩, h2⟩

theorem E_mono {M a b : ℕ} (h : a ≤ b) : E M a ⊆ E M b := fun k hk ↦ by
  rw [mem_E] at hk ⊢
  exact ⟨hk.1, hk.2.trans h⟩

/-- The maximum, by Boolean operations. -/
def mx (a b : ℕ) : ℕ := cond (Nat.ble a b) b a

theorem mx_eq (a b : ℕ) : mx a b = max a b := by
  unfold mx
  rcases Nat.lt_or_ge b a with h | h
  · have h1 : Nat.ble a b = false := Bool.eq_false_iff.2 fun h2 ↦ by
      have := Nat.le_of_ble_eq_true h2
      omega
    rw [h1, max_eq_left h.le]
    rfl
  · rw [Nat.ble_eq_true_of_le h, max_eq_right h]
    rfl

/-- `∑_{k ∈ J} φ(k)`. -/
def sumJ (F : Family) (n : ℕ) : ℕ := G Nat.add 0 tot (L F n) - G Nat.add 0 tot (n / 2)
/-- A bound for `max_{k ∈ J} φ(k)`. -/
def maxJ (F : Family) (n : ℕ) : ℕ := G mx 0 tot (L F n)
/-- `∏_{k ∈ J} k`. -/
def prodJ (F : Family) (n : ℕ) : ℕ :=
  G Nat.mul 1 (fun k ↦ k) (L F n) / G Nat.mul 1 (fun k ↦ k) (n / 2)
/-- `|J|`. -/
def cardJ (F : Family) (n : ℕ) : ℕ :=
  G Nat.add 0 (fun _ ↦ 1) (L F n) - G Nat.add 0 (fun _ ↦ 1) (n / 2)

theorem half_le {F : Family} {n : ℕ} (hn : 2 ≤ n) : n / 2 ≤ L F n ∧ L F n ≤ n := by
  cases F
  · exact ⟨by change n / 2 ≤ n; omega, le_rfl⟩
  · exact ⟨by change n / 2 ≤ n - 1; omega, Nat.sub_le _ _⟩

theorem prodJ_eq (F : Family) {n : ℕ} (hn : 2 ≤ n) : ∏ k ∈ Jfin F n, k = prodJ F n := by
  obtain ⟨h1, h2⟩ := half_le (F := F) hn
  have key : ∀ {m}, 2 * m ≤ 2 * n → ∏ k ∈ E (2 * n) m, k = G Nat.mul 1 (fun k ↦ k) m :=
    G_eq (fun s ↦ ∏ k ∈ s, k) (by simp) (fun s a ha ↦ prod_insert ha)
  have h3 := prod_sdiff (f := fun k ↦ k) (E_mono (M := 2 * n) h1)
  rw [← Jfin_eq, key (by omega), key (by omega)] at h3
  refine (Nat.div_eq_of_eq_mul_left ?_ h3.symm).symm
  rw [← key (by omega)]
  exact prod_pos fun k hk ↦ (mem_E.1 hk).1.1

theorem cardJ_eq (F : Family) {n : ℕ} (hn : 2 ≤ n) : (Jfin F n).card = cardJ F n := by
  obtain ⟨h1, h2⟩ := half_le (F := F) hn
  have key : ∀ {m}, 2 * m ≤ 2 * n → (E (2 * n) m).card = G Nat.add 0 (fun _ ↦ 1) m :=
    G_eq card card_empty (fun s a ha ↦ (card_insert_of_notMem ha).trans (Nat.add_comm _ _))
  have h3 := card_sdiff_add_card_eq_card (E_mono (M := 2 * n) h1)
  rw [← Jfin_eq, key (by omega), key (by omega)] at h3
  exact Nat.eq_sub_of_add_eq h3

theorem An_ge (F : Family) {n : ℕ} (hn : 2 ≤ n) (hn' : n < 220) :
    sumJ F n - maxJ F n ≤ An F n := by
  obtain ⟨h1, h2⟩ := half_le (F := F) hn
  have h : ∀ k ∈ Jfin F n, Nat.totient k = tot k := fun k hk ↦ totient_eq (by
    have := (pos_of_mem_Jfin hk).2
    omega)
  have h3 : ∑ k ∈ Jfin F n, k.totient = sumJ F n := by
    have key : ∀ {m}, 2 * m ≤ 2 * n → ∑ k ∈ E (2 * n) m, tot k = G Nat.add 0 tot m :=
      G_eq (fun s ↦ ∑ k ∈ s, tot k) (by simp) (fun s a ha ↦ sum_insert ha)
    have h3 := sum_sdiff (f := tot) (E_mono (M := 2 * n) h1)
    rw [← Jfin_eq, key (by omega), key (by omega)] at h3
    rw [sum_congr rfl h]
    exact Nat.eq_sub_of_add_eq h3
  have h4 : (Jfin F n).sup Nat.totient ≤ maxJ F n := by
    have key : ∀ {m}, 2 * m ≤ 2 * n → (E (2 * n) m).sup tot = G mx 0 tot m :=
      G_eq (fun s ↦ s.sup tot) (by simp) (fun s a ha ↦ sup_insert.trans (mx_eq _ _).symm)
    rw [sup_congr rfl h, maxJ, ← key (by omega), Jfin_eq]
    exact sup_mono sdiff_subset
  rw [An, h3]
  exact Nat.sub_le_sub_left h4 _

/-! ## The test -/

/-- `⌊log₂ m⌋` for `1 ≤ m < 2 ^ 2 ^ i`; only used in tests, so nothing is proved about it. -/
def lg (i m : ℕ) : ℕ :=
  Nat.rec (fun _ ↦ 0)
    (fun i r m ↦ cond (Nat.ble (2 ^ 2 ^ i) m) (2 ^ i + r (m / 2 ^ 2 ^ i)) (r m)) i m

/-- The conditions of `region_lt` for given numbers. -/
def bad1 (n a A j x y z c w l : ℕ) : Bool :=
  Nat.ble x (2 ^ c) && (Nat.ble y (2 ^ w) && (Nat.ble (2 ^ l) z &&
    Nat.blt (c * 655360000 + (8368 * j + 9618 * n) * 1048576 + 26340 * w ^ 2)
      (A * a * l * 10240000)))

/-- `bad1` with the logarithms computed by `lg`. -/
def bad2 (n a A j x y z : ℕ) : Bool :=
  bad1 n a A j x y z (lg 16 x + 1) (lg 16 y + 1) (lg 16 z)

/-- The test for "`p < P` in the region for all `f` with `a ≤ f ≤ b`". -/
def bad (F : Family) (n a b P : ℕ) : Bool :=
  bad2 n a (sumJ F n - maxJ F n) (cardJ F n) (prodJ F n ^ 16) ((2 * n ^ 2 * b + 3) ^ 1024)
    (P ^ 1024)

theorem bad_sound {F : Family} {p f n a b P : ℕ} (hbad : bad F n a b P = true)
    (h : Region F p f n) (hn : 2 ≤ n) (ha : a ≤ f) (hb : f ≤ b) (hP : 1 ≤ P) : p < P := by
  unfold bad bad2 bad1 at hbad
  simp only [Bool.and_eq_true] at hbad
  obtain ⟨h1, h2, h3, h4⟩ := hbad
  refine region_lt h (An_ge F hn h.2.1) (cardJ_eq F hn).le ?_ (Nat.le_of_ble_eq_true h2)
    (Nat.le_of_ble_eq_true h3) ha hb hP (Nat.blt_eq.mp h4)
  rw [prodJ_eq F hn]
  exact Nat.le_of_ble_eq_true h1

end Kourovka.Proved.Reg
