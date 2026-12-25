import KourovkaLean.Proved.Region4

/-!
# The region computation, part 5: the test for one `(F, n)`

`test F n f p` implies that Filter (F1) fails at `(F, p, f, n)`: it finds a prime of class `u*`
above `X₀`. `chain F n a l` runs through a list `l` of blocks of `f`, each with a bound for `p`; its
truth implies that all points of the region with `f ≥ a` that satisfy (F1) are on the list `exc`.
-/

namespace Kourovka.Proved.Reg

open Finset Allowed Item4

/-! ## The class `u*` -/

/-- The class `u*` if `q ≡ 1 (mod 4)`. -/
def u1 (F : Family) (n : ℕ) : ℕ := 2 * L F n

/-- The class `u*` if `q ≢ 1 (mod 4)`. -/
def u3 (F : Family) (n : ℕ) : ℕ :=
  match F with
  | .BC => cond (Nat.beq (n % 2) 0) (2 * n) n
  | .Dplus => n - 1

theorem uStar_of_one {F : Family} {p f n : ℕ} (h : p ^ f % 4 = 1) : uStar F p f n = u1 F n := by
  cases F
  · change (if Even n ∨ p ^ f % 4 = 1 then 2 * n else n) = 2 * n
    rw [ite_eq_left (.inr h)]
  · change (if p ^ f % 4 = 1 then 2 * n - 2 else n - 1) = 2 * (n - 1)
    rw [ite_eq_left h]
    omega

theorem uStar_of_ne {F : Family} {p f n : ℕ} (h : p ^ f % 4 ≠ 1) : uStar F p f n = u3 F n := by
  cases F
  · change (if Even n ∨ p ^ f % 4 = 1 then 2 * n else n) = cond (Nat.beq (n % 2) 0) (2 * n) n
    by_cases hn : n % 2 = 0
    · rw [ite_eq_left (.inl (Nat.even_iff.2 hn)), hn]
      rfl
    · have h1 : Nat.beq (n % 2) 0 = false :=
        Bool.eq_false_iff.2 fun h2 ↦ hn (Nat.eq_of_beq_eq_true h2)
      rw [ite_eq_right (by rw [Nat.even_iff]; tauto), h1]
      rfl
  · change (if p ^ f % 4 = 1 then 2 * n - 2 else n - 1) = n - 1
    rw [ite_eq_right h]

/-! ## The test for one point -/

/-- The primes below 53. -/
def primesL : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

/-- The prime divisors of `k < 53`. -/
def pf (k : ℕ) : List ℕ := primesL.filter fun r ↦ Nat.beq (k % r) 0

theorem mem_primesL : ∀ r < 53, r.Prime → r ∈ primesL := by decide +kernel

theorem mem_pf {k r : ℕ} (hk : 0 < k) (hk' : k < 53) (hr : r.Prime) (h : r ∣ k) : r ∈ pf k := by
  refine List.mem_filter.2 ⟨mem_primesL r ((Nat.le_of_dvd hk h).trans_lt hk') hr, ?_⟩
  rw [Nat.mod_eq_zero_of_dvd h]
  rfl

/-- The product of all numbers `j k + 1 ≤ X`, `j ≥ 1`. -/
def sP (k X : ℕ) : ℕ := smallP k ((X - 1) / k)

theorem dvd_sP {k X : ℕ} (hk : 0 < k) (j : ℕ) (hj : 1 ≤ j) (h : j * k + 1 ≤ X) :
    j * k + 1 ∣ sP k X :=
  dvd_smallP hj ((Nat.le_div_iff_mul_le hk).2 (by omega))

/-- "There is a prime of class `u*` above `X₀`", with the data that do not depend on `p`. -/
def t1 (k1 S1 : ℕ) (rs1 : List ℕ) (k3 S3 : ℕ) (rs3 : List ℕ) (q : ℕ) : Bool :=
  cond (Nat.beq (q % 4) 1) (big k1 S1 rs1 q) (big k3 S3 rs3 q)

theorem t1_sound {F : Family} {p f n k1 S1 k3 S3 : ℕ} {rs1 rs3 : List ℕ} (hp : p.Prime)
    (h1 : k1 = u1 F n) (hS1 : S1 = sP k1 (X0 F f n)) (hr1 : rs1 = pf k1) (h1' : 0 < k1 ∧ k1 < 53)
    (h3 : k3 = u3 F n) (hS3 : S3 = sP k3 (X0 F f n)) (hr3 : rs3 = pf k3) (h3' : 0 < k3 ∧ k3 < 53)
    (h : t1 k1 S1 rs1 k3 S3 rs3 (p ^ f) = true) : ¬ FilterF1 F p f n := by
  intro hF
  have hq : 0 < p ^ f := Nat.pow_pos hp.pos
  have key : ∀ k, 0 < k ∧ k < 53 → k = uStar F p f n →
      big k (sP k (X0 F f n)) (pf k) (p ^ f) = true → False := by
    intro k hk hk' hb
    obtain ⟨x, hx, hx1, hx2⟩ := big_sound hk.1 hq (fun r hr hrk ↦ mem_pf hk.1 hk.2 hr hrk)
      (dvd_sP hk.1) hb
    exact absurd (hF x hx (hx1.trans hk')) (by omega)
  unfold t1 at h
  by_cases h4 : p ^ f % 4 = 1
  · rw [h4] at h
    subst hS1 hr1
    exact key k1 h1' (h1.trans (uStar_of_one h4).symm) h
  · have h5 : Nat.beq (p ^ f % 4) 1 = false :=
      Bool.eq_false_iff.2 fun h2 ↦ h4 (Nat.eq_of_beq_eq_true h2)
    rw [h5] at h
    subst hS3 hr3
    exact key k3 h3' (h3.trans (uStar_of_ne h4).symm) h

/-- The test for "(F1) fails at `(F, p, f, n)`". -/
def test (F : Family) (n f p : ℕ) : Bool :=
  t1 (u1 F n) (sP (u1 F n) (X0 F f n)) (pf (u1 F n))
    (u3 F n) (sP (u3 F n) (X0 F f n)) (pf (u3 F n)) (p ^ f)

theorem test_sound {F : Family} {p f n : ℕ} (hp : p.Prime) (hn : 2 ≤ n) (hn' : n ≤ 26)
    (h : test F n f p = true) : ¬ FilterF1 F p f n := by
  have h1 : 0 < u1 F n ∧ u1 F n < 53 := by
    obtain ⟨h1, h2⟩ := half_le (F := F) hn
    unfold u1
    omega
  have h3 : 0 < u3 F n ∧ u3 F n < 53 := by
    cases F
    · change 0 < cond (Nat.beq (n % 2) 0) (2 * n) n ∧ cond (Nat.beq (n % 2) 0) (2 * n) n < 53
      cases Nat.beq (n % 2) 0
      · exact ⟨by change 0 < n; omega, by change n < 53; omega⟩
      · exact ⟨by change 0 < 2 * n; omega, by change 2 * n < 53; omega⟩
    · change 0 < n - 1 ∧ n - 1 < 53
      omega
  exact t1_sound hp rfl rfl rfl h1 rfl rfl rfl h3 h

/-! ## The test for one `(F, n)` -/

/-- The points where (F1) holds. -/
def exc (F : Family) (n f p : ℕ) : Bool :=
  Nat.beq p 3 && (Nat.beq f 1 && match F with
    | .BC => Nat.beq n 5 || (Nat.beq n 6 || Nat.beq n 24)
    | .Dplus => Nat.beq n 6)

theorem exc_iff {F : Family} {n f p : ℕ} (h : exc F n f p = true) :
    p = 3 ∧ f = 1 ∧ ((F = .BC ∧ (n = 5 ∨ n = 6 ∨ n = 24)) ∨ (F = .Dplus ∧ n = 6)) := by
  unfold exc at h
  cases F <;> simpa [Nat.beq_eq] using h

/-- All odd `p` with `3 ≤ p < P` pass the test or are exceptions. -/
def pOK (F : Family) (n f P : ℕ) : Bool :=
  allB ((P - 2) / 2) fun i ↦ test F n f (2 * i + 3) || exc F n f (2 * i + 3)

theorem odd_eq {p P : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hP : p < P) :
    ∃ i < (P - 2) / 2, p = 2 * i + 3 := by
  have h1 := hp.two_le
  have h3 := Nat.odd_iff.1 (hp.odd_of_ne_two h2)
  exact ⟨(p - 3) / 2, by omega, by omega⟩

/-- A run through the blocks `a ≤ f ≤ b`, then `b < f ≤ b'`, and so on, up to `f = 400`. For each
block `P` is a bound for `p`; either `P = 3`, or `f = a = b` and all `p < P` are tested. -/
def chain (F : Family) (n : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | a, [] => Nat.blt 400 a
  | a, (b, P) :: t => Nat.ble 3 P && (bad F n a b P &&
      ((Nat.ble P 3 || (Nat.beq a b && pOK F n a P)) && chain F n (b + 1) t))

theorem chain_sound {F : Family} {n : ℕ} (hn : 2 ≤ n) (hn' : n ≤ 26) :
    ∀ {l : List (ℕ × ℕ)} {a : ℕ}, chain F n a l = true → ∀ {p f : ℕ}, a ≤ f → Region F p f n →
      FilterF1 F p f n → exc F n f p = true
  | [], a, h, p, f, ha, hR, hF => by
    have h1 : 400 < a := Nat.blt_eq.mp h
    have := hR.2.2.1
    omega
  | (b, P) :: t, a, h, p, f, ha, hR, hF => by
    unfold chain at h
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have h1 := Nat.le_of_ble_eq_true h1
    rcases Nat.lt_or_ge b f with hb | hb
    · exact chain_sound hn hn' h4 hb hR hF
    · have hp := hR.1.prime
      have hp2 := hR.1.odd
      have hP := bad_sound h2 hR hn ha hb (by omega)
      rcases h3 with h3 | ⟨h3, h5⟩
      · have h3 := Nat.le_of_ble_eq_true h3
        have := hp.two_le
        omega
      · have h3 := Nat.eq_of_beq_eq_true h3
        obtain rfl : a = f := by omega
        obtain ⟨i, hi, rfl⟩ := odd_eq hp hp2 hP
        have h6 := allB_sound h5 i hi
        rw [Bool.or_eq_true] at h6
        exact h6.resolve_left fun h7 ↦ test_sound hp hn hn' h7 hF

/-- For `P = 3` in all blocks no test for `p` is needed, and `n` may be large. -/
def chain3 (F : Family) (n : ℕ) : ℕ → List ℕ → Bool
  | a, [] => Nat.blt 400 a
  | a, b :: t => bad F n a b 3 && chain3 F n (b + 1) t

theorem chain3_sound {F : Family} {n : ℕ} (hn : 2 ≤ n) :
    ∀ {l : List ℕ} {a : ℕ}, chain3 F n a l = true → ∀ {p f : ℕ}, a ≤ f → ¬ Region F p f n
  | [], a, h, p, f, ha, hR => by
    have h1 : 400 < a := Nat.blt_eq.mp h
    have := hR.2.2.1
    omega
  | b :: t, a, h, p, f, ha, hR => by
    unfold chain3 at h
    rw [Bool.and_eq_true] at h
    rcases Nat.lt_or_ge b f with hb | hb
    · exact chain3_sound hn h.2 hb hR
    · have hP := bad_sound h.1 hR hn ha hb (by omega)
      have h1 := hR.1.prime.two_le
      have h2 := hR.1.odd
      omega

end Kourovka.Proved.Reg
