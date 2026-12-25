import KourovkaLean.TrackB.CentBD2

/-!
# Vol. II, Part III: lemmas for `III_adjacency` (proved in `Adj2.lean`)
-/

namespace Kourovka.Blueprint

open Allowed Subgroup TauCeti

theorem dvd_cent_of_order {S : Type} [Group S] [Finite S] {a b : ℕ} (ha : a.Prime) (hb : b.Prime)
    {z : S} (hz : orderOf z = a * b) :
    ∃ x y : S, orderOf x = b ∧ orderOf y = a ∧ a ∣ Nat.card (centralizer {x}) ∧
      b ∣ Nat.card (centralizer {y}) := by
  have hx : orderOf (z ^ a) = b := by
    rw [orderOf_pow, hz, Nat.gcd_eq_right (Dvd.intro b rfl), Nat.mul_div_cancel_left _ ha.pos]
  have hy : orderOf (z ^ b) = a := by
    rw [orderOf_pow, hz, Nat.gcd_eq_right (Dvd.intro_left a rfl), Nat.mul_div_cancel _ hb.pos]
  have key : ∀ k, a * b ∣ Nat.card (centralizer {z ^ k}) := by
    intro k
    have hm : z ∈ centralizer {z ^ k} := by
      rw [mem_centralizer_singleton_iff]
      exact (Commute.refl z).pow_right k
    have := orderOf_dvd_natCard (⟨z, hm⟩ : centralizer {z ^ k})
    rwa [Subgroup.orderOf_mk, hz] at this
  exact ⟨z ^ a, z ^ b, hx, hy, (Dvd.intro b rfl).trans (key a), (Dvd.intro_left a rfl).trans (key b)⟩

theorem nonadj_of_cent {S : Type} [Group S] [Finite S] {a b : ℕ} (ha : a.Prime) (hb : b.Prime)
    (h : ∀ x : S, orderOf x = b → ¬ a ∣ Nat.card (centralizer {x})) : Nonadjacent S a b := by
  rintro ⟨z, hz⟩
  obtain ⟨x, y, hx, -, h1, -⟩ := dvd_cent_of_order ha hb hz
  exact h x hx h1

/-- `u1` and `u2` from two coprime bounds for the centralizers. -/
theorem no_common {S : Type} [Group S] [Finite S] {u₁ u₂ : ℕ} (h1 : u₁.Prime) (h2 : u₂.Prime)
    (h : ∀ x y : S, orderOf x = u₁ → orderOf y = u₂ → ∀ r : ℕ, r.Prime →
      r ∣ Nat.card (centralizer {x}) → ¬ r ∣ Nat.card (centralizer {y})) :
    Nonadjacent S u₁ u₂ ∧ NoCommonNbr S u₁ u₂ := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨x, y, hx, hy, h3, -⟩ := dvd_cent_of_order h1 h2 hz
    refine h y x hy hx u₁ h1 ?_ h3
    rw [← hy, ← Subgroup.orderOf_mk y (mem_centralizer_singleton_iff.2 rfl)]
    exact orderOf_dvd_natCard _
  · intro r hr _ _
    by_contra hc
    push_neg at hc
    simp only [Nonadjacent, not_not] at hc
    obtain ⟨⟨z, hz⟩, ⟨w, hw⟩⟩ := hc
    obtain ⟨x, -, hx, -, h3, -⟩ := dvd_cent_of_order hr h1 hz
    obtain ⟨y, -, hy, -, h4, -⟩ := dvd_cent_of_order hr h2 hw
    exact h x y hx hy r hr h3 h4

theorem five_le {u : ℕ} (hu : u.Prime) {x : ZMod u} (h : 3 ≤ orderOf x) : 5 ≤ u := by
  haveI := Fact.mk hu
  have hx : x ≠ 0 := by rintro rfl; rw [orderOf_zero] at h; omega
  have h1 := Nat.le_of_dvd (by have := hu.two_le; omega) (ZMod.orderOf_dvd_card_sub_one hx)
  by_contra h2
  have h3 : u = 4 := by omega
  rw [h3] at hu
  exact absurd hu (by decide)

/-- The coprimality for `PSL^±`: `c₁ |Q-1| d ∣ Q^{n+1}-1`, `c₂ d ∣ Q^n-1`, `d = gcd(n+1, Q-1)`. -/
theorem coprime_A {Q : ℤ} {n c₁ c₂ r D : ℕ} (hr : r.Prime) (hQ : Q ≠ 1)
    (hD : ∀ m : ℕ, m ∣ n + 1 → (m : ℤ) ∣ Q - 1 → m ∣ D)
    (h1 : c₁ * ((Q - 1).natAbs * D) ∣ (Q ^ (n + 1) - 1).natAbs)
    (h2 : c₂ * D ∣ (Q ^ n - 1).natAbs) (hr1 : r ∣ c₁) : ¬ r ∣ c₂ := by
  intro hr2
  have hr' : Prime (r : ℤ) := Nat.prime_iff_prime_int.1 hr
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℤ, ∀ m, S m * (Q - 1) = Q ^ m - 1 ∧ (Q - 1) ∣ S m - m := by
    refine ⟨fun m ↦ ∑ i ∈ Finset.range m, Q ^ i, fun m ↦ ⟨geom_sum_mul Q m, ?_⟩⟩
    have : ∑ i ∈ Finset.range m, Q ^ i - (m : ℤ) = ∑ i ∈ Finset.range m, (Q ^ i - 1) := by
      rw [Finset.sum_sub_distrib]; simp
    rw [this]
    exact Finset.dvd_sum fun i _ ↦ by simpa using sub_dvd_pow_sub_pow Q 1 i
  have hQ0 : Q - 1 ≠ 0 := sub_ne_zero.2 hQ
  have k1 : ((r : ℤ) * D) ∣ S (n + 1) := by
    have h3 : ((r * ((Q - 1).natAbs * D) : ℕ) : ℤ) ∣ Q ^ (n + 1) - 1 :=
      Int.natCast_dvd.2 ((Nat.mul_dvd_mul_right hr1 _).trans h1)
    rw [← (hS (n + 1)).1] at h3
    have h4 : (Q - 1) * ((r : ℤ) * D) ∣ (Q - 1) * S (n + 1) := by
      refine Dvd.dvd.trans ?_ (h3.trans (by rw [mul_comm]))
      push_cast
      rw [show (r : ℤ) * (|Q - 1| * D) = |Q - 1| * (r * D) by ring]
      exact mul_dvd_mul_right ((dvd_abs _ _).2 dvd_rfl) _
    exact Int.dvd_of_mul_dvd_mul_left hQ0 h4
  have k2 : ((r : ℤ) * D) ∣ (Q - 1) * S n := by
    have h3 : ((r * D : ℕ) : ℤ) ∣ Q ^ n - 1 := Int.natCast_dvd.2 ((Nat.mul_dvd_mul_right hr2 _).trans h2)
    rw [← (hS n).1, mul_comm (S n)] at h3
    exact_mod_cast h3
  have hrQ : (r : ℤ) ∣ Q - 1 := by
    have h3 : (r : ℤ) ∣ Q ^ (n + 1) - 1 := by
      rw [← (hS (n + 1)).1]; exact ((Dvd.intro _ rfl).trans k1).mul_right _
    have h4 : (r : ℤ) ∣ Q ^ n - 1 := by
      rw [← (hS n).1, mul_comm]; exact (Dvd.intro _ rfl).trans k2
    have h5 := dvd_sub h3 (h4.mul_left Q)
    have h6 : Q ^ (n + 1) - 1 - Q * (Q ^ n - 1) = Q - 1 := by ring
    rwa [h6] at h5
  have hrn : r ∣ n + 1 := by
    have h3 := dvd_sub ((Dvd.intro _ rfl).trans k1) (hrQ.trans (hS (n + 1)).2)
    rw [sub_sub_cancel] at h3
    exact_mod_cast h3
  have hrS : ¬ (r : ℤ) ∣ S n := by
    intro h3
    have h4 := dvd_sub h3 (hrQ.trans (hS n).2)
    rw [sub_sub_cancel] at h4
    have h5 : r ∣ n := by exact_mod_cast h4
    have h6 : r ∣ 1 := (Nat.dvd_add_right h5).1 hrn
    exact hr.one_lt.ne' (Nat.dvd_one.1 h6)
  have key : ∀ t, r ^ t ∣ n + 1 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      -- `r ^ (t+1) ∣ Q - 1`
      have h3 : ∀ s ≤ t + 1, ((r ^ s : ℕ) : ℤ) ∣ Q - 1 := by
        intro s
        induction s with
        | zero => intro; simp
        | succ s ih' =>
          intro hs
          have h4 : r ^ s ∣ D := hD _ ((pow_dvd_pow r (by omega)).trans ih) (ih' (by omega))
          have h5 : ((r ^ (s + 1) : ℕ) : ℤ) ∣ (Q - 1) * S n := by
            refine Dvd.dvd.trans ?_ k2
            rw [pow_succ']; push_cast
            exact mul_dvd_mul_left _ (by exact_mod_cast h4)
          push_cast at h5 ⊢
          exact (hr'.pow_dvd_of_dvd_mul_right (s + 1) hrS h5)
      have h4 : r ^ t ∣ D := hD _ ih (h3 t (by omega))
      have h5 : ((r ^ (t + 1) : ℕ) : ℤ) ∣ S (n + 1) := by
        refine Dvd.dvd.trans ?_ k1
        rw [pow_succ']; push_cast
        exact mul_dvd_mul_left _ (by exact_mod_cast h4)
      have h6 := dvd_sub h5 ((h3 (t + 1) le_rfl).trans (hS (n + 1)).2)
      rw [sub_sub_cancel] at h6
      exact_mod_cast h6
  have h3 := Nat.le_of_dvd (by omega) (key (n + 1))
  have h4 := Nat.lt_pow_self (n := n + 1) hr.one_lt
  omega

/-! ### The centralizer orders of the primes in question -/

theorem centOrder_values (n : ℕ) (q : PrimePower) (hn : 2 ≤ n) :
    centOrder (.B n q) (2 * n) = q.card ^ n + 1 ∧
    centOrder (.B n q) (2 * n - 2) = (q.card ^ (n - 1) + 1) * (q.card * (q.card ^ 2 - 1)) ∧
    (Odd n → centOrder (.B n q) n = q.card ^ n - 1) ∧
    (Even n → centOrder (.B n q) (n - 1) = (q.card ^ (n - 1) - 1) * (q.card * (q.card ^ 2 - 1))) ∧
    centOrder (.D n q) (2 * n - 2) = (q.card ^ (n - 1) + 1) * (q.card + 1) ∧
    (Odd n → centOrder (.D n q) n = q.card ^ n - 1) ∧
    (Even n → centOrder (.D n q) (n - 1) = (q.card ^ (n - 1) - 1) * (q.card - 1)) ∧
    centOrder (.twistedD n q) (2 * n) = q.card ^ n + 1 ∧
    centOrder (.twistedD n q) (2 * n - 2) = (q.card ^ (n - 1) + 1) * (q.card - 1) := by
  have e1 : Even (2 * n) := even_two_mul n
  have e2 : Even (2 * n - 2) := ⟨n - 1, by omega⟩
  have l1 : Nat.lcm 2 (2 * n) = 2 * n := Nat.lcm_eq_right (Dvd.intro n rfl)
  have l2 : Nat.lcm 2 (2 * n - 2) = 2 * n - 2 := Nat.lcm_eq_right e2.two_dvd
  have d1 : 2 * n / 2 = n := by omega
  have d2 : (2 * n - 2) / 2 = n - 1 := by omega
  have s1 : n - (n - 1) = 1 := by omega
  have sp0 : spOrder q.card 0 = 1 := by simp [spOrder]
  have sp1 : spOrder q.card 1 = q.card * (q.card ^ 2 - 1) := by simp [spOrder, -PrimePower.card_def]
  have om0 : ∀ (P : Prop) [Decidable P], omegaOrder P q.card 0 = 1 := fun P _ ↦ by simp [omegaOrder]
  have omt : ∀ (P : Prop) [Decidable P], P → omegaOrder P q.card 1 = q.card - 1 := fun P _ h ↦ by
    simp [omegaOrder, h, -PrimePower.card_def]
  have omf : ∀ (P : Prop) [Decidable P], ¬ P → omegaOrder P q.card 1 = q.card + 1 := fun P _ h ↦ by
    simp [omegaOrder, h, -PrimePower.card_def]
  have lo : ∀ m, Odd m → Nat.lcm 2 m = 2 * m := fun m h ↦ (Nat.coprime_two_left.2 h).lcm_eq_mul
  have dm : ∀ m, 2 * m / 2 = m := fun m ↦ by omega
  refine ⟨?_, ?_, fun h ↦ ?_, fun h ↦ ?_, ?_, fun h ↦ ?_, fun h ↦ ?_, ?_, ?_⟩ <;>
    simp only [centOrder, cycOrder]
  · rw [l1, if_pos e1, d1, Nat.sub_self, sp0, mul_one]
  · rw [l2, if_pos e2, d2, s1, sp1]
  · rw [lo n h, if_neg (Nat.not_even_iff_odd.2 h), dm, Nat.sub_self, sp0, mul_one]
  · have h' : Odd (n - 1) := Nat.Even.sub_odd (by omega) h odd_one
    rw [lo _ h', if_neg (Nat.not_even_iff_odd.2 h'), dm, s1, sp1]
  · rw [l2, if_pos e2, d2, s1, omf _ (Nat.not_odd_iff_even.2 e2)]
  · rw [lo n h, if_neg (Nat.not_even_iff_odd.2 h), dm, Nat.sub_self, om0, mul_one]
  · have h' : Odd (n - 1) := Nat.Even.sub_odd (by omega) h odd_one
    rw [lo _ h', if_neg (Nat.not_even_iff_odd.2 h'), dm, s1, omt _ h']
  · rw [l1, if_pos e1, d1, Nat.sub_self, om0, mul_one]
  · rw [l2, if_pos e2, d2, s1, omt _ e2]

end Kourovka.Blueprint
