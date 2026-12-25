import KourovkaLean.TrackD.ACls
import KourovkaLean.TrackD.AMain

/-!
# TEXT A, 3.3 and Step 2: `A_33`, `A_2`
-/

namespace Kourovka.Blueprint.TD

open Allowed Subgroup
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

theorem alg_pair {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {a b a₀ b₀ : F} (h1 : a + b = a₀ + b₀)
    (h : a ^ 2 + b ^ 2 = a₀ ^ 2 + b₀ ^ 2) : (a = a₀ ∧ b = b₀) ∨ (a = b₀ ∧ b = a₀) := by
  have h3 : 2 * ((a - a₀) * (a - b₀)) = 0 := by
    linear_combination h - (b + a₀ + b₀ - a) * h1
  rcases mul_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left h2) with h4 | h4
  · exact .inl ⟨by linear_combination h4, by linear_combination h1 - h4⟩
  · exact .inr ⟨by linear_combination h4, by linear_combination h1 - h4⟩

section
variable (F : Type) [Field F] [Finite F]

/-- The elements `g · tw α β · g⁻¹` of `PSp(4,q)`. -/
def RegSet : Set (PSp4 F) := {z | ∃ a b : F, a ^ 2 ≠ 4 ∧ b ^ 2 ≠ 4 ∧ a ^ 2 ≠ b ^ 2 ∧
  z ∈ Cls (QuotientGroup.mk (tw a b) : PSp4 F)}

theorem regSet_card (ho : Odd (Nat.card F)) :
    (Nat.card F - 2) * (Nat.card F - 4) * Nat.card (PSp4 F) ≤
      2 * Nat.card (RegSet F) * (Nat.card F + 2) ^ 2 := by
  classical
  haveI := Fintype.ofFinite F
  haveI := Fintype.ofFinite (PSp4 F)
  have h2 := two_ne ho
  set q := Nat.card F with hq
  set N := Nat.card (PSp4 F) with hN
  set K := (q + 2) ^ 2 with hK
  have hK0 : 0 < K := by positivity
  let B : F → Finset F := fun a ↦ Finset.univ.filter fun b ↦ b ^ 2 ≠ 4 ∧ a ^ 2 ≠ b ^ 2
  let P : Finset (Σ _ : F, F) := (Finset.univ.filter fun a : F ↦ a ^ 2 ≠ 4).sigma B
  have hu : (Finset.univ : Finset F).card = q := by rw [Finset.card_univ, hq, Nat.card_eq_fintype_card]
  have hB : ∀ a, q - 4 ≤ (B a).card := by
    intro a
    have h3 : Finset.univ \ ({2, -2, a, -a} : Finset F) ⊆ B a := by
      intro b hb
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hb
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h ↦ ?_, fun h ↦ ?_⟩
      · rcases mul_eq_zero.1 (show (b - 2) * (b + 2) = 0 by linear_combination h) with h4 | h4
        · exact hb.1 (by linear_combination h4)
        · exact hb.2.1 (by linear_combination h4)
      · rcases mul_eq_zero.1 (show (b - a) * (b + a) = 0 by linear_combination -h) with h4 | h4
        · exact hb.2.2.1 (by linear_combination h4)
        · exact hb.2.2.2 (by linear_combination h4)
    have h4 := (Finset.le_card_sdiff ({2, -2, a, -a} : Finset F) Finset.univ).trans (Finset.card_le_card h3)
    have h5 : ({2, -2, a, -a} : Finset F).card ≤ 4 := Finset.card_le_four
    omega
  have hA : q - 2 ≤ (Finset.univ.filter fun a : F ↦ a ^ 2 ≠ 4).card := by
    have h3 : Finset.univ \ ({2, -2} : Finset F) ⊆ Finset.univ.filter fun a : F ↦ a ^ 2 ≠ 4 := by
      intro b hb
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hb
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h ↦ ?_⟩
      rcases mul_eq_zero.1 (show (b - 2) * (b + 2) = 0 by linear_combination h) with h4 | h4
      · exact hb.1 (by linear_combination h4)
      · exact hb.2 (by linear_combination h4)
    have h4 := (Finset.le_card_sdiff ({2, -2} : Finset F) Finset.univ).trans (Finset.card_le_card h3)
    have h5 : ({2, -2} : Finset F).card ≤ 2 := Finset.card_le_two
    omega
  have hP : (q - 2) * (q - 4) ≤ P.card := by
    rw [Finset.card_sigma]
    calc (q - 2) * (q - 4) ≤ (Finset.univ.filter fun a : F ↦ a ^ 2 ≠ 4).card * (q - 4) :=
          Nat.mul_le_mul_right _ hA
      _ = ∑ _a ∈ Finset.univ.filter (fun a : F ↦ a ^ 2 ≠ 4), (q - 4) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun a _ ↦ hB a
  let r : (Σ _ : F, F) → PSp4 F → Prop := fun v z ↦ z ∈ Cls (QuotientGroup.mk (tw v.1 v.2) : PSp4 F)
  let Z : Finset (PSp4 F) := Finset.univ.filter fun z ↦ z ∈ RegSet F
  have hZ : Z.card = Nat.card (RegSet F) := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]; congr 1; ext z; simp [Z]
  have hPm : ∀ v ∈ P, v.1 ^ 2 ≠ 4 ∧ v.2 ^ 2 ≠ 4 ∧ v.1 ^ 2 ≠ v.2 ^ 2 := by
    intro v hv
    obtain ⟨h3, h4⟩ := Finset.mem_sigma.1 hv
    exact ⟨(Finset.mem_filter.1 h3).2, (Finset.mem_filter.1 h4).2.1, (Finset.mem_filter.1 h4).2.2⟩
  set m := (2 * N + K - 1) / K with hm
  have hmK : 2 * N ≤ m * K := by
    have := Nat.lt_div_mul_add (a := 2 * N + K - 1) hK0
    rw [← hm] at this; omega
  have main : P.card * m ≤ Z.card * 4 := by
    refine Finset.card_mul_le_card_mul r (fun v hv ↦ ?_) fun z hz ↦ ?_
    · -- the size of a class
      obtain ⟨h3, h4, h5⟩ := hPm v hv
      have hne : v.1 ≠ v.2 := fun h ↦ h5 (by rw [h])
      have hne' : v.1 + v.2 ≠ 0 := fun h ↦ h5 (by linear_combination (v.1 - v.2) * h)
      have h6 : (Z.bipartiteAbove r v).card = Nat.card (Cls (QuotientGroup.mk (tw v.1 v.2) : PSp4 F)) := by
        rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]; congr 1; ext z
        simp only [Finset.mem_bipartiteAbove, Set.mem_toFinset, Z, Finset.mem_filter,
          Finset.mem_univ, true_and, r]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨v.1, v.2, h3, h4, h5, h⟩, h⟩⟩
      rw [h6]
      have h7 := cls_card (QuotientGroup.mk (tw v.1 v.2) : PSp4 F)
      have h8 := (cent_lift ho (lift_tw ho hne')).trans (card_cent_tw hne h3 h4)
      have h9 : 2 * N ≤ Nat.card (Cls (QuotientGroup.mk (tw v.1 v.2) : PSp4 F)) * K := by
        calc 2 * N ≤ 2 * (Nat.card (Cls (QuotientGroup.mk (tw v.1 v.2) : PSp4 F)) *
              Nat.card (centralizer {(QuotientGroup.mk (tw v.1 v.2) : PSp4 F)})) :=
                Nat.mul_le_mul_left _ h7
          _ = Nat.card (Cls (QuotientGroup.mk (tw v.1 v.2) : PSp4 F)) *
              (2 * Nat.card (centralizer {(QuotientGroup.mk (tw v.1 v.2) : PSp4 F)})) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ h8
      have h10 : ∀ l : ℕ, (l + 1) * K = l * K + K := fun l ↦ by ring
      rw [hm, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hK0, Nat.succ_eq_add_one, h10]
      omega
    · -- at most 4 parameters give the same class
      rcases (P.bipartiteBelow r z).eq_empty_or_nonempty with h | ⟨v₀, hv₀⟩
      · rw [h]; simp
      have hsub : P.bipartiteBelow r z ⊆ ({⟨v₀.1, v₀.2⟩, ⟨v₀.2, v₀.1⟩, ⟨-v₀.1, -v₀.2⟩, ⟨-v₀.2, -v₀.1⟩} :
          Finset (Σ _ : F, F)) := by
        rintro ⟨a, b⟩ hv
        obtain ⟨-, g₀, hg₀⟩ := (Finset.mem_bipartiteBelow r).1 hv₀
        obtain ⟨-, g, hg⟩ := (Finset.mem_bipartiteBelow r).1 hv
        obtain ⟨h3, h4⟩ := conj_traces (a := tw v₀.1 v₀.2) (a' := tw a b) ⟨g⁻¹ * g₀, by
          calc g⁻¹ * g₀ * (QuotientGroup.mk (tw v₀.1 v₀.2)) * (g⁻¹ * g₀)⁻¹ =
                g⁻¹ * (g₀ * (QuotientGroup.mk (tw v₀.1 v₀.2)) * g₀⁻¹) * g := by group
            _ = g⁻¹ * (g * QuotientGroup.mk (tw a b) * g⁻¹) * g := by rw [hg₀, ← hg]
            _ = _ := by group⟩
        have t1 : ∀ x y : F, (tw x y : M4 F).trace = x + y := trace_tw
        have t2 : ∀ x y : F, ((tw x y : M4 F) * (tw x y : M4 F)).trace = x ^ 2 + y ^ 2 - 4 := trace_tw_sq
        rw [t1, t1] at h3
        rw [t2, t2] at h4
        simp only [Finset.mem_insert, Finset.mem_singleton, Sigma.mk.injEq, heq_eq_eq]
        rcases h3 with h3 | h3
        · rcases alg_pair h2 h3 (by linear_combination h4) with h5 | h5
          · exact .inl h5
          · exact .inr (.inl h5)
        · rcases alg_pair h2 (a := a) (b := b) (a₀ := -v₀.1) (b₀ := -v₀.2) (by linear_combination h3)
            (by linear_combination h4) with h5 | h5
          · exact .inr (.inr (.inl h5))
          · exact .inr (.inr (.inr h5))
      exact (Finset.card_le_card hsub).trans Finset.card_le_four
  rw [hZ] at main
  have h3 : P.card * (2 * N) ≤ Nat.card (RegSet F) * 4 * K := by
    calc P.card * (2 * N) ≤ P.card * (m * K) := Nat.mul_le_mul_left _ hmK
      _ = P.card * m * K := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ main
  have h4 : (q - 2) * (q - 4) * (2 * N) ≤ P.card * (2 * N) := Nat.mul_le_mul_right _ hP
  nlinarith

end

/-- Two disjoint sets. -/
theorem card_two {S : Type} [Finite S] {A B C : Set S} (hA : A ⊆ C) (hB : B ⊆ C) (h : Disjoint A B) :
    Nat.card A + Nat.card B ≤ Nat.card C := by
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Nat.card_coe_set_eq, ← Set.ncard_union_eq h]
  exact Set.ncard_le_ncard (Set.union_subset hA hB) (Set.toFinite _)

theorem a_33 : A_33 := by
  intro F _ _ _ h9
  haveI := Fact.mk Nat.prime_three
  haveI := Fintype.ofFinite F
  have h3q : 3 ∣ Nat.card F := by
    rw [Nat.card_eq_fintype_card]
    exact (CharP.cast_eq_zero_iff F 3 _).1 (FiniteField.cast_card_eq_zero F)
  have ho : Odd (Nat.card F) := by
    obtain ⟨⟨n, hn⟩, -, h⟩ := FiniteField.card F 3
    rw [Nat.card_eq_fintype_card, h]; exact Odd.pow (by decide)
  have ho' := Nat.odd_iff.1 ho
  have hreg := regSet_card F ho
  obtain ⟨a1, -, a3⟩ := a_15 F ho
  obtain ⟨c1, c2, -⟩ := a_15_num (Nat.card F) ho (by omega)
  have hc2 := aC_two ho'
  set q := Nat.card F with hq
  set N := Nat.card (PSp4 F) with hN
  have hN0 : 0 < N := Nat.card_pos
  have hc3 : ¬ 3 ∣ aC q := fun h ↦ by
    have := Nat.dvd_gcd h (h3q.mul_right (q ^ 2 - 1))
    rw [c2] at this; omega
  -- the two sets
  let A : Set (PSp4 F) := {x | x ≠ 1 ∧ IsPiElt (aPi q) x}
  have hsum : Nat.card (RegSet F) + Nat.card A ≤ Nat.card {y : PSp4 F // (orderOf y).Coprime 3} := by
    refine card_two (C := {y : PSp4 F | (orderOf y).Coprime 3}) ?_ ?_ ?_
    · rintro z ⟨a, b, ha, hb, hab, g, rfl⟩
      change (orderOf _).Coprime 3
      rw [orderOf_conj', Nat.coprime_comm]
      exact Nat.prime_three.coprime_iff_not_dvd.2 (order_tw ho hab ha hb)
    · rintro z ⟨-, hz⟩
      change (orderOf z).Coprime 3
      rw [Nat.coprime_comm]
      exact Nat.prime_three.coprime_iff_not_dvd.2 fun h ↦ hc3 (hz 3 Nat.prime_three h).2
    · rw [Set.disjoint_left]
      rintro z ⟨a, b, ha, hb, hab, g, rfl⟩ ⟨hz1, hz⟩
      have h1 : (QuotientGroup.mk (tw a b) : PSp4 F) ≠ 1 := fun h ↦ hz1 (by rw [h]; group)
      have h2 : IsPiElt (aPi q) (QuotientGroup.mk (tw a b) : PSp4 F) := fun s hs h ↦
        hz s hs (by rwa [orderOf_conj'])
      have h4 := cent_tw_even (a := a) (b := b) ho
      rw [(a1 _ h1 h2).2] at h4
      rw [Nat.odd_iff] at c1; omega
  have hA : Nat.card A = piCount (PSp4 F) (aPi q) := rfl
  rw [hA] at hsum
  set z := Nat.card (RegSet F)
  set k := piCount (PSp4 F) (aPi q)
  -- `35 N ≤ 242 z`
  have h5 : 35 * N ≤ 242 * z := by
    obtain ⟨x, hx⟩ : ∃ x, q = x + 9 := ⟨q - 9, by omega⟩
    rw [hx, show x + 9 - 2 = x + 7 by omega, show x + 9 - 4 = x + 5 by omega] at hreg
    have h6 : 35 * (x + 9 + 2) ^ 2 ≤ 121 * ((x + 7) * (x + 5)) := by nlinarith
    have h7 : 35 * N * (x + 9 + 2) ^ 2 ≤ 242 * z * (x + 9 + 2) ^ 2 := by
      calc 35 * N * (x + 9 + 2) ^ 2 = 35 * (x + 9 + 2) ^ 2 * N := by ring
        _ ≤ 121 * ((x + 7) * (x + 5)) * N := Nat.mul_le_mul_right _ h6
        _ = 121 * ((x + 7) * (x + 5) * N) := by ring
        _ ≤ 121 * (2 * z * (x + 9 + 2) ^ 2) := Nat.mul_le_mul_left _ hreg
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right h7 (by positivity)
  -- `40 N ≤ 164 k`
  have h6 : 40 * N ≤ 164 * k := by
    have h7 : 81 ≤ q ^ 2 := by nlinarith
    obtain ⟨y, hy⟩ : ∃ y, aC q = y + 41 := ⟨aC q - 41, by omega⟩
    rw [hy, show y + 41 - 1 = y + 40 by omega] at a3
    refine Nat.le_of_mul_le_mul_right (c := y + 41) ?_ (by omega)
    calc 40 * N * (y + 41) ≤ 41 * (N * (y + 40)) := by nlinarith
      _ = 41 * (k * (4 * (y + 41))) := by rw [a3]
      _ = _ := by ring
  omega

theorem card_ne_one (H : Type) [Group H] [Finite H] :
    Nat.card {y : H // y ≠ 1} = Nat.card H - 1 := by
  classical
  haveI := Fintype.ofFinite H
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
    ← Nat.card_eq_fintype_card]

/-- 3.3 for `q = 3`: `T` would have 1296 Sylow 5-subgroups. -/
theorem a2_q3 {G : Type} [Group G] [Finite G] (T : Subgroup G) (hT : Nat.card T = 8640)
    (hG : Nat.card G = 25920) (hmem : ∀ x : G, IsPiElt (aPi 3) x → x ∈ T)
    (hc : piCount G (aPi 3) = 5184) : False := by
  classical
  haveI := Fact.mk (by norm_num : Nat.Prime 5)
  have hpi : ∀ s ∈ aPi 3, s = 5 := fun s hs ↦
    (Nat.prime_dvd_prime_iff_eq hs.1 (by norm_num)).1 (show s ∣ 5 from hs.2)
  have h5 : 5 ∈ aPi 3 := ⟨by norm_num, show 5 ∣ 5 from dvd_rfl⟩
  have hf : (8640 : ℕ).factorization 5 = 1 := by
    have h1 : rPart 5 8640 = 5 ^ 1 := rPart_of_form (m := 1728) (by norm_num) (by norm_num) (by norm_num)
    exact Nat.pow_right_injective (by norm_num : 2 ≤ 5) h1
  have hP : ∀ P : Sylow 5 T, Nat.card P = 5 := fun P ↦ by
    rw [P.card_eq_multiplicity, hT, hf, pow_one]
  have hord : ∀ x : G, x ≠ 1 → IsPiElt (aPi 3) x → orderOf x = 5 := by
    intro x hx1 hx
    have h1 : orderOf x ∣ 25920 := hG ▸ orderOf_dvd_natCard x
    have h2 := Nat.eq_prime_pow_of_unique_prime_dvd (orderOf_pos x).ne'
      (p := 5) fun {r} hr h3 ↦ hpi r (hx r hr h3)
    rw [h2] at h1 ⊢
    set n := (orderOf x).primeFactorsList.length
    have h3 : n ≠ 0 := fun h ↦ hx1 (orderOf_eq_one_iff.1 (by rw [h2, h, pow_zero]))
    have h4 : n < 2 := by
      by_contra h4
      have := (pow_dvd_pow 5 (Nat.not_lt.1 h4)).trans h1
      norm_num at this
    rw [show n = 1 by omega, pow_one]
  let f : (Σ P : Sylow 5 T, {y : P // y ≠ 1}) → {x : G // x ≠ 1 ∧ IsPiElt (aPi 3) x} := fun v ↦
    ⟨((v.2.1 : T) : G), fun h ↦ v.2.2 (Subtype.ext (Subtype.ext h)), fun s hs h ↦ by
      have h1 : orderOf ((v.2.1 : T) : G) ∣ 5 := by
        have := (orderOf_dvd_natCard v.2.1).trans (hP v.1).dvd
        rwa [Subgroup.orderOf_coe, Subgroup.orderOf_coe]
      rw [(Nat.prime_dvd_prime_iff_eq hs (by norm_num)).1 (h.trans h1)]; exact h5⟩
  have hgen : ∀ (P : Sylow 5 T) (y : P), y ≠ 1 → (P : Subgroup T) = zpowers (y : T) := by
    intro P y hy
    symm
    refine Subgroup.eq_of_le_of_card_ge (by rw [zpowers_le]; exact y.2) ?_
    have h1 : orderOf (y : T) ∣ 5 := by
      have := (orderOf_dvd_natCard y).trans (hP P).dvd
      rwa [Subgroup.orderOf_coe]
    have h2 : orderOf (y : T) = 5 := ((Nat.dvd_prime (by norm_num)).1 h1).resolve_left fun h ↦
      hy (Subtype.ext (orderOf_eq_one_iff.1 h))
    rw [Nat.card_zpowers, h2]; exact (hP P).le
  have hbij : Function.Bijective f := by
    constructor
    · rintro ⟨P, y, hy⟩ ⟨P', y', hy'⟩ h
      have h1 : ((y : T) : G) = ((y' : T) : G) :=
        congrArg (fun z : {x : G // x ≠ 1 ∧ IsPiElt (aPi 3) x} ↦ (z : G)) h
      have h2 : (y : T) = (y' : T) := Subtype.ext h1
      have h3 : P = P' := Sylow.ext (by rw [hgen P y hy, hgen P' y' hy', h2])
      subst h3
      have h4 : y = y' := Subtype.ext h2
      subst h4; rfl
    · rintro ⟨x, hx1, hx⟩
      have h1 := hord x hx1 hx
      let x' : T := ⟨x, hmem x hx⟩
      have h2 : orderOf x' = 5 := by rw [← h1]; exact Subgroup.orderOf_mk x _
      let P : Sylow 5 T := Sylow.ofCard (zpowers x') (by rw [Nat.card_zpowers, h2, hT, hf, pow_one])
      refine ⟨⟨P, ⟨⟨x', mem_zpowers x'⟩, fun h ↦ hx1 ?_⟩⟩, rfl⟩
      exact congrArg (fun y : P ↦ ((y : T) : G)) h
  have h1 := Nat.card_congr (Equiv.ofBijective f hbij)
  haveI := Fintype.ofFinite (Sylow 5 T)
  have h2 : ∀ P : Sylow 5 T, Nat.card {y : P // y ≠ 1} = 4 := by
    exact fun P ↦ (card_ne_one P).trans (congrArg (· - 1) (hP P))
  rw [Nat.card_sigma, Finset.sum_congr rfl fun P _ ↦ h2 P, Finset.sum_const, smul_eq_mul,
    Finset.card_univ, ← Nat.card_eq_fintype_card] at h1
  have h3 : Nat.card (Sylow 5 T) * 4 = 5184 := h1.trans hc
  obtain ⟨P⟩ : Nonempty (Sylow 5 T) := inferInstance
  have h4 : Nat.card (Sylow 5 T) ∣ 8640 := by
    rw [P.card_eq_index_normalizer, ← hT]; exact index_dvd_card _
  rw [show Nat.card (Sylow 5 T) = 1296 by omega] at h4
  norm_num at h4

theorem a_2 : A_2 := by
  intro hTh hGK _ _ F _ _ ho G _ hG
  haveI := InCl.finite hG
  have h3 := three_le ho
  have ho' := Nat.odd_iff.1 ho
  obtain ⟨T, hT, hTs, h1, h4, hidx, hmem, -, hcount⟩ := a2_core hTh hGK F ho G hG
  refine ⟨T, hT, hTs, ?_⟩
  obtain ⟨c1, c2, c5, -⟩ := a_15_num (Nat.card F) ho h3
  have hc2 := aC_two ho'
  have hidx2 := (t1_4_index (PSp4 F) G hG T hT).2
  have hN : Nat.card (PSp4 F) = aN (Nat.card F) := card_psp ho
  have hN0 := aN_pos ho' h3
  obtain ⟨-, -, a3⟩ := a_15 F ho
  rcases (by omega : T.index = 1 ∨ T.index = 2 ∨ T.index = 3 ∨ T.index = 4) with h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · -- 3.3
    by_cases h3q : 3 ∣ Nat.card F
    swap
    · exact .inr (.inr ⟨h, h3q⟩)
    exfalso
    obtain ⟨q, hqF, hq⟩ := exists_pp F ho
    have hq3 : q.p = 3 := by
      rw [← hqF, q.card_def] at h3q
      exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_three q.prime_p).1
        (Nat.prime_three.dvd_of_dvd_pow h3q)).symm
    have hf := q.exponent_pos
    rcases Nat.lt_or_ge 1 q.exponent with h5 | h5
    · have h9 : 9 ≤ Nat.card F := by
        rw [← hqF, q.card_def, hq3]
        exact (Nat.pow_le_pow_right (by norm_num) h5 : 3 ^ 2 ≤ _)
      haveI : CharP F 3 := charP_of_card (k := q.exponent) Nat.prime_three
        (by rw [← hqF, q.card_def, hq3])
      have h6 := a_33 F h9
      rw [h] at hidx2
      omega
    · have h9 : Nat.card F = 3 := by
        rw [← hqF, q.card_def, hq3, show q.exponent = 1 by omega]; norm_num
      rw [h9] at hidx hcount hmem hN
      have e1 : aN 3 = 25920 := rfl
      have e2 : aC 3 = 5 := rfl
      rw [e1] at hidx hcount hN
      rw [e2] at hcount
      exact a2_q3 T (by rw [h] at hidx; omega) (hG.1.trans hN) hmem (by omega)
  · -- 3.2
    exfalso
    obtain ⟨p, hc⟩ := CharP.exists F
    haveI := hc
    haveI hpf : Fact p.Prime :=
      ⟨(CharP.char_is_prime_or_zero F p).resolve_right (CharP.char_ne_zero_of_finite F p)⟩
    haveI := Fintype.ofFinite F
    have hpq : p ∣ Nat.card F := by
      rw [Nat.card_eq_fintype_card]
      exact (CharP.cast_eq_zero_iff F p _).1 (FiniteField.cast_card_eq_zero F)
    have hp2 : p % 2 = 1 := by
      rcases hpf.out.eq_two_or_odd with h1 | h1
      · subst h1; omega
      · exact h1
    -- the unipotent element
    have hup : uni F ^ p ^ 2 = 1 := by
      haveI : CharP (M4 F) p := inferInstance
      refine Subtype.ext ?_
      change (uniM F) ^ p ^ 2 = 1
      have h5 : (uniM F - 1) ^ p ^ 2 = 0 := by
        refine pow_eq_zero_of_le ?_ uni_nil
        have := Nat.pow_le_pow_left hpf.out.two_le 2
        omega
      rw [sub_pow_char_pow_of_commute p 2 (Commute.one_right (uniM F)), one_pow, sub_eq_zero] at h5
      exact h5
    have hp2o : p ^ 2 % 2 = 1 := by rw [Nat.pow_mod, hp2]
    set u : PSp4 F := QuotientGroup.mk (uni F) with hu
    have hu1 : u ≠ 1 := fun h5 ↦ uni_ne (center_odd ((QuotientGroup.eq_one_iff _).1 h5) hp2o hup)
    have hup' : u ^ p ^ 2 = 1 := by rw [hu, ← QuotientGroup.mk_pow, hup]; rfl
    have hupr : ∀ s : ℕ, s.Prime → s ∣ orderOf u → s = p := fun s hs h5 ↦
      (Nat.prime_dvd_prime_iff_eq hs hpf.out).1
        (hs.dvd_of_dvd_pow (h5.trans (orderOf_dvd_of_pow_eq_one hup')))
    have hcent : Nat.card (centralizer {u}) ≤ Nat.card F ^ 2 := by
      have h5 := cent_lift ho (a := uni F) fun g hg ↦ by
        have h6 : g * uni F * g⁻¹ = uni F := by
          refine lift_uniq hp2o ?_ hup ?_
          · rw [conj_pow, hup]; group
          · rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hg, mul_inv_cancel_right]
        exact mul_inv_eq_iff_eq_mul.1 h6
      have h6 : 2 * Nat.card (centralizer {u}) ≤ 2 * Nat.card F ^ 2 :=
        h5.trans (card_cent_uni (two_ne ho))
      omega
    have hcls := cls_card u
    let A : Set (PSp4 F) := {x | x ≠ 1 ∧ IsPiElt (aPi (Nat.card F)) x}
    have hsum : Nat.card (Cls u) + Nat.card A ≤
        Nat.card {y : PSp4 F // (orderOf y).Coprime T.index} := by
      rw [h]
      have cop : ∀ n : ℕ, ¬ 2 ∣ n → n.Coprime 4 := fun n hn ↦
        Nat.Coprime.pow_right 2 (Nat.coprime_comm.1 (Nat.prime_two.coprime_iff_not_dvd.2 hn))
      refine card_two (C := {y : PSp4 F | (orderOf y).Coprime 4}) ?_ ?_ ?_
      · rintro z ⟨g, rfl⟩
        change (orderOf _).Coprime 4
        rw [orderOf_conj']
        refine cop _ fun h5 ↦ ?_
        have := hupr 2 Nat.prime_two h5
        omega
      · rintro z ⟨-, hz⟩
        refine cop _ fun h5 ↦ ?_
        have := (hz 2 Nat.prime_two h5).2
        rw [Nat.odd_iff] at c1; omega
      · rw [Set.disjoint_left]
        rintro z ⟨g, rfl⟩ ⟨-, hz⟩
        obtain ⟨s, hs, hsu⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.1 hu1)
        have h5 := hz s hs (by rwa [orderOf_conj'])
        rw [hupr s hs hsu] at h5
        exact hpf.out.one_lt.ne' (Nat.dvd_one.1 (c2 ▸ Nat.dvd_gcd h5.2 (hpq.mul_right _)))
    have hA : Nat.card A = piCount (PSp4 F) (aPi (Nat.card F)) := rfl
    rw [hA] at hsum
    rw [h] at hidx2 hsum
    rw [hN] at hcls hidx2 a3
    set q := Nat.card F
    set n := aN q
    set c := aC q
    set k := piCount (PSp4 F) (aPi q)
    set l := Nat.card (Cls u)
    have h5 : (l + k) * 4 ≤ n := (Nat.mul_le_mul_right 4 hsum).trans hidx2
    have h6 : n ≤ l * q ^ 2 := hcls.trans (Nat.mul_le_mul_left _ hcent)
    obtain ⟨y, hy⟩ : ∃ y, c = y + 1 := ⟨c - 1, by omega⟩
    rw [hy, Nat.add_sub_cancel] at a3
    -- `4 c l ≤ n`
    have h7 : 4 * (y + 1) * l ≤ n := by
      have h8 := Nat.mul_le_mul_right (y + 1) h5
      nlinarith
    have h8 : l * (4 * (y + 1)) ≤ l * q ^ 2 := by linarith
    have hl0 : 0 < l := by
      rcases Nat.eq_zero_or_pos l with h9 | h9
      · rw [h9, zero_mul] at h6; omega
      · exact h9
    have h9 := Nat.le_of_mul_le_mul_left h8 hl0
    omega

end Kourovka.Blueprint.TD
