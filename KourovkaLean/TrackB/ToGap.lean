import KourovkaLean.Blueprint.PartIII
import KourovkaLean.Blueprint.Gap
import KourovkaLean.Item1.Bridge
import KourovkaLean.Item1.SolvableRadical

/-!
# The statements of Part III give the five inputs `III_...` of `Blueprint/Gap.lean`

Each theorem takes blueprint statements of Part III as arguments. They are proved in this folder.
-/

namespace Kourovka.Blueprint

open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower SporadicName)
open Kourovka.Allowed Subgroup

theorem socle_eq (X : Type) [Group X] : Kourovka.Blueprint.socle X = Subgroup.socle X := by
  rw [Subgroup.socle_def, Kourovka.Blueprint.socle]
  congr 1
  ext N
  simp only [Set.mem_setOf_eq, Subgroup.IsMinimalNormal]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun M hle hM => h3 M hM hle⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun M hM hle => h3 M hle hM⟩

theorem gap_card_eq {q : PrimePower} {f : ℕ} (hp : q.p = 2) (hf : q.exponent = f) : q.card = 2 ^ f := by
  rw [PrimePower.card_def, hp, hf]

theorem gap_inB {d : ValidLieTypeIndex} {E n f} (h : GapS d E n f) : InB d.val := by
  obtain ⟨⟨q, hp, hf, hd⟩, h1, h2⟩ := h
  have hc := gap_card_eq hp hf
  have key : q.card = 2 → f = 1 := fun h => by
    rw [hc] at h
    exact Nat.pow_right_injective (le_refl 2) (by simpa using h)
  cases E <;> simp only at hd h2 <;> rw [hd] <;> simp only [InB]
  · exact ⟨hp, h2.1, fun ⟨a, b⟩ => h2.2 (by rw [a, key b])⟩
  · exact ⟨hp, h2.1, h2.2.1, fun ⟨a, b⟩ => h2.2.2 (by rw [a, key b])⟩

theorem gap_isU1 {d : ValidLieTypeIndex} {E n f} (h : GapS d E n f) {u : ℕ} (hu : u.Prime)
    (ho : orderOf ((2 ^ f : ℕ) : ZMod u) = E.m n) : IsU1 d.val u := by
  obtain ⟨⟨q, hp, hf, hd⟩, h1, h2⟩ := h
  have hc := gap_card_eq hp hf
  cases E <;> simp only at hd h2 <;> rw [hd] <;>
    refine ⟨hu, ?_, ?_⟩ <;> simp only [ordOne, ordBase, LieTypeIndex.fieldOrder_B,
      LieTypeIndex.fieldOrder_D, hc, EvenFamily.m] at * <;> first | omega | (exact_mod_cast ho)

theorem gap_isU2 {d : ValidLieTypeIndex} {E n f} (h : GapS d E n f) {u : ℕ} (hu : u.Prime)
    (ho : SecondPrime E n f u) : IsU2 d.val u ∧ ¬ EvenSp d.val := by
  obtain ⟨⟨q, hp, hf, hd⟩, h1, h2⟩ := h
  have hc := gap_card_eq hp hf
  cases E <;> simp only [SecondPrime] at hd h2 ho <;> rw [hd]
  · refine ⟨⟨hu, ?_, ?_⟩, ?_⟩
    · simp only [ordTwo, if_pos ho.1]; omega
    · simp only [ordTwo, if_pos ho.1, ordBase, LieTypeIndex.fieldOrder_B, hc]
      exact_mod_cast ho.2
    · rintro ⟨n', q', he, hev⟩
      injection he with a b
      subst a
      exact (Nat.not_even_iff_odd.2 ho.1) hev
  · have hn : ¬ Odd n := Nat.not_odd_iff_even.2 h2.2.1
    refine ⟨⟨hu, ?_, ?_⟩, ?_⟩
    · simp only [ordTwo, if_neg hn]; omega
    · simp only [ordTwo, if_neg hn, ordBase, LieTypeIndex.fieldOrder_D, hc]
      exact_mod_cast ho
    · rintro ⟨n', q', he, _⟩
      cases he

theorem iii_nonadjacent_two_of (hO : Ext_Orders) (hS : Ext_Simple) (h : III_adjacency) :
    III_nonadjacent_two := by
  intro d E n f hd u hu ho
  obtain ⟨h1, h2⟩ := gap_isU2 hd hu ho
  exact (((h hO hS d (Or.inr (Or.inr (gap_inB hd)))).2.1 u h1).2.2 h2).symm

theorem iii_ii_of (hO : Ext_Orders) (hS : Ext_Simple) (hZ : Ext_Zsigmondy) (hFT : Ext_FeitThompson)
    (hF : Ext_FrobeniusComplementTwo) (hCA : Ext_CA) (h : III_9_primes) : III_ii := by
  intro d E n f hd G _ hG u hu ho
  obtain ⟨-, -, h3⟩ := h hO hS hZ hFT hF hCA d (gap_inB hd) G hG
  have := h3 u (ho.imp (gap_isU1 hd hu) (gap_isU2 hd hu))
  refine ⟨this.2, ?_⟩
  rintro T _ ⟨hn, ⟨e⟩⟩
  rw [← Nat.card_congr e.toEquiv, socle_eq]
  exact this.1

theorem gap_part {d : ValidLieTypeIndex} (h : InB d.val) : part d.val = .Gap := by
  obtain ⟨d, hv⟩ := d
  cases d <;> simp only [InB] at h
  · rename_i n q
    simp only [part, if_pos h.1]
    rw [if_neg (by omega), if_neg h.2.2]
  · rename_i n q
    simp only [part, if_pos h.1]
    rw [if_neg]
    rintro (a | a)
    · exact Nat.not_odd_iff_even.2 h.2.2.1 a
    · exact h.2.2.2 a

theorem part_inB {d : ValidLieTypeIndex} (h : part d.val = .Gap) : InB d.val := by
  obtain ⟨d, hv⟩ := d
  cases d <;> simp only [part] at h <;> (try (split_ifs at h)) <;> (try contradiction) <;>
    simp only [InB]
  · rename_i n q h1 h2 h3
    have := hv.1.1
    exact ⟨h1, by omega, h3⟩
  · rename_i n q h1 h2
    push_neg at h2
    exact ⟨h1, hv.1, h2.1, fun a => h2.2 a.1 a.2⟩

theorem iii_TheoremB_of (hC : Ext_CFSG) (hO : Ext_Orders) (hS : Ext_Simple) (hOut : Ext_Out) (hCA : Ext_CA)
    (hZ : Ext_Zsigmondy) (hFT : Ext_FeitThompson) (hF : Ext_FrobeniusComplementTwo)
    (h : III_TheoremB_full) : III_TheoremB := by
  intro d hp G _ hG
  obtain ⟨h1, h2 | ⟨h2, h3⟩⟩ := h hC hO hS hOut hCA hZ hFT hF d (Or.inl (part_inB hp)) G hG
  · exact Or.inl h2
  right
  haveI : Finite G := Nat.finite_of_card_ne_zero (hG.1 ▸ Nat.card_pos.ne')
  obtain ⟨a, b, c⟩ := TauCeti.isAlmostSimple_iff_socle.1 h1
  refine ⟨Soc G, inferInstance, ⟨hG, even_iff_two_dvd.2 h2, ⟨inferInstance, a, ?_⟩, inferInstance,
    ⟨?_⟩⟩, h3.1⟩
  · by_contra hc
    push_neg at hc
    exact b ⟨⟨fun x y => hc x y⟩⟩
  · rw [socle_eq]
    exact MulEquiv.refl _

theorem iii_i_of (hC : Ext_CFSG) (hO : Ext_Orders) (hS : Ext_Simple) (hOut : Ext_Out) (hCA : Ext_CA)
    (hZ : Ext_Zsigmondy) (hFT : Ext_FeitThompson) (hF : Ext_FrobeniusComplementTwo)
    (h9 : III_9_primes) (h : III_for_Gap) : III_i := by
  intro d E n f hd G _ hG hev
  haveI : Finite G := Nat.finite_of_card_ne_zero (hG.1 ▸ Nat.card_pos.ne')
  have hns : ¬ IsSimpleGroup G := by
    intro hs
    have hsol := (h9 hO hS hZ hFT hF hCA d (gap_inB hd) G hG).1
    obtain ⟨r1, r2, -⟩ := solvableRadicalSpec G
    rcases r1.eq_bot_or_eq_top with hb | ht
    · rw [hb] at hev; simp at hev
    · rw [ht] at r2
      exact hsol (Group.isSolvable_of_surjective (f := (Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G).toMonoidHom) Subgroup.topEquiv.surjective)
  obtain ⟨-, -, -, -, m, h1, h2, h3, h4⟩ :=
    h hC hO hS hOut hCA hZ hFT hF d (gap_part (gap_inB hd)) G hG hns
  refine ⟨m, h1, ?_, h3, h4⟩
  obtain ⟨⟨q, hp, hf, hd'⟩, -, -⟩ := hd
  cases E <;> simp only at hd' <;> rw [hd'] at h2 <;>
    simpa [ordOne, EvenFamily.m, hf] using h2

theorem iii_adjacent_of (hO : Ext_Orders) (hS : Ext_Simple)
    (h : III_centralizers_BD) : III_adjacent := by
  intro d E n f hd u r hu hr hne ho hadj
  simp only [Nonadjacent, not_not] at hadj
  obtain ⟨z, hz⟩ := hadj
  have hx : orderOf (z ^ r) = u := by
    rw [orderOf_pow, hz, Nat.gcd_eq_right (Dvd.intro_left u rfl), Nat.mul_div_cancel _ hr.pos]
  obtain ⟨⟨q, hp, hf, hd'⟩, h1, h2⟩ := hd
  have hc := gap_card_eq hp hf
  have hfo : d.val.fieldOrder = 2 ^ f := by
    cases E <;> simp only at hd' <;> rw [hd'] <;> simp only [LieTypeIndex.fieldOrder_B,
      LieTypeIndex.fieldOrder_D, hc]
  have hlcm : Nat.lcm 2 (E.m n) = E.m n := by
    apply Nat.lcm_eq_right
    cases E <;> simp only [EvenFamily.m] <;> omega
  have hBD : IsBD d.val n := by
    cases E
    · exact ⟨q, hp, Or.inl ⟨hd', h2.1⟩⟩
    · exact ⟨q, hp, Or.inr (Or.inl hd')⟩
  have key := h hO hS d n hBD u (z ^ r) hu hx
  rw [hfo, ho, hlcm] at key
  have key := key (by cases E <;> simp only [EvenFamily.m] at * <;> omega)
    (by cases E <;> simp only [EvenFamily.m] at * <;> omega)
  have hzc : r ∣ Nat.card (centralizer {z ^ r}) := by
    have hm : z ∈ centralizer {z ^ r} := by
      rw [mem_centralizer_singleton_iff]
      exact ((Commute.refl z).pow_right r).eq
    have := orderOf_dvd_natCard (⟨z, hm⟩ : centralizer {z ^ r})
    rw [← Subgroup.orderOf_coe] at this
    exact (Dvd.intro_left u hz.symm).trans this
  have hgap : centOrder d.val (E.m n) = gapC E n f := by
    cases E <;> simp only at hd' <;> rw [hd']
    · simp only [centOrder, EvenFamily.m, cycOrder, gapC, hc] at *
      rw [hlcm]
      simp [spOrder]
    · simp only [centOrder, EvenFamily.m, cycOrder, gapC, hc] at *
      rw [hlcm]
      have e1 : Even (2 * n - 2) := ⟨n - 1, by omega⟩
      have e2 : (2 * n - 2) / 2 = n - 1 := by omega
      have e3 : n - (n - 1) = 1 := by omega
      have e4 : ¬ Odd (2 * n - 2) := Nat.not_odd_iff_even.2 e1
      rw [e2, e3, if_pos e1]
      simp [omegaOrder, e4]
  exact hgap ▸ hzc.trans key


end Kourovka.Blueprint
