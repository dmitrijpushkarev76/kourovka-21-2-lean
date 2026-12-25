import KourovkaLean.TrackC.Necessary
import KourovkaLean.TrackC.Prop5
import KourovkaLean.TrackC.Prop6
import KourovkaLean.TrackC.Prop78
import KourovkaLean.TrackA.PSL2Main

/-!
# Vol. II, Part VII: Propositions 5 and 6, `Fam_Gap_of`, and the chain from Lemma VII.3 to the Gap Lemma

The theorems `..._of` have earlier statements of the blueprint as arguments.
-/

namespace Kourovka.Blueprint

open TauCeti Allowed Subgroup

theorem mf_even {E : EvenFamily} {n f : ℕ} (hS : GapRange E n f) : Even (E.m n * f) :=
  (gap_notation E n f hS).2.1.mul_right f

theorem SocleIs.congr {G A B : Type} [Group G] [Group A] [Group B] (e : A ≃* B) (h : SocleIs G A) :
    SocleIs G B := by
  obtain ⟨h1, ⟨e'⟩⟩ := h
  exact ⟨h1, ⟨e'.trans e⟩⟩

/-- `NumCond` for the group `T` itself, written with the numbers of the list. -/
theorem numCond_list (ho : Ext_Orders) (hout : Ext_Out) {E : EvenFamily} {n f : ℕ} {T : Type}
    [Group T] {d' : ValidLieTypeIndex} (ht : Nonempty (T ≃* d'.Group))
    (h : NumCond E n f (Nat.card T) (Inn T).index) :
    NumCond E n f (lieOrder d'.val) (lieOut d'.val) := by
  rwa [index_Inn_congr ht.some, out_index hout, Nat.card_congr ht.some.toEquiv, ho] at h

theorem fam_Gap_of : Fam_Gap_of := by
  intro hs hB hN d hd G _ hG
  rcases hB d hd G hG with ⟨⟨e⟩⟩ | ⟨T, _, hT, hk⟩
  · exact isSimpleGroup_congr e (hs d)
  · exact absurd hk (hN d hd G T hT)

theorem prop_6 : Prop_6 := by
  intro ho hout hz a1 a3 a4 d hd G T _ _ hG
  obtain ⟨E, n, f, hS⟩ := (gap_index d).1 hd
  have h := (lemma_VII1 ho a1 a3 a4 d E n f hS G T hG).2.1
  refine ⟨fun s hs ↦ (prop6_num hz E n f hS.2).1 s ?_,
    fun d' hd' ht ↦ (prop6_num hz E n f hS.2).2 ?_⟩
  · rw [← hs.1, ← hs.2.1]; exact h
  · have := numCond_list ho hout ht h
    rwa [hd'] at this

theorem prop_5 : Prop_5 := by
  intro ho hout hz a1 a2 a3 a4 d hd G T _ _ hG k ht
  obtain ⟨E, n, f, hS⟩ := (gap_index d).1 hd
  have hs := hG.2.2.2.congr ht.some
  by_cases hE : E = .Sp → Odd n
  · exact theorem_A3 hz a1 a2 a3 d E n f hS hE G hG.1 k hs
  push Not at hE
  obtain ⟨rfl, hev⟩ := hE
  have h := lemma_VII1 ho a1 a3 a4 d _ n f hS G T hG
  have h3 : 3 ≤ n := hS.2.2.1
  have h4 : 4 ≤ n := by
    rcases Nat.lt_or_ge n 4 with h | h
    · obtain rfl : n = 3 := by omega
      exact absurd hev (by decide)
    · exact h
  haveI := d.finite
  have key : ∀ w : ℕ, w.Prime → orderOf ((2 ^ f : ℕ) : ZMod w) = 2 * n → w ≤ k ∧ k ≤ w + 3 := by
    intro w hw how
    have hw7 := h.1 w hw how
    refine lemma_A2 d.Group G k w hG.1 hs hw (by omega) (two_nonadjacent a1 hS hw (by omega) how) ?_
    rw [← Nat.card_congr ht.some.toEquiv]; exact hw7.2.1
  obtain ⟨u, hu, -, hou, -, -⟩ := gap_prime hz _ n f hS.2
  have h5 : 5 ≤ k := by
    have := (key u hu hou).1
    have := (h.1 u hu hou).1
    omega
  have hN := h.2.1
  haveI : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 (by omega)
  have hc : Nat.card (alternatingGroup (Fin k)) = k.factorial / 2 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]
  rw [index_Inn_congr ht.some, hout.2 k h5, Nat.card_congr ht.some.toEquiv, hc] at hN
  exact prop5_num hz n f k h4 hev hS.2.1 key hN

/-! ## The chain from Lemma VII.3 -/

theorem cor_VII3_of (l3 : Lemma_VII3) : Cor_VII3 := by
  intro ho hq hm hc hl a1 a3 a4 d E n f hS G T _ _ hG d' hd' ht
  obtain ⟨_, _, hsec⟩ := lemma_VII1 ho a1 a3 a4 d E n f hS G T hG
  obtain ⟨e, he, ψ, hψ⟩ := cor_VII2 T _ hG.2.2.1 hsec
  obtain ⟨j⟩ := ht
  have hN := (gap_notation E n f hS.2).2.2.2.2.1
  have key := l3 hq hm hc hl d' hd'
  have hemb : EmbedsPGL d'.Group e := ⟨ψ.comp j.symm.toMonoidHom, hψ.comp j.symm.injective⟩
  by_cases h1 : ∃ q, d'.val = .twistedA 3 q ∧ q.card = 3
  · obtain ⟨q, h, h'⟩ := h1
    rw [h]; simp only [LieTypeIndex.fieldOrder_twistedA, h', gapH]; omega
  by_cases h2 : ∃ q, d'.val = .B 3 q ∧ q.card = 3
  · obtain ⟨q, h, h'⟩ := h2
    rw [h]; simp only [LieTypeIndex.fieldOrder_B, h', gapH]; omega
  by_cases h3 : ∃ q, d'.val = .G2 q ∧ q.card = 3
  · obtain ⟨q, h, h'⟩ := h3
    rw [h]; simp only [LieTypeIndex.fieldOrder_G2, h', gapH]; omega
  push Not at h1 h2 h3
  have := key h1 h2 h3 e hemb
  omega

theorem prop_7_of (l3 : Lemma_VII3) : Prop_7 := by
  intro ho hout hq hm hc hl a1 a3 a4 d E n f hS h24 G T _ _ hG d' hd' ht
  have hQ := cor_VII3_of l3 ho hq hm hc hl a1 a3 a4 d E n f hS G T hG d' hd' ht
  obtain ⟨b1, b2, -, -, b5⟩ :=
    numCond_list ho hout ht (lemma_VII1 ho a1 a3 a4 d E n f hS G T hG).2.1
  obtain ⟨row, h1, h2, h3, h4, h5⟩ := prop7_pairs E n f hS.2 h24 d'.val d'.2.1 hd' hQ b1 b2
  subst h2 h3 h4
  exact b5 ⟨_, (prop7_table row h1 _ h5).2.2⟩

theorem prop_8_of (l3 : Lemma_VII3) : Prop_8 := by
  intro ho hout hq hm hc hl hC a1 a3 a4 d E n f hS _ G T _ _ hG d' hd' ht
  have hQ := cor_VII3_of l3 ho hq hm hc hl a1 a3 a4 d E n f hS G T hG d' hd' ht
  refine prop78_num hC E n f hS.2 d'.val d'.2.1 hd' ?_ hQ
    (numCond_list ho hout ht (lemma_VII1 ho a1 a3 a4 d E n f hS G T hG).2.1)
  intro q hqq
  have := d'.2.2
  rw [hqq, LieTypeIndex.isDuplicateRepresentative_iff] at this
  simp only [true_and] at this
  omega

theorem gap_Lemma_of (l3 : Lemma_VII3) : Gap_Lemma := by
  intro ho hout hq hm hc hl hz hC h1 h2 h3 h4 d hd G T _ _ hG hk
  rcases hk with ⟨k, _, hk⟩ | ⟨s, hs⟩ | ⟨d', hd', ht⟩ | ⟨d', hd', ht⟩
  · exact prop_5 ho hout hz h1 h2 h3 h4 d hd G T hG k hk
  · exact (prop_6 ho hout hz h1 h3 h4 d hd G T hG).1 s hs
  · exact (prop_6 ho hout hz h1 h3 h4 d hd G T hG).2 d' hd' ht
  · obtain ⟨E, n, f, hS⟩ := (gap_index d).1 hd
    rcases Nat.lt_or_ge (E.m n * f) 26 with h | h
    · have h24 : E.m n * f ≤ 24 := by
        obtain ⟨a, ha⟩ := mf_even hS.2
        omega
      exact prop_7_of l3 ho hout hq hm hc hl h1 h3 h4 d E n f hS h24 G T hG d' hd' ht
    · exact prop_8_of l3 ho hout hq hm hc hl hC h1 h3 h4 d E n f hS h G T hG d' hd' ht

end Kourovka.Blueprint
