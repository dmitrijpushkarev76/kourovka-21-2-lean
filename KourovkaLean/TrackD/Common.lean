import KourovkaLean.TrackD.LieGen
import KourovkaLean.TrackC.Socle
import KourovkaLean.TrackC.Index
import KourovkaLean.TrackB.ToGap

/-!
# Common facts for `TrackD/`: the groups of the list, the index of the socle, the last step

`lieOrder_not_prime`, `nonabSimple_lie`, `card_Inn` repeat lemmas of `TrackB/Aut.lean`.
-/

namespace Kourovka.Blueprint.TD

open Allowed Subgroup
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

theorem finite_lie (hO : Ext_Orders) (d : ValidLieTypeIndex) : Finite d.Group :=
  Nat.finite_of_card_ne_zero (by rw [hO d]; exact (order_pos _ d.2.1).ne')

theorem lieOrder_not_prime (d : LieTypeIndex) (hd : d.Valid) : ¬ (lieOrder d).Prime := by
  intro hp
  obtain ⟨m, h1, h2⟩ := lieOrder_form d hd
  have hr := d.characteristic_prime
  have hN := lieN_pos d hd
  have ha := fieldExponent_pos d
  have hne : d.fieldExponent * lieN d ≠ 0 := (Nat.mul_pos ha hN).ne'
  have h3 : d.characteristic ∣ lieOrder d := h1 ▸ (dvd_pow_self _ hne).mul_right _
  have h4 := (Nat.prime_dvd_prime_iff_eq hr hp).1 h3
  have h5 : d.characteristic ^ (d.fieldExponent * lieN d) ∣ d.characteristic ^ 1 := by
    rw [pow_one]
    conv_rhs => rw [h4, h1]
    exact dvd_mul_right _ _
  have h6 := (Nat.pow_dvd_pow_iff_le_right hr.one_lt).1 h5
  have h7 : lieN d = 1 := by nlinarith
  have h8 : d.fieldExponent = 1 := by nlinarith
  obtain ⟨q, rfl⟩ := (lieN_eq_one_iff d hd).1 h7
  have hq : q.card = q.p := by
    have : q.exponent = 1 := by simpa using h8
    rw [q.card_def, this, pow_one]
  have hs := hd.1
  rw [LieTypeIndex.inStandardRange_iff] at hs
  have hq4 := hs.2 rfl
  rw [LieTypeIndex.characteristic_A, ← hq] at h4
  have h9 : lieOrder (.A 1 q) = q.card * (q.card ^ 2 - 1) / Nat.gcd 2 (q.card - 1) := by
    simp [lieOrder, inndiagOrder, diagNumber]
  rw [h9] at h4
  have h10 : Nat.gcd 2 (q.card - 1) ≤ 2 := Nat.gcd_le_left _ two_pos
  have h11 : Nat.gcd 2 (q.card - 1) ∣ q.card ^ 2 - 1 :=
    (Nat.gcd_dvd_right _ _).trans (by simpa using Nat.sub_dvd_pow_sub_pow q.card 1 2)
  have h12 := Nat.div_mul_cancel (h11.mul_left q.card)
  rw [← h4] at h12
  have h13 : 16 ≤ q.card ^ 2 := by nlinarith
  have h14 : q.card * 2 < q.card * (q.card ^ 2 - 1) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  nlinarith

theorem nonabSimple_lie (hO : Ext_Orders) (hS : Ext_Simple) (d : ValidLieTypeIndex) :
    NonabSimple d.Group := by
  haveI := finite_lie hO d
  haveI := hS d
  refine ⟨inferInstance, inferInstance, ?_⟩
  by_contra h
  push_neg at h
  haveI : IsMulCommutative d.Group := ⟨⟨h⟩⟩
  have hp : (Nat.card d.Group).Prime := IsSimpleGroup.prime_card
  rw [hO d] at hp
  exact lieOrder_not_prime _ d.2 hp

theorem card_Inn {T : Type} [Group T] (hT : NonabSimple T) : Nat.card (Inn T) = Nat.card T := by
  refine (Nat.card_congr (Equiv.ofInjective _ ?_)).symm
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro a ha
  by_contra h1
  obtain ⟨-, hs, x, y, hxy⟩ := hT
  have hz : a ∈ center T := by
    rw [mem_center_iff]
    intro t
    have h2 := DFunLike.congr_fun (MonoidHom.mem_ker.1 ha) t
    simp only [MulAut.conj_apply, MulAut.one_apply] at h2
    exact (mul_inv_eq_iff_eq_mul.1 h2).symm
  rcases (inferInstance : (center T).Normal).eq_bot_or_eq_top with h | h
  · rw [h] at hz; exact h1 hz
  · exact hxy (mem_center_iff.1 (by rw [h]; exact mem_top y) x)

/-- The index of a nonabelian simple socle divides `|Out|`. -/
theorem index_gen {X T : Type} [Group X] [Finite X] [Group T] (hT : NonabSimple T)
    (e : Subgroup.socle X ≃* T) :
    ∃ k, Nat.card X = Nat.card T * k ∧ k ∣ (Inn T).index := by
  haveI := hT.1
  haveI := finite_mulAut (U := T)
  have e' : Kourovka.Blueprint.socle X ≃* T := (MulEquiv.subgroupCongr (socle_eq X)).trans e
  obtain ⟨φ, h1, h2⟩ := embeds_aut hT e'
  refine ⟨(Inn T).relIndex φ.range, ?_, relIndex_dvd_index_of_normal _ _⟩
  have h3 : Nat.card φ.range = Nat.card X := (Nat.card_congr (Equiv.ofInjective _ h1)).symm
  have h4 := (Inn T).relIndex_mul_card φ.range
  rw [inf_eq_left.2 h2, card_Inn hT, h3] at h4
  rw [← h4, mul_comm]

theorem nonabSimple_soc {X : Type} [Group X] [Finite X] (h : TauCeti.IsAlmostSimple X) :
    NonabSimple (Subgroup.socle X) := by
  refine ⟨inferInstance, h.isSimpleGroup_socle, ?_⟩
  by_contra hc
  push Not at hc
  exact h.not_isMulCommutative_socle ⟨⟨hc⟩⟩

/-- `III_index` for a given `d`. -/
theorem index_lie (hO : Ext_Orders) (hS : Ext_Simple) (hOut : Ext_Out) {X : Type} [Group X]
    [Finite X] (d : ValidLieTypeIndex) (e : Subgroup.socle X ≃* d.Group) :
    ∃ k, Nat.card X = lieOrder d.val * k ∧ k ∣ lieOut d.val := by
  obtain ⟨k, h1, h2⟩ := index_gen (nonabSimple_lie hO hS d) e
  exact ⟨k, by rw [h1, hO d], out_index hOut d ▸ h2⟩

theorem card_Rbar (G : Type) [Group G] :
    Nat.card (Rbar G) * Nat.card (solvableRadical G) = Nat.card G := by
  rw [mul_comm]; exact Subgroup.card_mul_index _

/-- If `soc(G/K) ≅ S` and `|G| = |S|` then `G ≅ S`. -/
theorem iso_of_soc {G S : Type} [Group G] [Group S] [Finite S] (hG : Nat.card G = Nat.card S)
    (e : Soc G ≃* S) : Nonempty (G ≃* S) := by
  haveI : Finite G := Nat.finite_of_card_ne_zero (hG ▸ Nat.card_pos.ne')
  have h3 : Nat.card (Soc G) = Nat.card G := (Nat.card_congr e.toEquiv).trans hG.symm
  have h4 := card_Rbar G
  have h5 : Nat.card (Soc G) ∣ Nat.card (Rbar G) := Subgroup.card_subgroup_dvd_card _
  have h7 : 0 < Nat.card G := Nat.card_pos
  have h8 : Nat.card (Rbar G) = Nat.card G := Nat.dvd_antisymm ⟨_, h4.symm⟩ (h3 ▸ h5)
  have h9 : solvableRadical G = ⊥ := by
    rw [← Subgroup.card_eq_one]
    rw [h8] at h4
    exact Nat.eq_of_mul_eq_mul_left h7 (by omega)
  have h10 : Subgroup.socle (Rbar G) = ⊤ := Subgroup.eq_top_of_card_eq _ (by rw [h8]; exact h3)
  have f1 : G ≃* Rbar G :=
    (QuotientGroup.quotientBot.symm).trans (QuotientGroup.quotientMulEquivOfEq h9.symm)
  exact ⟨f1.trans ((Subgroup.topEquiv.symm.trans (MulEquiv.subgroupCongr h10.symm)).trans e)⟩

theorem pp_eq {q q' : PrimePower} (h : q.card = q'.card) : q = q' := by
  rw [q.card_def, q'.card_def] at h
  have h1 : q.p = q'.p := by
    have : q.p ∣ q'.p ^ q'.exponent := h ▸ dvd_pow_self _ q.exponent_pos.ne'
    exact (Nat.prime_dvd_prime_iff_eq q.prime_p q'.prime_p).1 (q.prime_p.dvd_of_dvd_pow this)
  refine PrimePower.ext h1 ?_
  rw [h1] at h
  exact Nat.pow_right_injective q'.prime_p.two_le h

theorem good_of {d : ValidLieTypeIndex} (hs : Ext_Simple)
    (h : ∀ (G : Type) [Group G], Item4.InCl G d.Group → Nonempty (G ≃* d.Group)) : Good d.Group := by
  intro G _ hG
  obtain ⟨e⟩ := h G hG
  exact isSimpleGroup_congr e (hs d)

/-- A normal `r`-subgroup that contains a Sylow `r`-subgroup is trivial (Lemma I.1 (c)). -/
theorem no_normal_sylow {S G : Type} [Group S] [Group G] (hS : NonabSimple S)
    (hG : Item4.InCl G S) {r : ℕ} (hr : r.Prime) {V : Subgroup G} (hV : V.Normal)
    (hp : IsPGroup r V) (hi : ¬ r ∣ V.index) : V = ⊥ := by
  haveI := hS.1
  haveI := InCl.finite hG
  haveI := Fact.mk hr
  exact (lemma_I1 _ _ hS hG).2.2.1 r (hp.toSylow hi) hr hV

end Kourovka.Blueprint.TD
