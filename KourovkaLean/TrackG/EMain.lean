import KourovkaLean.TrackG.EGrp
import KourovkaLean.TrackG.EKind
import KourovkaLean.TrackG.ELie
import Mathlib.GroupTheory.Perm.Cycle.PossibleTypes

/-!
# TEXT E, section 5 and the Theorem: `E_8`, `Theorem_E`, `E_Fam`
-/

namespace Kourovka.Blueprint.TG

open Allowed Subgroup
open TB4 (iv_14 kegel_almost simple_of_card)
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

theorem e_8 : E_8 := by
  intro hO hS hQ hL hU hTC hTP hTO hCC hTT hT hGK d hd G _ hG
  have hNS := nonabSimple_lie hO hS d
  haveI := hNS.1
  haveI := InCl.finite hG
  have key : ∀ c, IsEC d.val c → ∃ M, KegelC G c ⊥ M := fun c hc ↦ by
    obtain ⟨N, M, hK⟩ := e_3 hO hS hQ hL hU hTC hTP hTO hCC hTT hT hGK d hd G hG c hc
    obtain rfl := e_7 hO hS hQ hL hU hTC hTP hTO hCC hTT d hd G hG c hc N M hK
    exact ⟨M, hK⟩
  obtain ⟨c0, hc0⟩ := (e_1_num d.val hd).1
  obtain ⟨M, hK⟩ := key c0 hc0
  obtain ⟨hAS, hsoc⟩ := kegel_almost hK
  refine ⟨hAS, ?_, fun c hc ↦ ?_⟩
  · rw [hsoc]
    have h1 := (iv_14 d.Group G hG c0 ⊥ M hK).2
    have h2 := (e_1 hO hS hQ hL hU hTC hTP hTO hCC hTT d hd c0 hc0).2.2
    obtain ⟨-, -, -, n4, -⟩ := (e_1_num d.val hd).2.2 c0 hc0
    have h3 : piCount d.Group (piOf c0) + 1 ≤ Nat.card {y : d.Group // IsPiElt (piOf c0) y} := by
      let X := {y : d.Group // IsPiElt (piOf c0) y}
      have h4 : Nat.card (Option {x : d.Group // x ≠ 1 ∧ IsPiElt (piOf c0) x}) ≤ Nat.card X := by
        refine Nat.card_le_card_of_injective (fun o ↦ match o with
          | none => ⟨1, fun r hr h ↦ (hr.one_lt.ne' (Nat.dvd_one.1 (by simpa using h))).elim⟩
          | some x => ⟨x.1, x.2.2⟩) ?_
        rintro (_ | a) (_ | b) h
        · rfl
        · exact absurd (congrArg Subtype.val h).symm b.2.1
        · exact absurd (congrArg Subtype.val h) a.2.1
        · exact congrArg some (Subtype.ext (congrArg (fun z : X ↦ (z : d.Group)) h))
      rwa [Finite.card_option] at h4
    have hS0 : 0 < Nat.card d.Group := Nat.card_pos
    set A := Nat.card d.Group
    set P := piCount d.Group (piOf c0)
    set e := eAut d.val
    have h5 : M.index * (P + 1) ≤ A := (Nat.mul_le_mul_left _ h3).trans h1
    have he : 0 < e := by
      obtain ⟨dv, hv⟩ := d
      cases dv <;> norm_num [e, eAut]
    have h6 : A * (M.index * (c0 - 1)) < A * (c0 * e) := by
      calc A * (M.index * (c0 - 1)) = M.index * (A * (c0 - 1)) := by ring
        _ ≤ M.index * (c0 * e * P) := Nat.mul_le_mul_left _ h2
        _ < M.index * (c0 * e * P) + c0 * e * M.index := Nat.lt_add_of_pos_right
            (Nat.mul_pos (Nat.mul_pos (by omega) he) (Nat.pos_of_ne_zero index_ne_zero_of_finite))
        _ = c0 * e * (M.index * (P + 1)) := by ring
        _ ≤ c0 * e * A := Nat.mul_le_mul_left _ h5
        _ = _ := by ring
    have h7 := Nat.lt_of_mul_lt_mul_left h6
    by_contra h8
    have h9 : (e + 1) * (c0 - 1) ≤ M.index * (c0 - 1) := Nat.mul_le_mul_right _ (by omega)
    obtain ⟨x, hx⟩ : ∃ x, c0 = x + 1 := ⟨c0 - 1, by omega⟩
    rw [hx, Nat.add_sub_cancel] at h7 h9
    have h10 : (e + 1) * x = x * e + x := by ring
    have h11 : (x + 1) * e = x * e + e := by ring
    omega
  · obtain ⟨M', hK'⟩ := key c hc
    rw [(kegel_almost hK').2]
    obtain ⟨_, -, -, -, -, -, h1, -⟩ := hK'
    refine h1.trans (dvd_of_eq (Nat.card_congr ?_))
    exact ((QuotientGroup.quotientMulEquivOfEq (by simp)).trans QuotientGroup.quotientBot).toEquiv

/-- An element of order `3 s` in `A_n`. -/
theorem alt_three {n s : ℕ} (hs : s.Prime) (h5 : 5 ≤ s) (hn : s + 3 ≤ n) :
    ∃ g : alternatingGroup (Fin n), orderOf g = 3 * s := by
  obtain ⟨g, hg⟩ := (Equiv.Perm.exists_with_cycleType_iff (α := Fin n) (m := {3, s})).2 (by
    constructor
    · simp; omega
    · intro a ha
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
      omega)
  have hodd : s % 2 = 1 := hs.eq_two_or_odd.resolve_left (by omega)
  have hsg : g ∈ alternatingGroup (Fin n) := by
    rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_of_cycleType, hg]
    simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton, Multiset.card_cons,
      Multiset.card_singleton]
    exact Even.neg_one_pow (Nat.even_iff.2 (by omega))
  refine ⟨⟨g, hsg⟩, ?_⟩
  rw [Subgroup.orderOf_mk, ← Equiv.Perm.lcm_cycleType, hg]
  simp only [Multiset.insert_eq_cons, Multiset.lcm_cons, Multiset.lcm_singleton, normalize_eq]
  exact Nat.Coprime.lcm_eq_mul ((Nat.coprime_primes Nat.prime_three hs).2 (by omega))

theorem theorem_E : Theorem_E := by
  intro hC hO hS hOut hT hGK hQ hL hU hTC hTP hTO hCC hTT d hd G _ hG
  have hNS := nonabSimple_lie hO hS d
  haveI := hNS.1
  haveI := InCl.finite hG
  obtain ⟨hAS, hidx, hcd⟩ := e_8 hO hS hQ hL hU hTC hTP hTO hCC hTT hT hGK d hd G hG
  obtain ⟨hTs, k, hk, hkd⟩ := index_gen hAS
  have hcG : Nat.card G = lieOrder d.val := by rw [hG.1, hO d]
  have hS0 := TD.order_pos d.val (e_standard hd).1
  have hk0 : k ≠ 0 := by rintro rfl; rw [mul_zero] at hk; rw [hk] at hcG; omega
  have hke : k ≤ eAut d.val := by
    refine le_trans (le_of_eq ?_) hidx
    have := (Subgroup.socle G).card_mul_index
    rw [hk] at this
    exact (Nat.eq_of_mul_eq_mul_left Nat.card_pos this).symm
  haveI := hTs.1
  haveI := hTs.2.1
  rcases hC (Subgroup.socle G) with ⟨h', -⟩ | ⟨n, hn, ⟨e⟩⟩ | ⟨d', ⟨e⟩⟩ | ⟨s, hs⟩
  · obtain ⟨a, b, hab⟩ := hTs.2.2
    exact absurd ((IsCyclic.commGroup (α := Subgroup.socle G)).mul_comm a b) hab
  · exfalso
    have hcA : Nat.card (Subgroup.socle G) = n.factorial / 2 := by
      rw [Nat.card_congr e.toEquiv, card_Alt n (by omega)]
    have h1 := e_51 d.val hd n hn fun c hc ↦ ⟨hcA ▸ hcd c hc, fun s hs hsc ↦ ?_⟩
    · rw [← hcG, hk, hcA] at h1
      have := Nat.le_mul_of_pos_right (n.factorial / 2) (Nat.pos_of_ne_zero hk0)
      omega
    · by_contra h2
      obtain ⟨n1, -, -, -, -⟩ := (e_1_num d.val hd).2.2 c hc
      have hsn : ∀ r : ℕ, r.Prime → r ∣ 6 → ¬ r ∣ c := fun r hr h h' ↦ hr.one_lt.not_ge
        (Nat.le_of_dvd one_pos (n1 ▸ Nat.dvd_gcd h' (h.mul_right _)))
      have s2 : s ≠ 2 := by rintro rfl; exact hsn 2 Nat.prime_two (by norm_num) hsc
      have s3 : s ≠ 3 := by rintro rfl; exact hsn 3 Nat.prime_three (by norm_num) hsc
      have s4 : s ≠ 4 := by rintro rfl; exact absurd hs (by norm_num)
      have := hs.two_le
      obtain ⟨g, hg⟩ := alt_three (n := n) hs (by omega) (by omega)
      have hiso := (TD.t1_4_isolated d.Group G hG _
        (e_hall hO hS hQ hL hU hTC hTP hTO hCC hTT hd hc).2.2.2.2).1
      have hog : orderOf ((e.symm g : Subgroup.socle G) : G) = 3 * s := by
        rw [Subgroup.orderOf_coe, ← hg]; exact e.symm.orderOf_eq g
      exact hsn 3 Nat.prime_three (by norm_num) (hiso _ ⟨s, hsc, hs, hog ▸ dvd_mul_left _ _⟩ 3
        Nat.prime_three (hog ▸ dvd_mul_right _ _))
  · rw [index_Inn_congr e, out_index hOut d'] at hkd
    have hcT : Nat.card (Subgroup.socle G) = lieOrder d'.val := by
      rw [Nat.card_congr e.toEquiv, hO d']
    have h1 : lieOrder d.val = lieOrder d'.val * k := by rw [← hcG, hk, hcT]
    by_cases hch : d'.val.characteristic = d.val.characteristic
    · have h2 := e_54 d.val d'.val hd d'.2.1 hch k hkd hke h1
      exact simple_of_card hAS (by rw [hk, h2, mul_one])
    · exact absurd h1 (e_53 d.val d'.val hd d'.2.1 hch k hkd)
  · rw [hs.2.1] at hkd
    exact absurd (by rw [← hcG, hk, hs.1]) ((e_52 d.val hd).1 s k hkd)

theorem e_Fam : E_Fam := by
  intro a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 d hd
  refine theorem_E a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 d ?_
  obtain ⟨d, hv⟩ := d
  have hr := (LieTypeIndex.inStandardRange_iff _).1 hv.1
  cases d <;> simp only [part, InE] at hd ⊢ <;> (try split_ifs at hd) <;>
    first | exact absurd hd (by decide) | assumption

end Kourovka.Blueprint.TG
