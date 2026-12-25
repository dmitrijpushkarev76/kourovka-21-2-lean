import KourovkaLean.Blueprint.R1
import KourovkaLean.Blueprint.Basic
import KourovkaLean.Lib.Cyclic

/-!
# Vol. II, Part I, section I.1: Lemmas I.1 and I.2
-/

namespace Kourovka.Blueprint

open Allowed TauCeti

theorem lemma_I1 : Lemma_I1 := by
  intro S G _ _ ⟨hfin, hsim, a, b, hab⟩ hG
  haveI := InCl.finite hG
  obtain ⟨hc, f, hf⟩ := hG
  have hb : ∀ s : Set ℕ, Nat.card {y : S // IsPiElt s y} ≤ Nat.card {x : G // IsPiElt s x} := by
    intro s
    refine Nat.card_le_card_of_injective
      (fun y ↦ ⟨f.symm y.1, fun r hr hd ↦ y.2 r hr (hd.trans (by simpa using hf (f.symm y.1)))⟩) ?_
    intro y y' h
    exact Subtype.ext (f.symm.injective (congrArg Subtype.val h))
  refine ⟨fun x ↦ ⟨f x, hf x⟩, hb, ?_, ?_⟩
  · intro r R hr hR
    haveI : Fact r.Prime := ⟨hr⟩
    by_contra hne
    haveI := hR
    -- elements of `R` are the `r`-elements of `G`
    have h1 : ∀ x : G, IsPiElt {r} x → x ∈ R := by
      intro x hx
      have hp : IsPGroup r (Subgroup.zpowers x) := by
        rw [IsPGroup.iff_card, Nat.card_zpowers]
        exact ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (orderOf_pos x).ne' (fun hd hdd ↦ hx _ hd hdd)⟩
      obtain ⟨Q, hQ⟩ := hp.exists_le_sylow
      have : Subsingleton (Sylow r G) := (Sylow.unique_of_normal R hR).instSubsingleton
      rw [← Subsingleton.elim Q R]
      exact hQ (Subgroup.mem_zpowers x)
    have h2 : Nat.card {x : G // IsPiElt {r} x} ≤ Nat.card R :=
      Nat.card_le_card_of_injective (fun x ↦ (⟨x.1, h1 x.1 x.2⟩ : R))
        (fun x y h ↦ by { have e : x.1 = y.1 := congrArg (fun a ↦ a.1) h; exact Subtype.ext e })
    obtain ⟨P⟩ : Nonempty (Sylow r S) := inferInstance
    have h3 : Nat.card P = Nat.card R := by
      rw [Sylow.card_eq_multiplicity, Sylow.card_eq_multiplicity, hc]
    have h4 : ∀ (Q : Sylow r S), ∀ y ∈ Q, IsPiElt {r} y := by
      intro Q y hy l hl hd
      obtain ⟨k, hk⟩ := Q.isPGroup' ⟨y, hy⟩
      have : orderOf y ∣ r ^ k := orderOf_dvd_of_pow_eq_one (by simpa [Subtype.ext_iff] using hk)
      exact (Nat.prime_dvd_prime_iff_eq hl hr).1 (hl.dvd_of_dvd_pow (hd.trans this))
    have h5 : ∀ y : S, IsPiElt {r} y → y ∈ P := by
      intro y hy
      by_contra hyP
      have : Nat.card (Option P) ≤ Nat.card {y : S // IsPiElt {r} y} := by
        refine Nat.card_le_card_of_injective
          (fun o ↦ o.elim ⟨y, hy⟩ (fun z ↦ ⟨z.1, h4 P z.1 z.2⟩)) ?_
        rintro (_ | z) (_ | w) h
        · rfl
        · have e : y = w := congrArg Subtype.val h
          exact absurd (by rw [e]; exact w.2) hyP
        · have e : (z : S) = y := congrArg Subtype.val h
          exact absurd (by rw [← e]; exact z.2) hyP
        · have e : (z : S) = w := congrArg (fun a ↦ a.1) h
          exact congrArg some (Subtype.ext e)
      have h6 := this.trans ((hb {r}).trans h2)
      rw [Finite.card_option] at h6
      omega
    have hPn : (P : Subgroup S).Normal := by
      constructor
      intro n hn g
      apply h5
      intro l hl hd
      have : orderOf (g * n * g⁻¹) = orderOf n := by
        simpa using (MulAut.conj g).orderOf_eq n
      exact h4 P n hn l hl (this ▸ hd)
    rcases hPn.eq_bot_or_eq_top with h | h
    · apply hne
      rw [← Subgroup.card_eq_one, ← h3]
      exact Subgroup.card_eq_one.2 h
    · have hPS : IsPGroup r S := by
        intro s
        obtain ⟨k, hk⟩ := P.isPGroup' ⟨s, by change s ∈ (P : Subgroup S); rw [h]; trivial⟩
        exact ⟨k, by simpa [Subtype.ext_iff] using hk⟩
      haveI := hsim.toNontrivial
      have hz := hPS.center_nontrivial
      have := (inferInstance : (Subgroup.center S).Normal).eq_bot_or_eq_top.resolve_left
        ((Subgroup.nontrivial_iff_ne_bot _).1 hz)
      exact hab (Subgroup.mem_center_iff.1 (this ▸ Subgroup.mem_top b) a)
  · intro r M hr hM hi
    haveI := hM
    have h1 : ∀ x : G, IsPiElt {l | l ≠ r} x → x ∈ M := by
      intro x hx
      have h2 : orderOf (QuotientGroup.mk (s := M) x) ∣ r := by
        rw [← hi, Subgroup.index]; exact orderOf_dvd_natCard _
      rcases (Nat.dvd_prime hr).1 h2 with h3 | h3
      · exact (QuotientGroup.eq_one_iff x).1 (orderOf_eq_one_iff.1 h3)
      · refine absurd rfl (hx r hr ?_)
        rw [← h3]; exact orderOf_map_dvd (QuotientGroup.mk' M) x
    have h3 : Nat.card {x : G // IsPiElt {l | l ≠ r} x} ≤ Nat.card M :=
      Nat.card_le_card_of_injective (fun x ↦ (⟨x.1, h1 x.1 x.2⟩ : M))
        (fun x y h ↦ by { have e : x.1 = y.1 := congrArg (fun a ↦ a.1) h; exact Subtype.ext e })
    have h4 : Nat.card {y : S // (orderOf y).Coprime r} ≤ Nat.card {y : S // IsPiElt {l | l ≠ r} y} :=
      Nat.card_le_card_of_injective (fun x ↦ ⟨x.1, fun l hl hd e ↦ by
          have hco := x.2
          have e' : l = r := e
          subst e'
          exact hl.one_lt.ne' (Nat.dvd_one.1 (hco ▸ Nat.dvd_gcd hd dvd_rfl))⟩)
        (fun x y h ↦ by { have e : x.1 = y.1 := congrArg (fun a ↦ a.1) h; exact Subtype.ext e })
    have h5 : Nat.card S / r = Nat.card M := by
      rw [← hc, ← M.card_mul_index, hi, Nat.mul_div_cancel _ hr.pos]
    rw [h5]
    exact h4.trans ((hb _).trans h3)

theorem lemma_I2 : Lemma_I2 := by
  intro E V _ _ _ _ p r a hp hr hrp hE hexp hV
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Finite E := Nat.finite_of_card_ne_zero (by rw [hE]; exact pow_ne_zero 2 hp.ne_zero)
  by_contra hcon
  push_neg at hcon
  have hcomm : ∀ x y : E, x * y = y * x := (IsPGroup.commGroupOfCardEqPrimeSq hE).mul_comm
  haveI : Nontrivial E := Finite.one_lt_card_iff_nontrivial.1
    (by rw [hE]; nlinarith [hp.two_le])
  obtain ⟨x, hx⟩ := exists_ne (1 : E)
  have hox : orderOf x = p := orderOf_eq_prime (hexp x) hx
  have : ∃ y : E, y ∉ Subgroup.zpowers x := by
    by_contra h
    push_neg at h
    have h1 : Subgroup.zpowers x = ⊤ := top_le_iff.1 fun y _ ↦ h y
    have h2 := Nat.card_zpowers x
    rw [h1, Subgroup.card_top, hE, hox] at h2
    nlinarith [hp.two_le]
  obtain ⟨y, hy⟩ := this
  have hfix : ∀ e : E, e ≠ 1 → ∀ v, a e v = v → v = 1 := by
    intro e he v hv
    by_contra h
    exact hcon e he v h hv
  obtain ⟨v, hv⟩ := exists_ne (1 : V)
  have key := rank_two_sum a hp.pos (hexp x) (hexp y) (hcomm x y)
    (fun j h0 h1 ↦ hfix _ (fun h ↦ by
      have := orderOf_dvd_of_pow_eq_one h
      rw [hox] at this; exact absurd (Nat.le_of_dvd h0 this) (by omega)))
    (fun t ↦ hfix _ (fun h ↦ hy (by
      rw [← inv_eq_of_mul_eq_one_right h]
      exact inv_mem (pow_mem (Subgroup.mem_zpowers x) t)))) v
  have h1 := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one key) (orderOf_dvd_of_pow_eq_one (hV v))
  rw [(Nat.coprime_primes hp hr).2 hrp.symm, Nat.dvd_one, orderOf_eq_one_iff] at h1
  exact hv h1

end Kourovka.Blueprint
