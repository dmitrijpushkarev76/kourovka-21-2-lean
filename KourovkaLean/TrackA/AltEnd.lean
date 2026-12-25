import KourovkaLean.TrackA.AltTen

/-!
# Vol. II, Part II, section II.5: 5.0, `|H|`, and 5.2
-/

namespace Kourovka.Blueprint

open Allowed Subgroup TauCeti Equiv.Perm

/-- `C(A_m) = 1` in `S_m`, `m ≥ 4`. -/
theorem centralizer_alternatingGroup {m : ℕ} (hm : 4 ≤ m) :
    centralizer (alternatingGroup (Fin m) : Set (Equiv.Perm (Fin m))) = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro σ hσ
  by_contra h1
  obtain ⟨a, ha⟩ : ∃ a, σ a ≠ a := by
    by_contra h
    push_neg at h
    exact h1 (Equiv.ext h)
  have hc : 1 < (({a, σ a} : Finset (Fin m))ᶜ).card := by
    have h2 : ({a, σ a} : Finset (Fin m)).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_compl, Fintype.card_fin]; omega
  obtain ⟨c, hc, d, hd, hcd⟩ := Finset.one_lt_card.1 hc
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hc hd
  set τ : Equiv.Perm (Fin m) := Equiv.swap (σ a) c * Equiv.swap (σ a) d with hτ
  have hτA : τ ∈ alternatingGroup (Fin m) := by
    rw [Equiv.Perm.mem_alternatingGroup, hτ, Equiv.Perm.sign_mul, sign_swap (Ne.symm hc.2),
      sign_swap (Ne.symm hd.2)]
    rfl
  have h2 := congrArg (fun f : Equiv.Perm (Fin m) ↦ f a) (mem_centralizer_iff.1 hσ τ hτA)
  have h3 : τ a = a := by
    rw [hτ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (Ne.symm ha) (Ne.symm hd.1),
      Equiv.swap_apply_of_ne_of_ne (Ne.symm ha) (Ne.symm hc.1)]
  have h4 : τ (σ a) = d := by
    rw [hτ, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hd.2 (Ne.symm hcd)]
  simp only [Equiv.Perm.mul_apply, h3, h4] at h2
  exact hd.2 h2

theorem alt_5_0 : Alt_5_0 := by
  intro hOu m hm hm6 X _ _ T hTn ⟨e⟩
  haveI := hTn
  haveI : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 (by omega)
  let c : Equiv.Perm (Fin m) →* MulAut (Alt m) := MulAut.conjNormal (H := alternatingGroup (Fin m))
  have hci : Function.Injective c := by
    rw [← MonoidHom.ker_eq_bot_iff]
    exact (ker_conjNormal (alternatingGroup (Fin m))).trans
      (centralizer_alternatingGroup (by omega))
  haveI := finite_mulAut (U := Alt m)
  have hInn : Nat.card (Inn (Alt m)) = Nat.card (Alt m) := by
    refine (Nat.card_congr (MonoidHom.ofInjective
      (f := (MulAut.conj : Alt m →* MulAut (Alt m))) ?_).toEquiv).symm
    intro a b hab
    refine Subtype.ext (hci ?_)
    refine MulEquiv.ext fun v ↦ Subtype.ext ?_
    have h2 := congrArg (fun f : MulAut (Alt m) ↦ ((f v : Alt m) : Equiv.Perm (Fin m))) hab
    change ((MulAut.conjNormal (H := alternatingGroup (Fin m)) (a : Equiv.Perm (Fin m)) v : Alt m) :
      Equiv.Perm (Fin m)) = (MulAut.conjNormal (H := alternatingGroup (Fin m)) _ v : Alt m)
    rw [MulAut.conjNormal_apply, MulAut.conjNormal_apply]
    simpa using h2
  have hcard : Nat.card (Equiv.Perm (Fin m)) = Nat.card (MulAut (Alt m)) := by
    rw [← (Inn (Alt m)).card_mul_index, hInn, hOu.2 m hm, if_neg hm6, mul_comm]
    exact two_mul_nat_card_alternatingGroup.symm
  have hcb : Function.Bijective c := (Nat.bijective_iff_injective_and_card c).2 ⟨hci, hcard⟩
  let ce := MulEquiv.ofBijective c hcb
  let φ : X →* Equiv.Perm (Fin m) := ce.symm.toMonoidHom.comp
    ((MulAut.congr e).toMonoidHom.comp (MulAut.conjNormal (H := T)))
  have hφ : ∀ x, ce (φ x) = MulAut.congr e (MulAut.conjNormal (H := T) x) := fun x ↦
    ce.apply_symm_apply _
  have hT : ∀ t : T, φ t = (e t : Equiv.Perm (Fin m)) := by
    intro t
    apply hci
    change ce (φ t) = _
    rw [hφ]
    refine MulEquiv.ext fun v ↦ Subtype.ext ?_
    have h1 : MulAut.conjNormal (H := T) (t : X) (e.symm v) = t * e.symm v * t⁻¹ :=
      Subtype.ext (by simp)
    have h2 : MulAut.congr e (MulAut.conjNormal (H := T) (t : X)) v =
        e (MulAut.conjNormal (H := T) (t : X) (e.symm v)) := rfl
    rw [h2, h1]
    simp [c]
  refine ⟨φ, ?_, ?_⟩
  · rw [← ker_conjNormal T]
    ext x
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
    constructor
    · intro h
      have h1 := hφ x
      rw [h, map_one] at h1
      exact (map_eq_one_iff _ (MulAut.congr e).injective).1 h1.symm
    · intro h
      have h1 := hφ x
      rw [h, map_one] at h1
      exact (map_eq_one_iff _ ce.injective).1 h1
  · ext σ
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hT ⟨x, hx⟩]
      exact (e ⟨x, hx⟩).2
    · intro hσ
      exact ⟨e.symm ⟨σ, hσ⟩, (e.symm ⟨σ, hσ⟩).2, by rw [hT]; simp⟩

theorem alt_5_H : Alt_5_H := by
  intro n m p hn hp hpm hmn G _ _ hG φ hφ
  haveI : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 (by
    have := mem_PSet.1 hp; omega)
  have h1 := relIndex_mul_index hφ
  rw [alternatingGroup.index_eq_two] at h1
  have h2 := φ.ker.card_mul_index
  rw [index_ker, hG] at h2
  have h3 := φ.range.card_mul_index
  rw [Nat.card_perm, Nat.card_fin] at h3
  set δ := (alternatingGroup (Fin m)).relIndex φ.range with hδ
  have h4 : 2 * (n.factorial / 2) = n.factorial :=
    Nat.mul_div_cancel' (Nat.dvd_factorial (by norm_num) (by omega))
  have h5 : Nat.card φ.ker * (δ * m.factorial) = n.factorial := by
    calc Nat.card φ.ker * (δ * m.factorial)
        = (δ * φ.range.index) * (Nat.card φ.ker * Nat.card φ.range) := by rw [← h3]; ring
      _ = n.factorial := by rw [h1, h2, h4]
  refine ⟨δ, (Nat.dvd_prime Nat.prime_two).1 (Dvd.intro _ h1), rfl, h5, fun h ↦ ?_⟩
  refine PSet.sq_not_dvd (by omega) hp ?_
  rw [← h5, pow_two]
  exact mul_dvd_mul h ((Nat.dvd_factorial (mem_PSet.1 hp).1.pos hpm).mul_left _)

/-- `n!/(n-p)! ≤ m!/(m-p)!` forces `n ≤ m`. -/
theorem le_of_choose_le {n m p : ℕ} (hp : 0 < p) (hpm : p ≤ m) (h : n.choose p ≤ m.choose p) :
    n ≤ m := by
  by_contra hlt
  have h1 : (m + 1).choose p ≤ n.choose p := Nat.choose_le_choose p (by omega)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [Nat.choose_succ_succ'] at h1
  have h2 := Nat.choose_pos (show k ≤ m by omega)
  rw [Nat.succ_eq_add_one] at h h1
  omega

theorem alt_5_2 : Alt_5_2 := by
  intro n m p hn hp hpm hmn G _ hG φ hφ hc
  haveI := InCl.finite hG
  obtain ⟨p1, p2, p3⟩ := mem_PSet.1 hp
  have hcG : Nat.card G = n.factorial / 2 := by rw [hG.1, card_Alt n (by omega)]
  obtain ⟨δ, hδ, hδ', hK, hpK⟩ := alt_5_H n m p hn hp hpm hmn G hcG φ hφ
  have hpm' : p ∈ PSet m := mem_PSet.2 ⟨p1, hpm, by omega⟩
  have hodd : Odd p := p1.odd_of_ne_two (by omega)
  have hker : ∀ h ∈ φ.ker, h ^ p = 1 → h = 1 := by
    intro h hh h1
    by_contra hne
    apply hpK
    haveI : Fact p.Prime := ⟨p1⟩
    have h2 : orderOf h = p := orderOf_eq_prime h1 hne
    rw [← h2, ← Subgroup.orderOf_mk h hh]
    exact orderOf_dvd_natCard _
  have hord : ∀ x : G, orderOf x = p → orderOf (φ x) = p ∧ φ x ∈ alternatingGroup (Fin m) := by
    intro x hx
    have h1 : φ x ^ p = 1 := by rw [← map_pow, ← hx, pow_orderOf_eq_one, map_one]
    refine ⟨orderOf_eq_prime h1 (hp := ⟨p1⟩) fun h ↦ ?_, ?_⟩
    · have h2 := hker x (MonoidHom.mem_ker.2 h) (hx ▸ pow_orderOf_eq_one x)
      rw [h2, orderOf_one] at hx
      exact p1.ne_one hx.symm
    · rw [Equiv.Perm.mem_alternatingGroup]
      have h2 : sign (φ x) ^ p = 1 := by rw [← map_pow, h1, map_one]
      obtain ⟨k, hk⟩ := hodd
      rwa [hk, pow_succ, pow_mul, Int.units_sq, one_pow, one_mul] at h2
  let f : {x : G // orderOf x = p} → {s : Alt m // orderOf s = p} := fun x ↦
    ⟨⟨φ x, (hord x x.2).2⟩, by rw [Subgroup.orderOf_mk]; exact (hord x x.2).1⟩
  have hf : Function.Injective f := by
    intro x y hxy
    have h1 : φ x = φ y := congrArg (fun s ↦ ((s.1 : Alt m) : Equiv.Perm (Fin m))) hxy
    have h2 : (x : G)⁻¹ * y ∈ φ.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, h1, inv_mul_cancel]
    have h3 : Commute (x : G) ((x : G)⁻¹ * y) := (hc x x.2 _ h2).symm
    have h4 : (x : G) * ((x : G)⁻¹ * y) = y := by group
    have h5 : ((x : G)⁻¹ * y) ^ p = 1 := by
      have h6 := h3.mul_pow p
      rw [h4] at h6
      have hx : (x : G) ^ p = 1 := orderOf_dvd_iff_pow_eq_one.1 x.2.dvd
      have hy : (y : G) ^ p = 1 := orderOf_dvd_iff_pow_eq_one.1 y.2.dvd
      rw [hx, hy, one_mul] at h6
      exact h6.symm
    have h6 := hker _ h2 h5
    exact Subtype.ext (inv_mul_eq_one.1 h6)
  have h1 : Nat.card {s : Alt n // orderOf s = p} ≤ Nat.card {s : Alt m // orderOf s = p} :=
    (card_le_of_order hG p1).trans (Nat.card_le_card_of_injective f hf)
  have key : ∀ k : ℕ, 5 ≤ k → p ∈ PSet k →
      Nat.card {s : Alt k // orderOf s = p} * p = k.choose p * p.factorial := by
    intro k hk hpk
    have h2 := card_order_Alt hk hpk
    rw [← Nat.choose_mul_factorial_mul_factorial (mem_PSet.1 hpk).2.1, ← mul_assoc] at h2
    exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _) h2
  have hnm : n ≤ m := by
    refine le_of_choose_le p1.pos hpm (Nat.le_of_mul_le_mul_right ?_ (Nat.factorial_pos p))
    rw [← key n (by omega) hp, ← key m (by omega) hpm']
    exact Nat.mul_le_mul_right _ h1
  obtain rfl : m = n := le_antisymm hmn hnm
  have h2 : Nat.card φ.ker * δ = 1 := by
    rw [← mul_assoc] at hK
    exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos m) (by rw [hK, one_mul])
  have hK1 : φ.ker = ⊥ := Subgroup.card_eq_one.1 (Nat.eq_one_of_mul_eq_one_right h2)
  have hδ1 : δ = 1 := Nat.eq_one_of_mul_eq_one_left h2
  rw [hδ1] at hδ'
  have hr : φ.range = alternatingGroup (Fin m) := le_antisymm (relIndex_eq_one.1 hδ') hφ
  exact ⟨rfl, hK1, ⟨(MonoidHom.ofInjective ((MonoidHom.ker_eq_bot_iff φ).1 hK1)).trans
    (MulEquiv.subgroupCongr hr)⟩⟩

end Kourovka.Blueprint
