import KourovkaLean.TrackD.ASp
import KourovkaLean.TrackD.ATorus
import KourovkaLean.TrackD.ACount
import KourovkaLean.TrackD.PSLGrp

/-!
# TEXT A, 1.5: `A_15`
-/

namespace Kourovka.Blueprint.TD

open Allowed Subgroup

section
variable {F : Type} [Field F] [Finite F]

theorem center_sq {z : Sp4 F} (hz : z ∈ center (Sp4 F)) : z ^ 2 = 1 := by
  refine Subtype.ext ?_
  change ((z : M4 F)) ^ 2 = 1
  rcases (mem_center_sp z).1 hz with h | h <;> rw [h] <;> simp

theorem center_odd {z : Sp4 F} (hz : z ∈ center (Sp4 F)) {n : ℕ} (hn : n % 2 = 1) (h : z ^ n = 1) :
    z = 1 := by
  have h1 := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one (center_sq hz)) (orderOf_dvd_of_pow_eq_one h)
  have h2 : Nat.gcd 2 n = 1 := 
    Nat.coprime_two_left.2 (Nat.odd_iff.2 hn)
  rw [h2, Nat.dvd_one, orderOf_eq_one_iff] at h1
  exact h1

theorem lift_uniq {y y' : Sp4 F} {n : ℕ} (hn : n % 2 = 1) (h : y ^ n = 1) (h' : y' ^ n = 1)
    (he : (QuotientGroup.mk y : PSp4 F) = QuotientGroup.mk y') : y = y' := by
  have hz : y⁻¹ * y' ∈ center (Sp4 F) := QuotientGroup.eq.1 he
  have h1 : y' = y * (y⁻¹ * y') := by group
  have h2 : (y⁻¹ * y') ^ n = 1 := by
    have h3 : (y * (y⁻¹ * y')) ^ n = y ^ n * (y⁻¹ * y') ^ n :=
      (show Commute y (y⁻¹ * y') from mem_center_iff.1 hz y).mul_pow n
    rw [← h1, h, h', one_mul] at h3
    exact h3.symm
  rw [center_odd hz hn h2, mul_one] at h1
  exact h1.symm

theorem lift_sp {x : PSp4 F} {t : ℕ} (ht : t.Prime) (ht2 : t % 2 = 1) (hx : orderOf x = t) :
    ∃ y : Sp4 F, QuotientGroup.mk y = x ∧ y ^ t = 1 ∧ y ≠ 1 := by
  obtain ⟨y, i, hy, hyi⟩ := lift_pow (QuotientGroup.mk' (center (Sp4 F))) ht
    (QuotientGroup.mk'_surjective _) (x := x) (k := 1) (by rw [pow_one, ← hx, pow_orderOf_eq_one])
  refine ⟨y, hy, ?_, ?_⟩
  · have hz : y ^ t ∈ center (Sp4 F) := by
      refine (QuotientGroup.eq_one_iff _).1 ?_
      rw [QuotientGroup.mk_pow, show (QuotientGroup.mk y : PSp4 F) = x from hy, ← hx,
        pow_orderOf_eq_one]
    refine center_odd hz (n := t ^ i) ?_ (by rw [← pow_mul, mul_comm, pow_mul, hyi, one_pow])
    rw [Nat.pow_mod, ht2]; simp
  · rintro rfl
    have : x = 1 := by rw [← hy]; exact map_one _
    rw [this, orderOf_one] at hx
    exact ht.ne_one hx.symm

theorem sp_coe_pow (y : Sp4 F) (n : ℕ) : ((y ^ n : Sp4 F) : M4 F) = (y : M4 F) ^ n := rfl

/-- The torus: `C_S(x)` is cyclic of order `c`, and `|N(C) : C| ≤ 4`. -/
theorem psp_tor (ho : Odd (Nat.card F)) {t : ℕ} (ht : t ∈ aPi (Nat.card F)) {x : PSp4 F}
    (hx : orderOf x = t) : IsCyclic (centralizer {x}) ∧
      Nat.card (centralizer {x}) = aC (Nat.card F) ∧
      ∃ w ≤ 4, Nat.card (normalizer (centralizer {x} : Set (PSp4 F))) = w * aC (Nat.card F) := by
  classical
  obtain ⟨htp, htc⟩ := ht
  set q := Nat.card F with hq
  have h3 := three_le ho
  have ho' := Nat.odd_iff.1 ho
  obtain ⟨c1, c2, c3, c4, -⟩ := a_15_num q ho h3
  have hF := (c4 t htp).1 htc
  have hc2 := aC_two ho'
  have ht2 : t % 2 = 1 := by
    rcases htp.eq_two_or_odd with h | h
    · rw [h] at htc
      rw [Nat.odd_iff] at c1; omega
    · exact h
  obtain ⟨y, hy, hyt, hy1⟩ := lift_sp htp ht2 hx
  set M : M4 F := (y : M4 F) with hM
  have hMt : M ^ t = 1 := by rw [hM, ← sp_coe_pow, hyt]; rfl
  have hM1 : M ≠ 1 := fun h ↦ hy1 (Subtype.ext h)
  haveI : Fact (Irreducible M.charpoly) :=
    ⟨irr4_of_order (i := 1) htp hF (by rw [pow_one]; exact hMt) hM1⟩
  have hMJ : M.transpose * Matrix.J (Fin 2) F * M = Matrix.J (Fin 2) F := SymplecticGroup.mem_iff'.1 y.2
  have hMq : M ^ (q ^ 2 + 1) = 1 := by
    obtain ⟨m, hm⟩ := (htc.mul_left 2).trans hc2.dvd
    rw [hm, pow_mul, hMt, one_pow]
  -- the group `C₀`
  let U := (powMonoidHom (q ^ 2 + 1) : (E4 M)ˣ →* (E4 M)ˣ).ker
  have hU : ∀ u : U, ((u : (E4 M)ˣ) : E4 M) ^ (q ^ 2 + 1) = 1 := fun u ↦ by
    have := congrArg Units.val (MonoidHom.mem_ker.1 u.2)
    simpa using this
  have hUc : Nat.card U = q ^ 2 + 1 := by
    rw [IsCyclic.card_powMonoidHom_ker, Nat.card_units, card_E4, ← hq]
    refine Nat.gcd_eq_right ⟨q ^ 2 - 1, ?_⟩
    rw [show q ^ 4 = (q ^ 2) ^ 2 by ring]
    simpa using Nat.sq_sub_sq (q ^ 2) 1
  let θ : U →* Sp4 F :=
    { toFun := fun u ↦ ⟨Ph M ((u : (E4 M)ˣ) : E4 M), (Ph_mem_iff M hMJ hMq _).2 (hU u)⟩
      map_one' := Subtype.ext (map_one (Ph M))
      map_mul' := fun a b ↦ Subtype.ext (map_mul (Ph M) _ _) }
  let ψ : U →* PSp4 F := (QuotientGroup.mk' (center (Sp4 F))).comp θ
  -- elements commuting with `x`
  have comm_lift : ∀ g : Sp4 F, (QuotientGroup.mk g : PSp4 F) * x = x * QuotientGroup.mk g →
      Commute g y := by
    intro g hg
    have h1 : g * y * g⁻¹ = y := by
      refine lift_uniq ht2 ?_ hyt ?_
      · rw [conj_pow, hyt]; group
      · rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hy, hg, mul_inv_cancel_right]
    exact mul_inv_eq_iff_eq_mul.1 h1
  have hrange : ψ.range = centralizer {x} := by
    ext s
    rw [mem_centralizer_singleton_iff]
    constructor
    · rintro ⟨u, rfl⟩
      have h1 : Commute (θ u) y := Subtype.ext (by
        change Ph M ((u : (E4 M)ˣ) : E4 M) * M = M * Ph M ((u : (E4 M)ˣ) : E4 M)
        have := Ph_commute M (Commute.refl M) ((u : (E4 M)ˣ) : E4 M)
        exact this.symm.eq)
      change (QuotientGroup.mk (θ u) : PSp4 F) * x = x * QuotientGroup.mk (θ u)
      rw [← hy, ← QuotientGroup.mk_mul, h1.eq, QuotientGroup.mk_mul]
    · intro hs
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective s
      have h1 := comm_lift g hs
      obtain ⟨e, he⟩ := Ph_surj M (N := (g : M4 F)) (by
        have := congrArg Subtype.val h1.eq
        exact this)
      have h2 : e ^ (q ^ 2 + 1) = 1 := (Ph_mem_iff M hMJ hMq e).1 (he ▸ g.2)
      refine ⟨⟨Units.ofPowEqOne e _ h2 (by omega), ?_⟩, ?_⟩
      · rw [MonoidHom.mem_ker, powMonoidHom_apply]
        exact Units.ext (by push_cast; simpa using h2)
      · change (QuotientGroup.mk _ : PSp4 F) = QuotientGroup.mk g
        congr 1
        exact Subtype.ext he
  have hcy : IsCyclic (centralizer {x}) := by
    rw [← hrange]; exact isCyclic_of_surjective ψ.rangeRestrict ψ.rangeRestrict_surjective
  have hker : Nat.card ψ.ker = 2 := by
    have hneg : ∀ e : E4 M, Ph M e = -1 ↔ e = -1 := fun e ↦ by
      rw [← (Ph_injective M).eq_iff, map_neg, map_one]
    have hm1 : (-1 : (E4 M)ˣ) ∈ U := by
      rw [MonoidHom.mem_ker, powMonoidHom_apply]
      exact Even.neg_one_pow (Nat.even_iff.2 (by omega))
    have hne : (1 : U) ≠ ⟨-1, hm1⟩ := by
      intro h
      have h1 : (1 : E4 M) = -1 := congrArg (fun u : U ↦ ((u : (E4 M)ˣ) : E4 M)) h
      have h2 := congrArg (Ph M) h1
      rw [map_neg, map_one] at h2
      have h3 := congrFun (congrFun h2 (.inl 0)) (.inl 0)
      rw [Matrix.neg_apply, Matrix.one_apply_eq] at h3
      exact two_ne ho (by linear_combination h3)
    have hs : (ψ.ker : Set U) = {1, ⟨-1, hm1⟩} := by
      ext u
      rw [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_insert_iff, Set.mem_singleton_iff]
      change (QuotientGroup.mk (θ u) : PSp4 F) = 1 ↔ _
      rw [QuotientGroup.eq_one_iff, mem_center_sp]
      change (Ph M ((u : (E4 M)ˣ) : E4 M) = 1 ∨ Ph M ((u : (E4 M)ˣ) : E4 M) = -1) ↔ _
      rw [hneg, map_eq_one_iff _ (Ph_injective M)]
      constructor
      · rintro (h | h)
        · exact .inl (Subtype.ext (Units.ext h))
        · exact .inr (Subtype.ext (Units.ext (by push_cast; exact h)))
      · rintro (h | h)
        · left; rw [h]; rfl
        · right; rw [h]; rfl
    rw [← SetLike.coe_sort_coe, hs, Nat.card_coe_set_eq, Set.ncard_pair hne]
  have hC : Nat.card (centralizer {x}) = aC q := by
    have h1 := ψ.ker.card_mul_index
    rw [Subgroup.index_ker, hrange, hker, hUc] at h1
    omega
  refine ⟨hcy, hC, ?_⟩
  -- the normalizer
  set C := centralizer {x} with hCd
  set N := normalizer (C : Set (PSp4 F)) with hN
  have hCN : C ≤ N := le_normalizer
  haveI hCn : (C.subgroupOf N).Normal := by rw [hN]; exact inferInstance
  refine ⟨(C.subgroupOf N).index, ?_, ?_⟩
  swap
  · have := (C.subgroupOf N).card_mul_index
    rw [Nat.card_congr (subgroupOfEquivOfLe hCN).toEquiv, hC] at this
    rw [mul_comm]; exact this.symm
  have hxC : x ∈ C := mem_centralizer_singleton_iff.2 rfl
  have act : ∀ n : N, ∃ e : {e : E4 M // Polynomial.eval₂ (algebraMap F (E4 M)) e M.charpoly = 0},
      ∃ g : Sp4 F, (QuotientGroup.mk g : PSp4 F) = n ∧ Ph M e.1 = ((g * y * g⁻¹ : Sp4 F) : M4 F) := by
    intro n
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (n : PSp4 F)
    have h1 : (n : PSp4 F) * x * (n : PSp4 F)⁻¹ ∈ C := ((mem_normalizer_iff.1 n.2) x).1 hxC
    have h2 := comm_lift (g * y * g⁻¹) (by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hy, hg]
      exact mem_centralizer_singleton_iff.1 h1)
    obtain ⟨e, he⟩ := Ph_surj M (N := ((g * y * g⁻¹ : Sp4 F) : M4 F)) (congrArg Subtype.val h2.eq)
    refine ⟨⟨e, root_of_conj M (A := (g : M4 F)) (B := ((g⁻¹ : Sp4 F) : M4 F)) ?_ he⟩, g, hg, he⟩
    have := congrArg Subtype.val (inv_mul_cancel g)
    exact this
  choose r hr using act
  have hinj : Function.Injective (fun a : N ⧸ C.subgroupOf N ↦ r a.out) := by
    intro a b hab
    obtain ⟨g, hg, h1⟩ := hr a.out
    obtain ⟨g', hg', h2⟩ := hr b.out
    replace hab : r a.out = r b.out := hab
    rw [← a.out_eq, ← b.out_eq]
    refine QuotientGroup.eq.2 ?_
    rw [mem_subgroupOf]; change _ ∈ centralizer {x}; rw [mem_centralizer_singleton_iff]
    have h4 : g * y * g⁻¹ = g' * y * g'⁻¹ := Subtype.ext (by rw [← h1, ← h2, hab])
    have h5 := congrArg (QuotientGroup.mk : Sp4 F → PSp4 F) h4
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hy, hg, hg'] at h5
    push_cast
    calc ((a.out : N) : PSp4 F)⁻¹ * (b.out : N) * x =
          ((a.out : N) : PSp4 F)⁻¹ * ((b.out : N) * x * ((b.out : N) : PSp4 F)⁻¹) * (b.out : N) := by
            group
      _ = _ := by rw [← h5]; group
  have h6 := Nat.card_le_card_of_injective _ hinj
  exact h6.trans (roots_four M)

end

theorem a_15 : A_15 := by
  intro F _ _ ho
  have h3 := three_le ho
  have ho' := Nat.odd_iff.1 ho
  obtain ⟨c1, c2, c3, c4, -⟩ := a_15_num (Nat.card F) ho h3
  set q := Nat.card F with hq
  have hs : ∀ t ∈ aPi q, t.Prime ∧ 5 ≤ t ∧ ¬ t ∣ q ^ 4 * (q ^ 2 - 1) ^ 2 ∧
      ((q ^ 4 * (q ^ 2 - 1) ^ 2 : ℕ) : ZMod t) = 4 := by
    rintro t ⟨htp, htc⟩
    have hF := (c4 t htp).1 htc
    have h5 := five_le htp (x := (q : ZMod t)) (by omega)
    have h6 : (q : ZMod t) ^ 2 = -1 := by
      have h7 := (ZMod.natCast_eq_zero_iff _ _).2 (aC_two ho' ▸ htc.mul_left 2 : t ∣ q ^ 2 + 1)
      push_cast at h7
      exact eq_neg_of_add_eq_zero_left h7
    refine ⟨htp, h5, fun h ↦ ?_, ?_⟩
    · refine htp.one_lt.ne' (Nat.dvd_one.1 (c2 ▸ Nat.dvd_gcd htc ?_))
      rcases htp.dvd_mul.1 h with h | h
      · exact (htp.dvd_of_dvd_pow h).mul_right _
      · exact (htp.dvd_of_dvd_pow h).mul_left _
    · rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]
      push_cast
      rw [show (q : ZMod t) ^ 4 = ((q : ZMod t) ^ 2) ^ 2 by ring, h6]; ring
  have hsc : ∀ t : ℕ, t.Prime → (t ∣ aC q ↔ t ∈ aPi q) := fun t ht ↦ ⟨fun h ↦ ⟨ht, h⟩, fun h ↦ h.2⟩
  have hcyc : ∀ t ∈ aPi q, ∀ x : PSp4 F, orderOf x = t →
      IsCyclic (centralizer {x}) ∧ Nat.card (centralizer {x}) = aC q := fun t ht x hx ↦
    ⟨(psp_tor ho ht hx).1, (psp_tor ho ht hx).2.1⟩
  have hne : ∃ t, t ∈ aPi q := by
    obtain ⟨t, ht, h⟩ := Nat.exists_prime_and_dvd (show aC q ≠ 1 by omega)
    exact ⟨t, ht, h⟩
  refine ⟨fun x hx1 hx ↦ ?_, tor_iso hsc hcyc, ?_⟩
  · obtain ⟨h1, h2, -⟩ := tor_all hcyc hx1 hx
    exact ⟨h1, h2⟩
  · exact tor_count (A := q ^ 4 * (q ^ 2 - 1) ^ 2) hs hsc (by omega)
      ((card_psp ho).trans (aN_eq ho')) hcyc hne fun t ht x hx ↦ (psp_tor ho ht hx).2.2

end Kourovka.Blueprint.TD
