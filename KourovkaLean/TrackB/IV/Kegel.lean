import KourovkaLean.TrackB.IV.General
import Mathlib.GroupTheory.FixedPointFree

/-!
# Part IV, 1.3 and 1.4: the reduction by the Gruenberg-Kegel theorem (for `Reduction.lean`)
-/

namespace Kourovka.Blueprint.TB4

open Allowed Subgroup Finset

/-- The averaging argument (line 783): if `B` and `c` have no fixed points on `V`, and `c` acts
freely on `B`, then `v^|B| = 1`. -/
theorem fixed_average {F V : Type*} [Group F] [CommGroup V] (a : F →* MulAut V) (B : Subgroup F)
    [B.Normal] [Finite B] (c : F) (n : ℕ) (hn : c ^ n = 1) (hn0 : 0 < n)
    (hfree : ∀ j, 0 < j → j < n → ∀ b ∈ B, b * c ^ j = c ^ j * b → b = 1)
    (hB : ∀ v, (∀ b ∈ B, a b v = v) → v = 1) (hc : ∀ v, a c v = v → v = 1) (v : V) :
    v ^ Nat.card B = 1 := by
  classical
  haveI := Fintype.ofFinite B
  have h1 : ∀ v, ∏ b : B, a b v = 1 := by
    intro v
    refine hB _ fun b hb ↦ ?_
    rw [map_prod]
    refine Fintype.prod_equiv (Equiv.mulLeft ⟨b, hb⟩) _ _ fun x ↦ ?_
    simp [MulAut.mul_apply]
  have h2 : ∀ v, ∏ j ∈ range n, a (c ^ j) v = 1 := by
    intro v
    apply hc
    rw [map_prod]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [prod_range_succ, prod_range_succ' (fun j ↦ a (c ^ j) v)]
    have e : ∀ j, a c (a (c ^ j) v) = a (c ^ (j + 1)) v := fun j ↦ by
      rw [pow_succ', map_mul, MulAut.mul_apply]
    simp only [e, hn, pow_zero]
  have h3 : ∏ j ∈ range n, ∏ b : B, a (b * c ^ j * (b : F)⁻¹) v = 1 := by
    rw [prod_comm]
    refine prod_eq_one fun b _ ↦ ?_
    have : ∀ j, a (b * c ^ j * (b : F)⁻¹) v = a b (a (c ^ j) (a (b : F)⁻¹ v)) := fun j ↦ by
      rw [map_mul, map_mul]; rfl
    simp only [this]
    rw [← map_prod, h2, map_one]
  have h4 : ∀ j ∈ range n, j ≠ 0 → ∏ b : B, a (b * c ^ j * (b : F)⁻¹) v = 1 := by
    intro j hj hj0
    rw [mem_range] at hj
    let f : B → B := fun b ↦ ⟨b * (c ^ j * (b : F)⁻¹ * (c ^ j)⁻¹),
      B.mul_mem b.2 (Normal.conj_mem _ (B.inv_mem b.2) _)⟩
    have hf : Function.Injective f := by
      intro b b' h
      have h5 : (b : F) * (c ^ j * (b : F)⁻¹ * (c ^ j)⁻¹) = b' * (c ^ j * (b' : F)⁻¹ * (c ^ j)⁻¹) :=
        congrArg Subtype.val h
      have h6 : (b' : F)⁻¹ * b = 1 := by
        refine hfree j (by omega) hj _ (B.mul_mem (B.inv_mem b'.2) b.2) ?_
        have h7 : (b : F) * c ^ j * (b : F)⁻¹ = b' * c ^ j * (b' : F)⁻¹ := by
          have := congrArg (· * c ^ j) h5
          simpa [mul_assoc] using this
        calc (b' : F)⁻¹ * b * c ^ j = (b' : F)⁻¹ * (b * c ^ j * (b : F)⁻¹) * b := by group
          _ = _ := by rw [h7]; group
      exact Subtype.ext (by simpa [inv_mul_eq_one, eq_comm] using h6)
    have h8 := h1 (a (c ^ j) v)
    rw [← Fintype.prod_equiv (Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf))
      (fun b ↦ a (b * c ^ j * (b : F)⁻¹) v) (fun b ↦ a b (a (c ^ j) v)) (fun b ↦ ?_)] at h8
    · exact h8
    · rw [← MulAut.mul_apply, ← map_mul]
      congr 2
      simp [f, mul_assoc]
  rw [prod_eq_single_of_mem 0 (mem_range.2 hn0) h4] at h3
  simpa using h3

theorem piIsolated_quot {X : Type} [Group X] {s : Set ℕ} (h : PiIsolated X s) (N : Subgroup X)
    [N.Normal] : PiIsolated (X ⧸ N) s := by
  intro y ⟨t, hts, ht, hty⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N y
  have hd := orderOf_map_dvd (QuotientGroup.mk' N) x
  exact TD.isPiElt_dvd (h x ⟨t, hts, ht, hty.trans hd⟩) hd

/-- A nilpotent group in which `s` is isolated is an `s`-group or an `s'`-group. -/
theorem nilpotent_pi {X : Type} [Group X] [Finite X] {s : Set ℕ} (h : PiIsolated X s)
    (A : Subgroup X) (hA : Group.IsNilpotent A) {t r : ℕ} (ht : t.Prime) (hts : t ∈ s)
    (htA : t ∣ Nat.card A) (hr : r.Prime) (hrA : r ∣ Nat.card A) : r ∈ s := by
  haveI := hA
  haveI := Fact.mk ht
  haveI := Fact.mk hr
  haveI : Nontrivial A := (Finite.one_lt_card_iff_nontrivial).1
    (lt_of_lt_of_le ht.one_lt (Nat.le_of_dvd Nat.card_pos htA))
  haveI : Nontrivial (center A) := (nontrivial_iff_ne_bot _).2 (Group.IsNilpotent.center_ne_bot _)
  obtain ⟨z, hz⟩ := exists_ne (1 : center A)
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' t htA
  obtain ⟨w, hw⟩ := exists_prime_orderOf_dvd_card' r hrA
  have hzX : ((z : A) : X) ≠ 1 := fun h ↦ hz (Subtype.ext (Subtype.ext h))
  have c : ∀ v : A, Commute (v : X) (z : A) := fun v ↦
    congrArg (Subtype.val : A → X) (mem_center_iff.1 z.2 v)
  have hy' : orderOf (y : X) = t := by rw [Subgroup.orderOf_coe, hy]
  have hw' : orderOf (w : X) = r := by rw [Subgroup.orderOf_coe, hw]
  have h1 : IsPiElt s (y : X) := h _ ⟨t, hts, ht, hy'.symm.dvd⟩
  have h2 := TD.piIsolated_commute h (fun h3 ↦ ht.ne_one (by rw [← hy', h3, orderOf_one])) h1 (c y)
  exact TD.piIsolated_commute h hzX h2 (c w).symm r hr hw'.symm.dvd

theorem coprime_or {X : Type} [Group X] [Finite X] {m : ℕ} (h : PiIsolated X (piOf m))
    (A : Subgroup X) (hA : Group.IsNilpotent A) :
    (Nat.card A).Coprime m ∨ ∀ r : ℕ, r.Prime → r ∣ Nat.card A → r ∣ m := by
  by_cases h1 : (Nat.card A).Coprime m
  · exact .inl h1
  · obtain ⟨t, ht, h2, h3⟩ := Nat.Prime.not_coprime_iff_dvd.1 h1
    exact .inr fun r hr hrA ↦ nilpotent_pi h A hA ht h3 h2 hr hrA

/-- Case (b) of the proof of 1.3 (line 816). -/
theorem twoFrobenius_bound (hT : Ext_Thompson) {X : Type} [Group X] [Finite X] {m : ℕ} (h1m : 1 < m)
    (hodd : Odd m) (hX : m ∣ Nat.card X) (hcop : m.Coprime (Nat.card X / m))
    (hiso : PiIsolated X (piOf m)) (hev : Even (Nat.card X)) (h : IsTwoFrobenius X) :
    ∃ A : Subgroup X, A.Normal ∧ Group.IsNilpotent A ∧ (Nat.card A).Coprime m ∧
      Nat.card X < m * (m * Nat.card A) := by
  obtain ⟨A, B, hAn, hBn, hAB, hF1, hF2⟩ := h
  have hAnil : Group.IsNilpotent A := by
    haveI := TD.frobeniusKernel_nilpotent hT hF1
    exact Group.nilpotent_of_mulEquiv (subgroupOfEquivOfLe hAB)
  have hBnil := TD.frobeniusKernel_nilpotent hT hF2
  obtain ⟨-, hA1, H, hH1, hc1, hfH⟩ := hF1
  obtain ⟨hB'n, hB1, C, hC1, hc2, hfC⟩ := hF2
  set B' := B.map (QuotientGroup.mk' A) with hB'
  have hA1' : A ≠ ⊥ := by rintro rfl; exact hA1 (by simp)
  haveI : Nontrivial A := (nontrivial_iff_ne_bot A).2 hA1'
  -- the centre of `A`
  let Z : Subgroup X := (center A).map A.subtype
  haveI : Z.Normal := inferInstanceAs ((center A).map A.subtype).Normal
  have hZA : Z ≤ A := map_subtype_le _
  have hZc : ∀ z ∈ Z, ∀ v ∈ A, v * z = z * v := by
    rintro _ ⟨z, hz, rfl⟩ v hv
    exact congrArg (Subtype.val : A → X) (mem_center_iff.1 hz ⟨v, hv⟩)
  obtain ⟨z₀, hz₀, hz₀1⟩ : ∃ z ∈ Z, z ≠ 1 := by
    haveI : Nontrivial (center A) := (nontrivial_iff_ne_bot _).2 (Group.IsNilpotent.center_ne_bot _)
    obtain ⟨z, hz⟩ := exists_ne (1 : center A)
    exact ⟨(z : A), ⟨z, z.2, rfl⟩, fun h ↦ hz (Subtype.ext (Subtype.ext h))⟩
  letI : CommGroup Z := { (inferInstance : Group Z) with
    mul_comm := fun x y ↦ Subtype.ext (hZc y y.2 x (hZA x.2)) }
  let a : X ⧸ A →* MulAut Z := QuotientGroup.lift A (MulAut.conjNormal (H := Z)) (by
    intro x hx
    ext v
    rw [MulAut.conjNormal_apply, hZc v v.2 x hx]; simp)
  have ha : ∀ (x : X) (v : Z), ((a (QuotientGroup.mk' A x) v : Z) : X) = x * v * x⁻¹ := fun x v ↦
    MulAut.conjNormal_apply x v
  -- the nontrivial elements of `B/A` act freely on `Z`
  have hfree : ∀ b ∈ B', b ≠ 1 → ∀ v : Z, a b v = v → v = 1 := by
    rintro _ ⟨b, hb, rfl⟩ hb1 v hv
    obtain ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, hxy, -⟩ := hc1.existsUnique ⟨b, hb⟩
    have hxA : (x : X) ∈ A := mem_subgroupOf.1 hx
    have hxy' : (x : X) * y = b := congrArg Subtype.val hxy
    have hy1 : y ≠ 1 := by
      rintro rfl
      apply hb1
      rw [← hxy']
      simpa using hxA
    have h1 := (ha b v).symm.trans (congrArg Subtype.val hv)
    have h2 : (y : X) * v = v * y := by
      rw [← hxy'] at h1
      have h3 : (x : X) * (y * v * (y : X)⁻¹) * (x : X)⁻¹ = v := by
        refine Eq.trans ?_ h1; group
      have h4 : (y : X) * v * (y : X)⁻¹ ∈ Z := Normal.conj_mem _ v.2 _
      rw [hZc _ h4 x hxA, mul_inv_cancel_right] at h3
      exact mul_inv_eq_iff_eq_mul.1 h3
    have h5 := hfH y hy hy1 ⟨v, hAB (hZA v.2)⟩ (mem_subgroupOf.2 (hZA v.2)) (Subtype.ext h2)
    exact Subtype.ext (congrArg (Subtype.val : B → X) h5)
  -- no involutions in `B/A`
  have hBodd : ¬ 2 ∣ Nat.card B' := by
    intro h2
    obtain ⟨i, hi⟩ := exists_prime_orderOf_dvd_card' 2 h2
    have hinv : ∀ j ∈ B', j ≠ 1 → j ^ 2 = 1 → ∀ v : Z, a j v = v⁻¹ := by
      intro j hj hj1 hj2 v
      have h3 : MonoidHom.FixedPointFree (a j) := hfree j hj hj1
      have h4 : Function.Involutive (a j) := fun w ↦ by
        rw [← MulAut.mul_apply, ← map_mul, ← sq, hj2, map_one]; rfl
      exact congrFun (MonoidHom.FixedPointFree.coe_eq_inv_of_involutive h3 h4) v
    have huniq : ∀ j ∈ B', ∀ l ∈ B', j ≠ 1 → l ≠ 1 → j ^ 2 = 1 → l ^ 2 = 1 → j = l := by
      intro j hj l hl hj1 hl1 hj2 hl2
      by_contra hne
      have h3 : j * l ≠ 1 := fun h ↦ hne (by
        rw [← mul_left_inj l, h, ← sq, hl2])
      refine hz₀1 (congrArg Subtype.val (hfree _ (B'.mul_mem hj hl) h3 ⟨z₀, hz₀⟩ ?_))
      rw [map_mul, MulAut.mul_apply, hinv l hl hl1 hl2, hinv j hj hj1 hj2, inv_inv]
    obtain ⟨⟨γ, hγ⟩, hγ1'⟩ := ne_bot_iff_exists_ne_one.1 hC1
    have hγ1 : γ ≠ 1 := fun h ↦ hγ1' (Subtype.ext h)
    have hi1 : (i : X ⧸ A) ≠ 1 := fun h ↦ by
      rw [← Subgroup.orderOf_coe, h, orderOf_one] at hi; omega
    have hi2 : (i : X ⧸ A) ^ 2 = 1 := by rw [← hi, ← Subgroup.orderOf_coe]; exact pow_orderOf_eq_one _
    have h3 := huniq (γ * i * γ⁻¹) (hB'n.conj_mem _ i.2 _) i i.2
      (fun h ↦ hi1 (by simpa [mul_inv_eq_one] using h)) hi1 (by rw [conj_pow, hi2]; simp) hi2
    exact hi1 (hfC γ hγ hγ1 i i.2 (mul_inv_eq_iff_eq_mul.1 h3))
  have hcB : Nat.card B' = Nat.card H := by
    have h1 := card_map_mk (N := A) hAB
    have h2 := hc1.card_mul_card
    rw [Nat.card_congr (subgroupOfEquivOfLe hAB).toEquiv] at h2
    have h3 : Nat.card B' * Nat.card A = Nat.card H * Nat.card A := by
      rw [← h1, ← h2, mul_comm]
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h3
  -- `|B/A|` is prime to `|Z|`
  have hZB : ∀ v : Z, v ^ Nat.card B' = 1 → v = 1 := by
    intro v hv
    haveI : (Z.subgroupOf B).Normal := inferInstance
    have h1 := card_modEq_of_free H (Z.subgroupOf B) (fun u hu hu1 r hr hur ↦
      hfH u hu hu1 r (mem_subgroupOf.2 (hZA (mem_subgroupOf.1 hr))) hur)
    rw [Nat.card_congr (subgroupOfEquivOfLe (hZA.trans hAB)).toEquiv, ← hcB] at h1
    have h2 : (Nat.card Z).Coprime (Nat.card B') := by
      have := h1.gcd_eq; rwa [Nat.gcd_one_left] at this
    have h3 : orderOf v ∣ 1 := by
      rw [← h2]; exact Nat.dvd_gcd (orderOf_dvd_natCard v) (orderOf_dvd_of_pow_eq_one hv)
    exact orderOf_eq_one_iff.1 (Nat.dvd_one.1 h3)
  -- an element of prime order in `C` has a fixed point on `Z`
  have hP : ∀ t : ℕ, t.Prime → t ∣ Nat.card C → ∃ x : X, t ∣ orderOf x ∧ ∃ z ∈ Z, z ≠ 1 ∧
      Commute x z := by
    intro t ht htC
    haveI := Fact.mk ht
    obtain ⟨γ, hγ⟩ := exists_prime_orderOf_dvd_card' t htC
    have hγ' : orderOf (γ : X ⧸ A) = t := by rw [Subgroup.orderOf_coe, hγ]
    obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective A (γ : X ⧸ A)
    refine ⟨x, by rw [← hγ', ← hx]; exact orderOf_map_dvd _ x, ?_⟩
    by_contra hno
    push Not at hno
    have key : ∀ v : Z, a (γ : X ⧸ A) v = v → v = 1 := by
      intro v hv
      by_contra hv1
      refine hno v v.2 (fun h ↦ hv1 (Subtype.ext h)) ?_
      rw [← hx] at hv
      exact mul_inv_eq_iff_eq_mul.1 ((ha x v).symm.trans (congrArg Subtype.val hv))
    have hB0 : ∀ v : Z, (∀ b ∈ B', a b v = v) → v = 1 := by
      intro v hv
      obtain ⟨b, hb⟩ := ne_bot_iff_exists_ne_one.1 hB1
      exact hfree b b.2 (fun h ↦ hb (Subtype.ext h)) v (hv b b.2)
    have h1 := fixed_average a B' (γ : X ⧸ A) t (by rw [← hγ', pow_orderOf_eq_one]) ht.pos
      (fun j hj hjt b hb hbj ↦ hfC _ (C.pow_mem γ.2 j) (fun h ↦ by
        have := Nat.le_of_dvd hj (hγ' ▸ orderOf_dvd_of_pow_eq_one h); omega) b hb hbj.symm) hB0 key
    exact hz₀1 (congrArg Subtype.val (hZB ⟨z₀, hz₀⟩ (h1 _)))
  have hcX : Nat.card X = Nat.card A * (Nat.card B' * Nat.card C) := by
    rw [hc2.card_mul_card, mul_comm]; exact card_eq_card_quotient_mul_card_subgroup A
  have h2m : ¬ 2 ∣ m := by rw [← even_iff_two_dvd, Nat.not_even_iff_odd]; exact hodd
  have hpi : ∀ x : X, IsPiElt (piOf m) x ↔ ∀ r : ℕ, r.Prime → r ∣ orderOf x → r ∣ m := fun x ↦ Iff.rfl
  -- `A` is a `π'`-group
  have hAc : (Nat.card A).Coprime m := by
    rcases coprime_or hiso A hAnil with h | h
    · exact h
    exfalso
    have h2A : ¬ 2 ∣ Nat.card A := fun h3 ↦ h2m (h 2 Nat.prime_two h3)
    have h2C : 2 ∣ Nat.card C := by
      have := hev.two_dvd
      rw [hcX] at this
      exact ((Nat.prime_two.dvd_mul.1 this).resolve_left h2A |> Nat.prime_two.dvd_mul.1).resolve_left
        hBodd
    obtain ⟨x, hx, z, hz, hz1, hxz⟩ := hP 2 Nat.prime_two h2C
    have hzpi : IsPiElt (piOf m) z := fun r hr hrz ↦ h r hr (hrz.trans
      (Subgroup.orderOf_mk z (hZA hz) ▸ orderOf_dvd_natCard _))
    exact h2m (TD.piIsolated_commute hiso hz1 hzpi hxz.symm 2 Nat.prime_two hx)
  have hCc : (Nat.card C).Coprime m := by
    refine Nat.coprime_of_dvd fun t ht htC htm ↦ ?_
    obtain ⟨x, hx, z, hz, hz1, hxz⟩ := hP t ht htC
    have hx1 : x ≠ 1 := by rintro rfl; rw [orderOf_one] at hx; exact ht.one_lt.not_ge (Nat.le_of_dvd one_pos hx)
    have h1 := TD.piIsolated_commute hiso hx1 (hiso x ⟨t, htm, ht, hx⟩) hxz
    obtain ⟨r, hr, hrz⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.1 hz1)
    have h2 : r ∣ Nat.card A := hrz.trans (Subgroup.orderOf_mk z (hZA hz) ▸ orderOf_dvd_natCard _)
    exact hr.one_lt.not_ge (Nat.le_of_dvd one_pos (hAc ▸ Nat.dvd_gcd h2 (h1 r hr hrz)))
  have hmB : m ∣ Nat.card B' := by
    rw [hcX] at hX
    exact hCc.symm.dvd_of_dvd_mul_right (hAc.symm.dvd_of_dvd_mul_left hX)
  have hBm : Nat.card B' ≤ m := by
    have h1 : Nat.card B' ∣ m * (Nat.card X / m) := by
      rw [Nat.mul_div_cancel' hX, hcX]; exact ⟨Nat.card A * Nat.card C, by ring⟩
    refine Nat.le_of_dvd (by omega) (Nat.Coprime.dvd_of_dvd_mul_right ?_ h1)
    refine Nat.coprime_of_dvd fun r hr hrB hrX ↦ ?_
    rcases coprime_or (piIsolated_quot hiso A) B' hBnil with h2 | h2
    · have := Nat.dvd_gcd hmB dvd_rfl
      rw [h2, Nat.dvd_one] at this; omega
    · exact hr.one_lt.not_ge (Nat.le_of_dvd one_pos (hcop ▸ Nat.dvd_gcd (h2 r hr hrB) hrX))
  have hCB : Nat.card C < Nat.card B' := by
    have h1 := card_modEq_of_free C B' (fun u hu hu1 r hr h ↦ hfC u hu hu1 r hr h)
    have h2 : 1 < Nat.card B' := h1m.trans_le (Nat.le_of_dvd Nat.card_pos hmB)
    have h3 := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' h2.le).1 h1.symm)
    omega
  refine ⟨A, hAn, hAnil, hAc, ?_⟩
  have h5 : 0 < Nat.card A := Nat.card_pos
  calc Nat.card X = Nat.card A * (Nat.card B' * Nat.card C) := hcX
    _ < Nat.card A * (m * m) := by
        refine Nat.mul_lt_mul_of_pos_left ?_ h5
        exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hBm)
          (Nat.mul_lt_mul_of_pos_left (hCB.trans_le hBm) (by omega))
    _ = _ := by ring

end Kourovka.Blueprint.TB4
