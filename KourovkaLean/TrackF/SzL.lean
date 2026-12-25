import KourovkaLean.TrackF.LSMisc

/-!
# TEXT M, section 5: `Sz(8)`, `d ≥ 7`

The lifts of `Z(U)` commute, because the commutator form on the 3-dimensional `Z(U)` has a nonzero
radical and the torus is transitive. Difference: `a ↦ [M, L(a)]`, with a lift `M` of a torus element,
lifts `Z(U)` to a subgroup of `GL_d` that the torus normalizes; the weights of this subgroup have orbits
of length 7. No affine action occurs.
-/

namespace Kourovka.Blueprint

open Allowed Subgroup Item4 Module
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

set_option maxHeartbeats 1000000 in
-- one long construction in `GL_d`
theorem lS_Sz8 : LS_Sz8 := by
  classical
  intro hE l _ d e hl hd ⟨ψ, hψ⟩
  obtain ⟨U, ι, h, hinj, hn, hact⟩ := hE d 1 hd
  let F := GaloisField 2 (2 * 1 + 1)
  haveI : Finite F := inferInstance
  haveI := Fintype.ofFinite F
  have hF : Nat.card F = 8 := (GaloisField.card 2 _ (by omega)).trans (by norm_num)
  let z : Multiplicative F →* d.Group := (U : Subgroup d.Group).subtype.comp
    ((center (U : Subgroup d.Group)).subtype.comp ι.toMonoidHom)
  have hz : Function.Injective z := fun a b hab ↦
    ι.injective (Subtype.ext (Subtype.ext hab))
  let p : F → Fˣ → F := fun a t ↦ (t : F) ^ 5 * a
  have hzact : ∀ t a, h t * z (.ofAdd a) * (h t)⁻¹ = z (.ofAdd (p a t)) := fun t a ↦ hact t a
  -- `t ↦ t^5` is injective
  have hU : Nat.card Fˣ = 7 := by rw [Nat.card_units, hF]
  have h5 : Function.Injective fun t : Fˣ ↦ (t : F) ^ 5 := by
    intro a b hab
    have h1 : a ^ 5 = b ^ 5 := Units.ext (by
      rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]; exact hab)
    exact (Nat.Coprime.pow_left_bijective (n := 5) (by rw [hU]; norm_num)).1 h1
  have htrans : ∀ a b : F, a ≠ 0 → b ≠ 0 → ∃ t, p a t = b := by
    intro a b ha hb
    obtain ⟨t, ht⟩ := (Nat.Coprime.pow_left_bijective (G := Fˣ) (n := 5) (by rw [hU]; norm_num)).2
      (Units.mk0 (b / a) (div_ne_zero hb ha))
    refine ⟨t, ?_⟩
    have h1 := congrArg Units.val ht
    change (t : F) ^ 5 * a = b
    rw [← Units.val_pow_eq_pow_val, h1, Units.val_mk0, div_mul_cancel₀ _ ha]
  let GLe := GL (Fin e) (Fbar l)
  let mk : GLe →* Matrix.ProjGenLinGroup (Fin e) (Fbar l) := Matrix.ProjGenLinGroup.mk
  have mk1 : ∀ g : GLe, mk g = 1 ↔ g ∈ center GLe := fun g ↦ Matrix.ProjGenLinGroup.mk_eq_one
  have hmk : ∀ g g' : GLe, mk g = mk g' → ∃ s ∈ center GLe, g = s * g' := fun g g' hg ↦
    ⟨g * g'⁻¹, (mk1 _).1 (by rw [map_mul, map_inv, hg, mul_inv_cancel]), by group⟩
  choose L hL using fun a : F ↦ Matrix.ProjGenLinGroup.mk_surjective (ψ (z (.ofAdd a)))
  choose M hM using fun t : Fˣ ↦ Matrix.ProjGenLinGroup.mk_surjective (ψ (h t))
  have hL' : ∀ a, mk (L a) = ψ (z (.ofAdd a)) := hL
  have hM' : ∀ t, mk (M t) = ψ (h t) := hM
  have cen : ∀ s ∈ center GLe, ∀ g, g * s = s * g := fun s hs ↦ mem_center_iff.1 hs
  have Ladd : ∀ a b, ∃ s ∈ center GLe, L (a + b) = s * (L a * L b) := fun a b ↦ hmk _ _ (by
    rw [map_mul, hL', hL', hL', ofAdd_add, map_mul, map_mul])
  have Lact : ∀ t a, ∃ s ∈ center GLe, M t * L a * (M t)⁻¹ = s * L (p a t) := fun t a ↦ hmk _ _ (by
    rw [map_mul, map_mul, map_inv, hL', hL', hM', ← hzact, map_mul, map_mul, map_inv])
  -- the commutator form
  let κ : F → F → GLe := fun a b ↦ L a * L b * (L a)⁻¹ * (L b)⁻¹
  have hκ : ∀ a b, κ a b ∈ center GLe := fun a b ↦ (mk1 _).1 (by
    have e0 : mk (L a * L b * (L a)⁻¹ * (L b)⁻¹) = ψ (z (Multiplicative.ofAdd a *
        Multiplicative.ofAdd b * (Multiplicative.ofAdd a)⁻¹ * (Multiplicative.ofAdd b)⁻¹)) := by
      simp only [map_mul, map_inv, hL']
    refine e0.trans ?_
    rw [mul_comm (Multiplicative.ofAdd a), mul_inv_cancel_right, mul_inv_cancel, map_one, map_one])
  have hκL : ∀ a b, L a * L b = κ a b * (L b * L a) := fun a b ↦ by
    change _ = L a * L b * (L a)⁻¹ * (L b)⁻¹ * _; group
  -- it does not depend on the lifts
  have hκu : ∀ {x y k : GLe}, k ∈ center GLe → ∀ {a b : F} {s s' : GLe}, s ∈ center GLe → s' ∈ center GLe →
      x = s * L a → y = s' * L b → x * y = k * (y * x) → k = κ a b := by
    intro x y k hk a b s s' hs hs' hx hy hxy
    have e1 : x * y = s * s' * (L a * L b) := by
      rw [hx, hy, mul_assoc s, ← mul_assoc (L a), cen s' hs' (L a)]; group
    have e2 : y * x = s * s' * (L b * L a) := by
      rw [hx, hy, mul_assoc s', ← mul_assoc (L b), cen s hs (L b), cen s' hs' s]; group
    rw [e1, e2, hκL a b] at hxy
    have e3 : κ a b * (s * s' * (L b * L a)) = k * (s * s' * (L b * L a)) := by
      rw [← hxy, ← mul_assoc (κ a b), ← mul_assoc (s * s'), cen _ (hκ a b) (s * s')]
    exact (mul_right_cancel e3).symm
  have κadd : ∀ a a' b, κ (a + a') b = κ a b * κ a' b := by
    intro a a' b
    obtain ⟨s, hs, e⟩ := Ladd a a'
    refine (hκu (x := L a * L a') (y := L b) (s := s⁻¹) (s' := 1) (mul_mem (hκ a b) (hκ a' b))
      (inv_mem hs) (one_mem _) (by rw [e]; group) (by rw [one_mul]) ?_).symm
    calc L a * L a' * L b = L a * (L a' * L b) := by group
      _ = L a * κ a' b * (L b * L a') := by rw [hκL a' b]; group
      _ = κ a' b * (L a * L b) * L a' := by rw [cen _ (hκ a' b)]; group
      _ = κ a' b * κ a b * (L b * (L a * L a')) := by rw [hκL a b]; group
      _ = _ := by rw [cen _ (hκ a b)]
  have κsymm : ∀ a b, κ a b * κ b a = 1 := fun a b ↦ by
    change L a * L b * (L a)⁻¹ * (L b)⁻¹ * (L b * L a * (L b)⁻¹ * (L a)⁻¹) = 1; group
  have κself : ∀ a, κ a a = 1 := fun a ↦ by change L a * L a * (L a)⁻¹ * (L a)⁻¹ = 1; group
  have κzero : ∀ b, κ 0 b = 1 := fun b ↦ by
    have h1 := κadd 0 0 b
    rw [add_zero] at h1
    exact (mul_eq_left.1 h1.symm)
  have two : ∀ a : F, a + a = 0 := fun a ↦ CharTwo.add_self_eq_zero a
  have κsq : ∀ a b, κ a b * κ a b = 1 := fun a b ↦ by rw [← κadd, two, κzero]
  have κact : ∀ t a b, κ (p a t) (p b t) = κ a b := by
    intro t a b
    obtain ⟨s, hs, e1⟩ := Lact t a
    obtain ⟨s', hs', e2⟩ := Lact t b
    refine (hκu (hκ a b) hs hs' e1 e2 ?_).symm
    calc M t * L a * (M t)⁻¹ * (M t * L b * (M t)⁻¹) = M t * (L a * L b) * (M t)⁻¹ := by group
      _ = M t * κ a b * (L b * L a) * (M t)⁻¹ := by rw [hκL a b]; group
      _ = _ := by rw [cen _ (hκ a b)]; group
  -- the values are `1` and one more element at most
  have κval : ∀ a b a' b', κ a b ≠ 1 → κ a' b' ≠ 1 → κ a b = κ a' b' := by
    haveI : ∀ k ∈ center GLe, k * k = 1 → k ≠ 1 → ∀ i j : Fin e,
        (k : Matrix (Fin e) (Fin e) (Fbar l)) i j = if i = j then -1 else 0 := by
      intro k hk hk2 hk1 i j
      rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hk
      obtain ⟨c, rfl⟩ := hk
      have h1 : c ≠ 1 := fun h ↦ hk1 (by rw [h, map_one])
      have hv : ∀ c : (Fbar l)ˣ, ((Matrix.GeneralLinearGroup.scalar (Fin e) c : GLe) :
          Matrix (Fin e) (Fin e) (Fbar l)) = Matrix.scalar (Fin e) (c : Fbar l) := fun _ ↦ rfl
      have h2 : (c : Fbar l) * c = 1 := by
        rw [← map_mul] at hk2
        have h3 := congrArg (fun g : GLe ↦ (g : Matrix (Fin e) (Fin e) (Fbar l)) i i) hk2
        simpa [hv] using h3
      have h4 : (c : Fbar l) = -1 := by
        have : ((c : Fbar l) - 1) * (c + 1) = 0 := by linear_combination h2
        rcases mul_eq_zero.1 this with h | h
        · exact absurd (Units.ext (sub_eq_zero.1 h)) h1
        · exact eq_neg_of_add_eq_zero_left h
      rw [hv, h4, Matrix.scalar_apply, Matrix.diagonal_apply]
    intro a b a' b' h1 h2
    refine Units.ext (Matrix.ext fun i j ↦ ?_)
    rw [this _ (hκ a b) (κsq a b) h1, this _ (hκ a' b') (κsq a' b') h2]
  -- a nonzero radical
  obtain ⟨y, hy0, hy⟩ : ∃ y : F, y ≠ 0 ∧ ∀ x, κ x y = 1 := by
    have κaddr : ∀ x b b', κ x (b + b') = κ x b * κ x b' := fun x b b' ↦ by
      have h1 : ∀ a b, κ a b = κ b a := fun a b ↦
        mul_right_cancel ((κsymm a b).trans (κsq b a).symm)
      rw [h1 x, κadd, h1 b, h1 b']
    obtain ⟨y0, hy0⟩ := exists_ne (0 : F)
    -- `x0` with `κ x0 y0 = 1`
    obtain ⟨x0, h1, h2, h3⟩ : ∃ x0, x0 ≠ 0 ∧ x0 ≠ y0 ∧ κ x0 y0 = 1 := by
      by_contra hc
      push Not at hc
      obtain ⟨a, ha⟩ : ∃ a, a ∉ ({0, y0} : Finset F) := by
        by_contra hc'
        push Not at hc'
        have h1 := Finset.card_le_card (fun x _ ↦ hc' x : (Finset.univ : Finset F) ⊆ {0, y0})
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hF] at h1
        have := Finset.card_le_two (a := (0 : F)) (b := y0); omega
      obtain ⟨b, hb⟩ : ∃ b, b ∉ ({0, y0} ∪ {a, a + y0} : Finset F) := by
        by_contra hc'
        push Not at hc'
        have h1 := Finset.card_le_card
          (fun x _ ↦ hc' x : (Finset.univ : Finset F) ⊆ {0, y0} ∪ {a, a + y0})
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hF] at h1
        have h2 := Finset.card_union_le ({0, y0} : Finset F) {a, a + y0}
        have := Finset.card_le_two (a := (0 : F)) (b := y0)
        have := Finset.card_le_two (a := a) (b := a + y0); omega
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at ha hb
      have h1 := hc a ha.1 ha.2
      have h2 := hc b hb.1.1 hb.1.2
      refine hc (a + b) (fun h ↦ hb.2.1 ?_) (fun h ↦ hb.2.2 ?_) ?_
      · rw [← zero_add b, ← two a, add_assoc, h, add_zero]
      · rw [← zero_add b, ← two a, add_assoc, h]
      · rw [κadd, κval _ _ _ _ h1 h2, κsq]
    by_cases hr1 : ∀ x, κ x y0 = 1
    · exact ⟨y0, hy0, hr1⟩
    by_cases hr2 : ∀ x, κ x x0 = 1
    · exact ⟨x0, h1, hr2⟩
    push Not at hr1 hr2
    refine ⟨x0 + y0, fun h ↦ h2 ?_, ?_⟩
    · rw [← add_zero x0, ← two y0, ← add_assoc, h, zero_add]
    -- the subgroup of the `x` with `κ x (x0 + y0) = 1` has more than 4 elements
    have h3' : κ y0 x0 = 1 := by have := κsymm y0 x0; rwa [h3, mul_one] at this
    let R : AddSubgroup F :=
      { carrier := {x | κ x (x0 + y0) = 1}
        zero_mem' := κzero _
        add_mem' := fun {a b} ha hb ↦ by
          change κ (a + b) _ = 1
          rw [κadd, show κ a (x0 + y0) = 1 from ha, show κ b (x0 + y0) = 1 from hb, one_mul]
        neg_mem' := fun {a} ha ↦ by
          have : -a = a := neg_eq_of_add_eq_zero_left (two a)
          rw [this]; exact ha }
    have mR : ∀ x, x ∈ R ↔ κ x (x0 + y0) = 1 := fun _ ↦ Iff.rfl
    -- a set of 5 elements: 0, x0, y0, x0 + y0 and one more
    obtain ⟨a, ha⟩ := hr1
    obtain ⟨b, hb⟩ := hr2
    obtain ⟨w, hw, hw'⟩ : ∃ w ∈ R, κ w y0 ≠ 1 := by
      by_cases hax : κ a x0 = 1
      · by_cases hby : κ b y0 = 1
        · refine ⟨a + b, ?_, ?_⟩
          · rw [mR, κadd, κaddr, κaddr, hax, hby, one_mul, mul_one, κval _ _ _ _ ha hb, κsq]
          · rw [κadd, hby, mul_one]; exact ha
        · exact ⟨b, by rw [mR, κaddr, κval _ _ _ _ hb hby, κsq], hby⟩
      · exact ⟨a, by rw [mR, κaddr, κval _ _ _ _ hax ha, κsq], ha⟩
    have hx0R : x0 ∈ R := by rw [mR, κaddr, κself, h3, one_mul]
    have hy0R : y0 ∈ R := by rw [mR, κaddr, κself, h3', one_mul]
    have hRtop : R = ⊤ := by
      have h4 : Nat.card R ∣ 8 := hF ▸ AddSubgroup.card_addSubgroup_dvd_card R
      have h6 : 5 ≤ Nat.card R := by
        have h7 : ({0, x0, y0, x0 + y0, w} : Finset F).card = 5 := by
          have w0 : ∀ v, κ v y0 = 1 → v ≠ w := fun v hv hvw ↦ hw' (hvw ▸ hv)
          have n1 : x0 + y0 ≠ 0 := fun h ↦ h2 (by
            rw [← add_zero x0, ← two y0, ← add_assoc, h, zero_add])
          have n2 : x0 ≠ x0 + y0 := fun h ↦ hy0 (left_eq_add.1 h)
          have n3 : y0 ≠ x0 + y0 := fun h ↦ h1 (right_eq_add.1 h)
          have w1 := w0 0 (κzero _)
          have w2 := w0 x0 h3
          have w3 := w0 y0 (κself _)
          have w4 := w0 (x0 + y0) (by rw [κadd, h3, κself, one_mul])
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_pair w4]
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨n3, w3⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h2, n2, w2⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨h1.symm, hy0.symm, n1.symm, w1⟩
        rw [← h7, ← Set.ncard_coe_finset]
        change _ ≤ Nat.card (R : Set F)
        rw [Nat.card_coe_set_eq]
        refine Set.ncard_le_ncard ?_ (Set.toFinite _)
        intro x hx
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        exacts [R.zero_mem, hx0R, hy0R, R.add_mem hx0R hy0R, hw]
      have h8 : Nat.card R = 8 := by
        have := Nat.le_of_dvd (by norm_num) h4
        interval_cases Nat.card R <;> omega
      exact AddSubgroup.eq_top_of_card_eq R (by rw [h8, hF])
    intro x
    exact (mR x).1 (hRtop ▸ AddSubgroup.mem_top x)
  -- all lifts commute
  have hLc : ∀ a b, L a * L b = L b * L a := by
    intro a b
    have h1 : κ a b = 1 := by
      by_cases hb : b = 0
      · have h2 := κsymm a b
        rw [hb, κzero, mul_one] at h2; rw [hb]; exact h2
      obtain ⟨t, rfl⟩ := htrans y b hy0 hb
      by_cases ha : a = 0
      · rw [ha, κzero]
      obtain ⟨a', ha'⟩ : ∃ a', p a' t = a :=
        ⟨((t : F) ^ 5)⁻¹ * a, by
          change (t : F) ^ 5 * (_ * a) = a
          rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ t.ne_zero), one_mul]⟩
      rw [← ha', κact, hy]
    rw [hκL, h1, one_mul]
  -- a torus element `t0 ≠ 1`
  obtain ⟨t0, ht0⟩ : ∃ t0 : Fˣ, t0 ≠ 1 := by
    haveI : Nontrivial Fˣ := Finite.one_lt_card_iff_nontrivial.1 (by rw [hU]; norm_num)
    exact exists_ne 1
  have ht05 : (t0 : F) ^ 5 - 1 ≠ 0 := fun h1 ↦ ht0 (h5 (by
    change (t0 : F) ^ 5 = ((1 : Fˣ) : F) ^ 5
    rw [Units.val_one, one_pow]; exact sub_eq_zero.1 h1))
  let N := M t0
  let σ : F → GLe := fun a ↦ N * L a * N⁻¹ * (L a)⁻¹
  have σc : ∀ {x : GLe} {a : F} {s : GLe}, s ∈ center GLe → x = s * L a → N * x * N⁻¹ * x⁻¹ = σ a := by
    intro x a s hs hx
    rw [hx, ← mul_assoc, cen s hs N]
    calc s * N * L a * N⁻¹ * (s * L a)⁻¹ = s * (N * L a * N⁻¹ * (L a)⁻¹) * s⁻¹ := by group
      _ = _ := by rw [← cen s hs, mul_inv_cancel_right]
  have σadd : ∀ a b, σ (a + b) = σ a * σ b := by
    intro a b
    obtain ⟨s, hs, e⟩ := Ladd a b
    rw [← σc (inv_mem hs) (x := L a * L b) (by rw [e]; group)]
    obtain ⟨s', hs', e'⟩ := Lact t0 b
    have e'' : N * L b * N⁻¹ = s' * L (p b t0) := e'
    -- `N L_b N⁻¹` commutes with `L_a`
    have h1 : N * L b * N⁻¹ * (L a)⁻¹ = (L a)⁻¹ * (N * L b * N⁻¹) := by
      have h2 : N * L b * N⁻¹ * L a = L a * (N * L b * N⁻¹) := by
        rw [e'', mul_assoc, hLc, ← mul_assoc, ← mul_assoc, cen s' hs']
      rw [mul_inv_eq_iff_eq_mul, mul_assoc (L a)⁻¹, h2, inv_mul_cancel_left]
    calc N * (L a * L b) * N⁻¹ * (L a * L b)⁻¹
        = N * L a * N⁻¹ * (N * L b * N⁻¹) * (L b * L a)⁻¹ := by
          rw [show (L a * L b)⁻¹ = (L b * L a)⁻¹ by rw [hLc]]; group
      _ = N * L a * N⁻¹ * (N * L b * N⁻¹ * (L a)⁻¹) * (L b)⁻¹ := by group
      _ = N * L a * N⁻¹ * ((L a)⁻¹ * (N * L b * N⁻¹)) * (L b)⁻¹ := by rw [h1]
      _ = _ := by simp only [σ]; group
  have mkσ : ∀ a, mk (σ a) = ψ (z (.ofAdd (((t0 : F) ^ 5 - 1) * a))) := by
    intro a
    have h1 : z (.ofAdd (((t0 : F) ^ 5 - 1) * a)) = h t0 * z (.ofAdd a) * (h t0)⁻¹ * (z (.ofAdd a))⁻¹ := by
      rw [hzact, ← map_inv, ← map_mul, ← ofAdd_neg, ← ofAdd_add]
      congr 2; change _ = (t0 : F) ^ 5 * a + -a; ring
    rw [h1]
    simp only [σ, map_mul, map_inv, hL', hM', N]
  have σact : ∀ t a, M t * σ a * (M t)⁻¹ = σ (p a t) := by
    intro t a
    obtain ⟨s, hs, e⟩ := Lact t a
    obtain ⟨s', hs', e'⟩ := hmk (M t * N * (M t)⁻¹) N (by
      rw [map_mul, map_mul, map_inv, hM', hM', ← map_inv, ← map_mul, ← map_mul, ← map_inv, ← map_mul,
        ← map_mul, mul_comm t, mul_inv_cancel_right])
    rw [← σc hs e]
    set X := M t * L a * (M t)⁻¹
    calc M t * (N * L a * N⁻¹ * (L a)⁻¹) * (M t)⁻¹
        = (M t * N * (M t)⁻¹) * X * (M t * N * (M t)⁻¹)⁻¹ * X⁻¹ := by simp only [X]; group
      _ = s' * (N * X * N⁻¹) * s'⁻¹ * X⁻¹ := by rw [e']; group
      _ = _ := by rw [← cen s' hs', mul_inv_cancel_right]
  -- the weights
  let V := Fin e → Fbar l
  let A := Matrix.toLinAlgEquiv' (R := Fbar l) (n := Fin e)
  let B : GLe →* End (Fbar l) V := A.toMulEquiv.toMonoidHom.comp (Units.coeHom _)
  have hB : Function.Injective B := fun a b hab ↦ Units.ext (A.injective hab)
  let τ : Multiplicative F →* End (Fbar l) V :=
    B.comp (MonoidHom.mk' (fun a ↦ σ a.toAdd) fun a b ↦ σadd _ _)
  have hτv : ∀ a, τ (.ofAdd a) = B (σ a) := fun _ ↦ rfl
  have hτ : τ ≠ 1 := by
    intro h1
    have h2 : σ 1 = 1 := hB
      ((hτv 1).symm.trans ((DFunLike.congr_fun h1 _).trans (map_one B).symm))
    have h3 := mkσ 1
    rw [h2, map_one] at h3
    have h4 := hz ((hψ (h3.symm.trans (map_one ψ).symm)).trans (map_one z).symm)
    exact ht05 ((mul_one _).symm.trans (Multiplicative.ofAdd.injective h4))
  have hcF : ((Nat.card (Multiplicative F) : ℕ) : Fbar l) ≠ 0 := by
    have : Nat.card (Multiplicative F) = 8 := hF
    rw [this, ne_eq, CharP.cast_eq_zero_iff (Fbar l) l]
    intro h1
    have h2 : l ∣ 2 ^ 3 := h1
    exact hl ((Nat.prime_dvd_prime_iff_eq (Fact.out : l.Prime) Nat.prime_two).1
      ((Fact.out : l.Prime).dvd_of_dvd_pow h2))
  obtain ⟨lam, hlam, v, hv, hlv⟩ := exists_weight (fun a b : Multiplicative F ↦ mul_comm a b) hcF τ hτ
  let w : Fˣ → Multiplicative F → Fbar l := fun t a ↦ lam (.ofAdd (p a.toAdd t))
  have hw : Function.Injective w := by
    intro t t' h1
    by_contra hne
    apply hlam
    refine MonoidHom.ext fun x ↦ Units.ext ?_
    have h2 : (t : F) ^ 5 - (t' : F) ^ 5 ≠ 0 := fun h ↦ hne (h5 (sub_eq_zero.1 h))
    have h3 := congrFun h1 (.ofAdd (x.toAdd / ((t : F) ^ 5 - (t' : F) ^ 5)))
    set a := x.toAdd / ((t : F) ^ 5 - (t' : F) ^ 5) with ha
    have h4 : lam (.ofAdd (p a t)) = lam (.ofAdd (p a t')) := Units.ext h3
    have h6 : p a t = x.toAdd + p a t' := by
      change (t : F) ^ 5 * a = _ + (t' : F) ^ 5 * a
      have : ((t : F) ^ 5 - (t' : F) ^ 5) * a = x.toAdd := mul_div_cancel₀ _ h2
      linear_combination this
    rw [h6, ofAdd_add, map_mul, ofAdd_toAdd] at h4
    rw [mul_eq_right.1 h4]; rfl
  have key := card_mul_le_finrank (fun a ↦ τ a) (fun a b ↦ by
    rw [commute_iff_eq, ← map_mul, ← map_mul]; exact congrArg τ (mul_comm a b)) (Set.range w) (Set.toFinite _) 1 (by
      rintro _ ⟨t, rfl⟩
      have h1 : B (M t)⁻¹ v ∈ ⨅ a, (τ a).eigenspace (w t a) := by
        rw [Submodule.mem_iInf]
        intro a
        rw [End.mem_eigenspace_iff]
        have h2 : σ a.toAdd * (M t)⁻¹ = (M t)⁻¹ * σ (p a.toAdd t) := by rw [← σact]; group
        change B (σ a.toAdd) (B (M t)⁻¹ v) = _
        rw [← Module.End.mul_apply, ← map_mul, h2, map_mul, Module.End.mul_apply, ← hτv, hlv, map_smul]
      have h2 : B (M t)⁻¹ v ≠ 0 := by
        intro h3
        apply hv
        have : B (M t) (B (M t)⁻¹ v) = v := by
          rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
        rw [← this, h3, map_zero]
      haveI : Nontrivial ↥(⨅ a, (τ a).eigenspace (w t a)) :=
        ⟨⟨⟨_, h1⟩, 0, fun h ↦ h2 (congrArg Subtype.val h)⟩⟩
      exact finrank_pos)
  rw [one_mul, ← Nat.card_coe_set_eq, Nat.card_range_of_injective hw, hU] at key
  simpa [V] using key

end Kourovka.Blueprint
