import KourovkaLean.TrackE.ClCent

/-!
# `Cl_centralizer`, `Cl_two`, the case distinction
-/

namespace Kourovka.Blueprint.TrackE

open Matrix Module Subgroup Allowed
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

theorem eq_one_of_full {F K : Type} [Field F] [Field K] [Algebra F K] {ι : Type} [Fintype ι]
    [DecidableEq ι] {b : Matrix ι ι F} (h : Fintype.card ι ≤ finrank K (ES b (1 : K))) : b = 1 := by
  have h1 : ES b (1 : K) = ⊤ := Submodule.eq_top_of_finrank_eq
    (le_antisymm (Submodule.finrank_le _) (by rw [finrank_fintype_fun_eq_card]; exact h))
  apply emb_inj (K := K)
  rw [map_one]
  refine toLin'.injective (LinearMap.ext fun x ↦ ?_)
  have h2 : x ∈ ES b (1 : K) := h1 ▸ Submodule.mem_top
  rw [mem_ES, one_smul] at h2
  rw [toLin'_apply, toLin'_apply, h2, one_mulVec]

theorem nondeg_of_pnd {F V : Type} [Field F] [Invertible (2 : F)] [AddCommGroup V] [Module F V]
    {Q : QuadraticForm F V} (h : PND Q) : Q.Nondegenerate := by
  rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, QuadraticMap.radical_eq_ker_polarBilin,
    LinearMap.ker_eq_bot']
  exact fun x hx ↦ h x fun y ↦ congrArg (fun f ↦ f y) hx

theorem pnd_of_nondeg {F V : Type} [Field F] [Invertible (2 : F)] [AddCommGroup V] [Module F V]
    {Q : QuadraticForm F V} (h : Q.Nondegenerate) : PND Q := fun x hx ↦
  (QuadraticMap.nondegenerate_polar_iff.2 h).1 x hx

theorem omega_one (plus : Prop) [Decidable plus] (q : ℕ) :
    omegaOrder plus q 1 = if plus then q - 1 else q + 1 := by
  simp [omegaOrder]

/-- The number of singular vectors of `[V,a]`. -/
theorem count_W {F V : Type} [Field F] [AddCommGroup V] [Module F V] [Finite V]
    {Q : QuadraticForm F V} (hP : PND Q) {u : ℕ} [Fact u.Prime] (hu : (u : F) ≠ 0) {a : V ≃ₗ[F] V}
    (ha : ∀ x, Q (a x) = Q x) (hau : a ^ u = 1) :
    Nat.card {w : Wsp a // Q.restrict (Wsp a) w = 0} ≡ 1 [MOD u] := by
  classical
  haveI := Fintype.ofFinite V
  have hW : ∀ w ∈ Wsp a, a w ∈ Wsp a := fun w hw ↦ by
    have := (Wsp a).add_mem (sub_mem_Wsp a w) hw
    rwa [sub_add_cancel] at this
  let T := {w : Wsp a // Q.restrict (Wsp a) w = 0}
  let f : T → T := fun w ↦ ⟨⟨a w.1, hW _ w.1.2⟩, (ha w.1).trans w.2⟩
  have hf : ∀ n (w : T), (((f^[n] w : T) : Wsp a) : V) = (a ^ n) ((w : Wsp a) : V) := by
    intro n
    induction n with
    | zero => intro v; rfl
    | succ n ih => intro v; rw [Function.iterate_succ_apply', pow_succ']; exact congrArg a (ih v)
  have h1 := Equiv.Perm.card_fixedPoints_modEq (f := f) (p := u) (n := 1) (by
    funext v
    refine Subtype.ext (Subtype.ext ?_)
    rw [hf, pow_one, hau]; rfl)
  rw [Nat.card_eq_fintype_card]
  refine h1.trans ?_
  have h2 : Fintype.card f.fixedPoints = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨⟨0, QuadraticMap.map_zero _⟩, Subtype.ext (Subtype.ext (map_zero a))⟩, ?_⟩
    rintro ⟨w, hw⟩
    refine Subtype.ext (Subtype.ext (Subtype.ext (hP _ fun x ↦ ?_)))
    have h3 : ((w : Wsp a) : V) ∈ Usp a :=
      mem_Usp.2 (congrArg (fun z : T ↦ ((z : Wsp a) : V)) (show f w = w from hw))
    obtain ⟨w', hw', y, hy, rfl⟩ := exists_WU hu hau x
    rw [QuadraticMap.polar_add_right, orth_WU ha w.1.2 hy, QuadraticMap.polar_comm, orth_WU ha hw' h3,
      add_zero]
  rw [h2]

section Case

variable {F : Type} [Field F] [Finite F] [Invertible (2 : F)] {D : ℕ} {Q : QuadraticForm F (Fin D → F)}
  {X : Subgroup (TauCeti.QuadraticMap.specialOrthogonalGroup Q)} {u : ℕ} [hup : Fact u.Prime]

theorem odd_card (F : Type) [Field F] [Finite F] [Invertible (2 : F)] : Odd (Nat.card F) := by
  haveI := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card]
  rw [← Nat.not_even_iff_odd]
  intro h
  exact Invertible.ne_zero (2 : F) (by
    have := FiniteField.even_card_iff_char_two (F := F)
    haveI : CharP F 2 := ringChar.of_eq (this.2 (Nat.even_iff.1 h))
    exact CharTwo.two_eq_zero)

/-- The type of the plane `C_V(g)`. -/
theorem plane_type (hP : PND Q) (hu2 : u ≠ 2) (hu : (u : F) ≠ 0) {m : ℕ} (hD : D = 2 * (m + 1))
    (hq1 : ((Nat.card F : ℕ) : ZMod u) ≠ 1) (he0 : 0 < orderOf ((Nat.card F : ℕ) : ZMod u))
    (hl : Nat.lcm 2 (orderOf ((Nat.card F : ℕ) : ZMod u)) = 2 * m) {g : X} (hg : g ^ u = 1)
    (hd : finrank F (Usp (El g)) = 2) :
    (Plus Q (m + 1) → (Plus (Q.restrict (Usp (El g))) 1 ↔
      Odd (orderOf ((Nat.card F : ℕ) : ZMod u)))) ∧
    (¬ Plus Q (m + 1) → (Plus (Q.restrict (Usp (El g))) 1 ↔
      ¬ Odd (orderOf ((Nat.card F : ℕ) : ZMod u)))) := by
  have hgu : El g ^ u = 1 := by rw [← El_pow, hg]; rfl
  haveI : Finite (Fin D → F) := Module.finite_of_finite F
  have hPU := pnd_U hP (El_iso g) hu hgu
  obtain ⟨c1, c2⟩ := count_plane hPU hd
  obtain ⟨t1, t2⟩ := type_U hu2 hP (m := m) (by rw [finrank_fin_fun, hD]) hq1 he0 hl
    (count_fixed Q (El g) (El_iso g) hgu)
  set e := orderOf ((Nat.card F : ℕ) : ZMod u)
  constructor
  · intro hp
    constructor
    · intro hU
      by_contra ho
      exact t2 (iff_of_true hp ho) (c1 hU)
    · intro ho
      by_contra hU
      exact t1 (iff_of_true hp ho) (c2 hU)
  · intro hp
    constructor
    · intro hU ho
      exact t2 (iff_of_false hp (not_not.2 ho)) (c1 hU)
    · intro ho
      by_contra hU
      exact t1 (iff_of_false hp ho) (c2 hU)

omit [Finite F] [Invertible (2 : F)] in
theorem Usp_mem_of_orth (hP : PND Q) (hu : (u : F) ≠ 0) {a : (Fin D → F) ≃ₗ[F] (Fin D → F)}
    (ha : ∀ x, Q (a x) = Q x) (hau : a ^ u = 1) {κ : Type} [Fintype κ] :
    (∀ (b : Basis κ F (Usp a)) (z : Fin D → F), (∀ i, QuadraticMap.polar Q (b i : Fin D → F) z = 0) →
      z ∈ Wsp a) ∧
    (∀ (b : Basis κ F (Wsp a)) (z : Fin D → F), (∀ i, QuadraticMap.polar Q (b i : Fin D → F) z = 0) →
      z ∈ Usp a) := by
  constructor
  · intro b z hz
    obtain ⟨w, hw, y, hy, rfl⟩ := exists_WU hu hau z
    have h1 : (⟨y, hy⟩ : Usp a) = 0 := pnd_U hP ha hu hau _ fun x ↦ by
      have h2 : (Q.restrict (Usp a)).polarBilin ⟨y, hy⟩ = 0 := b.ext fun i ↦ by
        change QuadraticMap.polar Q y (b i : Fin D → F) = 0
        have := hz i
        rw [QuadraticMap.polar_add_right, QuadraticMap.polar_comm Q _ w, orth_WU ha hw (b i).2,
          zero_add] at this
        rw [QuadraticMap.polar_comm]; exact this
      exact congrArg (fun f ↦ f x) h2
    have h3 : y = 0 := congrArg Subtype.val h1
    rw [h3, add_zero]; exact hw
  · intro b z hz
    obtain ⟨w, hw, y, hy, rfl⟩ := exists_WU hu hau z
    have h1 : (⟨w, hw⟩ : Wsp a) = 0 := pnd_W hP ha hu hau _ fun x ↦ by
      have h2 : (Q.restrict (Wsp a)).polarBilin ⟨w, hw⟩ = 0 := b.ext fun i ↦ by
        change QuadraticMap.polar Q w (b i : Fin D → F) = 0
        have := hz i
        rw [QuadraticMap.polar_add_right, orth_WU ha (b i).2 hy, add_zero] at this
        rw [QuadraticMap.polar_comm]; exact this
      exact congrArg (fun f ↦ f x) h2
    have h3 : w = 0 := congrArg Subtype.val h1
    rw [h3, zero_add]; exact hy

/-- `1` on `[V,g]`, `-1` on the plane `C_V(g)`: not in the kernel of the spinor norm. -/
theorem no_U (hQ : Q.Nondegenerate) (hX : X ≤ (CliffordAlgebra.spinorNorm Q hQ).ker)
    (hu : (u : F) ≠ 0) {g h : X} (hg : g ^ u = 1) (hd : finrank F (Usp (El g)) = 2)
    (hW : ∀ w ∈ Wsp (El g), El h w = w) (hU : ∀ y ∈ Usp (El g), El h y = -y)
    (h4 : Plus (Q.restrict (Usp (El g))) 1 → ¬ 4 ∣ Nat.card F - 1)
    (h4' : ¬ Plus (Q.restrict (Usp (El g))) 1 → ¬ 4 ∣ Nat.card F + 1) : False := by
  have hP := pnd_of_nondeg hQ
  have hgu : El g ^ u = 1 := by rw [← El_pow, hg]; rfl
  have hPU := pnd_U hP (El_iso g) hu hgu
  obtain ⟨b, hb1, hb2⟩ := exists_obasis hPU (k := 2 * 1) (by rw [hd])
  have hs := spinor_prod hQ (fun i ↦ (b i : Fin D → F)) hb2 hb1 h.1 (fun i ↦ hU _ (b i).2)
    (fun z hz ↦ hW z ((Usp_mem_of_orth hP hu (El_iso g) hgu).1 b z hz)) (hX h.2)
  have ht := quad_type F _ (Q.restrict (Usp (El g))) 1 b (odd_card F) (nondeg_of_pnd hPU) hb1
  exact sq_contra_U rfl (odd_card F) (Finset.prod_ne_zero_iff.2 fun i _ ↦ hb2 i) hs ht h4 h4'

/-- `-1` on `[V,g]`, `1` on `C_V(g)`: not in the kernel of the spinor norm. -/
theorem no_W (hQ : Q.Nondegenerate) (hX : X ≤ (CliffordAlgebra.spinorNorm Q hQ).ker) (hu2 : u ≠ 2)
    (hu : (u : F) ≠ 0) {m : ℕ}
    (hq1 : ((Nat.card F : ℕ) : ZMod u) ≠ 1) (he0 : 0 < orderOf ((Nat.card F : ℕ) : ZMod u))
    (hl : Nat.lcm 2 (orderOf ((Nat.card F : ℕ) : ZMod u)) = 2 * m) {g h : X} (hg : g ^ u = 1)
    (hd : finrank F (Wsp (El g)) = 2 * m)
    (hW : ∀ w ∈ Wsp (El g), El h w = -w) (hU : ∀ y ∈ Usp (El g), El h y = y)
    (h4 : ¬ 4 ∣ cycOrder (Nat.card F) (orderOf ((Nat.card F : ℕ) : ZMod u))) : False := by
  have hP := pnd_of_nondeg hQ
  have hgu : El g ^ u = 1 := by rw [← El_pow, hg]; rfl
  haveI : Finite (Fin D → F) := Module.finite_of_finite F
  have hPW := pnd_W hP (El_iso g) hu hgu
  obtain ⟨b, hb1, hb2⟩ := exists_obasis hPW hd
  have hs := spinor_prod hQ (fun i ↦ (b i : Fin D → F)) hb2 hb1 h.1 (fun i ↦ hW _ (b i).2)
    (fun z hz ↦ hU z ((Usp_mem_of_orth hP hu (El_iso g) hgu).2 b z hz)) (hX h.2)
  have ht := quad_type F _ (Q.restrict (Wsp (El g))) m b (odd_card F) (nondeg_of_pnd hPW) hb1
  have ht2 := type_W hu2 hPW hd hq1 he0 hl (count_W hP hu (El_iso g) hgu)
  exact sq_contra_W rfl (odd_card F) hl h4 (Finset.prod_ne_zero_iff.2 fun i _ ↦ hb2 i) hs
    (ht2.symm.trans ht)

end Case

end Kourovka.Blueprint.TrackE

namespace Kourovka.Blueprint

open Matrix Module Subgroup Allowed TrackE
open TauCeti (LieTypeIndex ValidLieTypeIndex PrimePower)

theorem cl_centralizer : Cl_centralizer := by
  intro hO hS d n hd u x hu hx hlt hSm
  haveI := Fact.mk hu
  haveI : Finite d.Group := d.finite
  have hn := hd.1
  by_cases hC : ∃ q, d.val = .C n q
  · obtain ⟨q, hq⟩ := hC
    obtain ⟨F, _, _, ι, _, _, hF, hι, ⟨M⟩⟩ := hasMod_C d n q hq
    have hl : Nat.lcm 2 (orderOf (d.val.fieldOrder : ZMod u)) = 2 * n := by
      rcases hSm with h | ⟨-, q', h⟩
      · exact h
      · rw [hq] at h; rcases h with h | h <;> cases h
    rw [centOdd]
    rw [← hF] at hlt hl ⊢
    have hqu := q_ne (lcm_pos_order hlt)
    refine cent_dvd M (by omega) hlt (by omega) hx _ fun g hg hg1 N hN ↦ ?_
    have hga : M.ρ g ^ u = 1 := by rw [← map_pow, hg, map_one]
    let K := AlgebraicClosure F
    have f1 := fixed_le (K := K) M.hJ (u_ne hqu) hga hg1 (M.iso g) (ne_two (by omega) hlt) hqu
    have : N = ⊥ := by
      rw [Subgroup.eq_bot_iff_forall]
      intro h hh
      have f2 := fixed_add (K := K) (hN h hh).2
      exact M.inj ((eq_one_of_full (K := K) (by omega)).trans (map_one _).symm)
    rw [this, Subgroup.card_bot]; exact one_dvd _
  · obtain ⟨F, i1, i2, i3, Q, hQ, hF, hT, X, π, hX, h4, h5⟩ :=
      link_BD hO hS d n hd fun q hq ↦ hC ⟨q, hq⟩
    have hP := pnd_of_nondeg hQ
    rw [centOdd]
    have hD := natDim_le d.val n
    rw [← hF] at hlt hSm ⊢
    have hqu := q_ne (lcm_pos_order hlt)
    have hu2 := ne_two (by omega) hlt
    have huF := u_ne hqu
    have hq1 : ((Nat.card F : ℕ) : ZMod u) ≠ 1 := by
      intro h; rw [h, orderOf_one] at hlt; norm_num at hlt; omega
    have hlD : Nat.lcm 2 (orderOf ((Nat.card F : ℕ) : ZMod u)) = 2 * n ∨
        Nat.lcm 2 (orderOf ((Nat.card F : ℕ) : ZMod u)) + 2 = 2 * n := hSm.imp_right fun h ↦ h.1
    refine cent_dvd (modO hQ X π h4 h5) (n := n) (by omega) hlt (by rw [Fintype.card_fin]; omega) hx _
      fun g hg hg1 N hN ↦ ?_
    let g' : X := g
    have hg' : g' ^ u = 1 := hg
    let N' : Subgroup X := N
    have hga : LinearMap.toMatrix' ((El g' : (Fin (natDim d.val n) → F) ≃ₗ[F] _) :
        (Fin (natDim d.val n) → F) →ₗ[F] (Fin (natDim d.val n) → F)) ^ u = 1 := by
      have := congrArg (modO hQ X π h4 h5).ρ hg
      rw [map_pow, map_one] at this; exact this
    let K := AlgebraicClosure F
    have f1 := fixed_le (K := K) (modO hQ X π h4 h5).hJ huF hga hg1 ((modO hQ X π h4 h5).iso g) hu2 hqu
    have f2 := usp_le (K := K) huF (El g') hga
    rw [Fintype.card_fin] at f1
    have f3 : finrank F (Usp (El g')) + Nat.lcm 2 (orderOf ((Nat.card F : ℕ) : ZMod u)) ≤
        natDim d.val n := le_trans (Nat.add_le_add_right f2 _) f1
    obtain ⟨n1, n2⟩ := N_card hP huF hg' N' fun h hh ↦ ⟨(hN h hh).1, conv _ _ (hN h hh).2⟩
    change Nat.card N' ∣ _
    rcases hSm with hl | ⟨hl, q', hq'⟩
    · rw [n1 (by omega)]; exact one_dvd _
    · by_cases hd1 : finrank F (Usp (El g')) ≤ 1
      · rw [n1 hd1]; exact one_dvd _
      have hdim : natDim d.val n = 2 * n := by rcases hq' with h | h <;> rw [h] <;> rfl
      have hd2 : finrank F (Usp (El g')) = 2 := by omega
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hl' : Nat.lcm 2 (orderOf ((Nat.card F : ℕ) : ZMod u)) = 2 * m := by omega
      obtain ⟨t1, t2⟩ := plane_type hP hu2 huF hdim hq1 (lcm_pos_order hlt) hl' hg' hd2
      obtain ⟨s1, s2⟩ := sphere_U hP huF hg' hd2
      refine (n2 hd2).trans ?_
      have hT' := hT (fun q h ↦ by rcases hq' with h' | h' <;> rw [h'] at h <;> cases h)
      have hqq : ∀ q0 : PrimePower, d.val = .D (m + 1) q0 ∨ d.val = .twistedD (m + 1) q0 →
          q0.card = Nat.card F := by
        intro q0 h; rw [hF]; rcases h with h | h <;> rw [h] <;> rfl
      have hm1 : m + 1 - Nat.lcm 2 (orderOf ((Nat.card F : ℕ) : ZMod u)) / 2 = 1 := by omega
      set e := orderOf ((Nat.card F : ℕ) : ZMod u)
      rcases hq' with h | h
      · have hp : Plus Q (m + 1) := hT'.1 ⟨q', h⟩
        have h1 := hqq q' (.inl h)
        have hiso : isoOrder d.val e = omegaOrder (Odd e) q'.card (m + 1 - Nat.lcm 2 e / 2) := by
          rw [h]; rfl
        rw [hiso, hm1, omega_one, h1]
        split_ifs with ho
        · rw [s1 ((t1 hp).2 ho)]
        · rw [s2 fun hU ↦ ho ((t1 hp).1 hU)]
      · have hp : ¬ Plus Q (m + 1) := fun hp ↦ by
          obtain ⟨q0, h0⟩ := hT'.2 hp
          rw [h] at h0; cases h0
        have h1 := hqq q' (.inr h)
        have hiso : isoOrder d.val e = omegaOrder (Even e) q'.card (m + 1 - Nat.lcm 2 e / 2) := by
          rw [h]; rfl
        rw [hiso, hm1, omega_one, h1]
        split_ifs with ho
        · rw [s1 ((t2 hp).2 (Nat.not_odd_iff_even.2 ho))]
        · rw [s2 fun hU ↦ ho (Nat.not_odd_iff_even.1 ((t2 hp).1 hU))]

theorem TrackE.center_trivial {S : Type} [Group S] [Finite S] (hS : IsSimpleGroup S) {u : ℕ}
    (hu : 2 < u) {s : S} (hs : orderOf s = 2 * u) : center S = ⊥ := by
  rcases (inferInstance : (center S).Normal).eq_bot_or_eq_top with h | h
  · exact h
  exfalso
  have hN : (zpowers (s ^ 2)).Normal := ⟨fun a ha g ↦ by
    have h1 : a ∈ center S := h ▸ mem_top a
    rw [mem_center_iff.1 h1 g, mul_inv_cancel_right]; exact ha⟩
  have h2 : orderOf (s ^ 2) = u := by
    rw [orderOf_pow_of_dvd (by norm_num) (by rw [hs]; exact dvd_mul_right _ _), hs]; omega
  rcases hN.eq_bot_or_eq_top with h3 | h3
  · rw [zpowers_eq_bot] at h3
    rw [h3, orderOf_one] at h2; omega
  · have h4 : s ∈ zpowers (s ^ 2) := h3 ▸ mem_top s
    have h5 := orderOf_dvd_of_mem_zpowers h4
    rw [h2, hs] at h5
    have := Nat.le_of_dvd (by omega) h5; omega

theorem cl_two : Cl_two := by
  rintro hO hS d n hd u hu hlt hSm h4c h4i ⟨s, hs⟩
  haveI := Fact.mk hu
  haveI : Finite d.Group := d.finite
  have hn := hd.1
  have hu2' := ne_two (by omega) hlt
  have hZ := center_trivial (hS d) (lt_of_le_of_ne hu.two_le (Ne.symm hu2')) hs
  by_cases hC : ∃ q, d.val = .C n q
  · obtain ⟨q, hq⟩ := hC
    obtain ⟨F, _, _, ι, _, _, hF, hι, ⟨M⟩⟩ := hasMod_C d n q hq
    have hl : Nat.lcm 2 (orderOf (d.val.fieldOrder : ZMod u)) = 2 * n := by
      rcases hSm with h | ⟨-, q', h⟩
      · exact h
      · rw [hq] at h; rcases h with h | h <;> cases h
    haveI := charP_of d hF
    have h2F : (2 : F) ≠ 0 := by
      intro h
      have h1 : ((2 : ℕ) : F) = 0 := by exact_mod_cast h
      rw [CharP.cast_eq_zero_iff F d.val.characteristic] at h1
      exact IsCl.char_ne hd
        ((Nat.prime_dvd_prime_iff_eq d.val.characteristic_prime Nat.prime_two).1 h1)
    rw [← hF] at hlt hl h4c
    have hqu := q_ne (lcm_pos_order hlt)
    obtain ⟨g, h, hg, hg1, -, -, h1, h2, h3⟩ := two_core M h2F (by omega) hlt (by omega) hZ h4c hs
    have hga : M.ρ g ^ u = 1 := by rw [← map_pow, hg, map_one]
    let K := AlgebraicClosure F
    have f1 := fixed_le (K := K) M.hJ (u_ne hqu) hga hg1 (M.iso g) hu2' hqu
    rcases h3 with h3 | h3
    · have f2 := fixed_add (K := K) h3
      exact h1 (eq_one_of_full (K := K) (by omega))
    · have f2 := fixed_add (K := K) h3
      exact h2 (neg_eq_iff_eq_neg.1 (eq_one_of_full (K := K) (by omega)))
  · obtain ⟨F, i1, i2, i3, Q, hQ, hF, hT, X, π, hX, h4, h5⟩ :=
      link_BD hO hS d n hd fun q hq ↦ hC ⟨q, hq⟩
    have hP := pnd_of_nondeg hQ
    have hD := natDim_le d.val n
    rw [← hF] at hlt hSm h4c h4i
    have hqu := q_ne (lcm_pos_order hlt)
    have huF := u_ne hqu
    have hq1 : ((Nat.card F : ℕ) : ZMod u) ≠ 1 := by
      intro h; rw [h, orderOf_one] at hlt; norm_num at hlt; omega
    have hlD : Nat.lcm 2 (orderOf ((Nat.card F : ℕ) : ZMod u)) = 2 * n ∨
        Nat.lcm 2 (orderOf ((Nat.card F : ℕ) : ZMod u)) + 2 = 2 * n := hSm.imp_right fun h ↦ h.1
    obtain ⟨g, h, hg, hg1, hc, hh2, hh1, hhn, hcase⟩ := two_core (modO hQ X π h4 h5)
      (Invertible.ne_zero 2) (by omega) hlt (by rw [Fintype.card_fin]; omega) hZ h4c hs
    let g' : X := g
    let h' : X := h
    have hg' : g' ^ u = 1 := hg
    have hgu : El g' ^ u = 1 := by rw [← El_pow, hg']; rfl
    have hc' : h' * g' = g' * h' := hc
    have hga : LinearMap.toMatrix' ((El g' : (Fin (natDim d.val n) → F) ≃ₗ[F] _) :
        (Fin (natDim d.val n) → F) →ₗ[F] (Fin (natDim d.val n) → F)) ^ u = 1 := by
      have := congrArg (modO hQ X π h4 h5).ρ hg
      rw [map_pow, map_one] at this; exact this
    let K := AlgebraicClosure F
    have f1 := fixed_le (K := K) (modO hQ X π h4 h5).hJ huF hga hg1 ((modO hQ X π h4 h5).iso g) hu2' hqu
    have f2 := usp_le (K := K) huF (El g') hga
    rw [Fintype.card_fin] at f1
    have f3 : finrank F (Usp (El g')) + Nat.lcm 2 (orderOf ((Nat.card F : ℕ) : ZMod u)) ≤
        natDim d.val n := le_trans (Nat.add_le_add_right f2 _) f1
    have f4 := finrank_WU (El g')
    rw [finrank_fin_fun] at f4
    have hinv : ∀ x, El h' (El h' x) = x := fun x ↦ congrArg (fun z : X ↦ El z x)
      (show h' * h' = 1 by rw [← pow_two]; exact hh2)
    have hne1 : El h' ≠ 1 := fun h0 ↦ hh1 ((congrArg (fun z : (Fin (natDim d.val n) → F) ≃ₗ[F]
      (Fin (natDim d.val n) → F) ↦ LinearMap.toMatrix' (z : (Fin (natDim d.val n) → F) →ₗ[F]
        (Fin (natDim d.val n) → F))) h0).trans LinearMap.toMatrix'_id)
    have hnen : ¬ ∀ x, El h' x = -x := fun h0 ↦ by
      apply hhn
      have : ((El h' : (Fin (natDim d.val n) → F) ≃ₗ[F] (Fin (natDim d.val n) → F)) :
        (Fin (natDim d.val n) → F) →ₗ[F] (Fin (natDim d.val n) → F)) = -LinearMap.id := LinearMap.ext h0
      change LinearMap.toMatrix' _ = _
      rw [this, map_neg, LinearMap.toMatrix'_id]
    have hle2 : ¬ finrank F (Usp (El g')) ≤ 1 → finrank F (Usp (El g')) = 2 ∧ natDim d.val n = 2 * n := by
      intro hd1
      rcases hSm with hl | ⟨hl, q', hq'⟩
      · omega
      · have hdim : natDim d.val n = 2 * n := by rcases hq' with h | h <;> rw [h] <;> rfl
        exact ⟨by omega, hdim⟩
    -- the plane case: the condition on the order of `Isom(C_V(x))`
    have hplane : finrank F (Usp (El g')) = 2 →
        (Plus (Q.restrict (Usp (El g'))) 1 → ¬ 4 ∣ Nat.card F - 1) ∧
          (¬ Plus (Q.restrict (Usp (El g'))) 1 → ¬ 4 ∣ Nat.card F + 1) := by
      intro hd2
      rcases hSm with hl | ⟨hl, q', hq'⟩
      · omega
      have hdim : natDim d.val n = 2 * n := by rcases hq' with h | h <;> rw [h] <;> rfl
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hl' : Nat.lcm 2 (orderOf ((Nat.card F : ℕ) : ZMod u)) = 2 * m := by omega
      obtain ⟨t1, t2⟩ := plane_type hP hu2' huF hdim hq1 (lcm_pos_order hlt) hl' hg' hd2
      have hT' := hT (fun q h ↦ by rcases hq' with h' | h' <;> rw [h'] at h <;> cases h)
      have hqq : ∀ q0 : PrimePower, d.val = .D (m + 1) q0 ∨ d.val = .twistedD (m + 1) q0 →
          q0.card = Nat.card F := by
        intro q0 h; rw [hF]; rcases h with h | h <;> rw [h] <;> rfl
      have hm1 : m + 1 - Nat.lcm 2 (orderOf ((Nat.card F : ℕ) : ZMod u)) / 2 = 1 := by omega
      set e := orderOf ((Nat.card F : ℕ) : ZMod u)
      rcases hq' with h | h
      · have hp : Plus Q (m + 1) := hT'.1 ⟨q', h⟩
        rw [h] at h4i
        change ¬ 4 ∣ omegaOrder (Odd e) q'.card (m + 1 - Nat.lcm 2 e / 2) at h4i
        rw [hm1, omega_one, hqq q' (.inl h)] at h4i
        constructor
        · intro hU; rwa [if_pos ((t1 hp).1 hU)] at h4i
        · intro hU; rwa [if_neg fun ho ↦ hU ((t1 hp).2 ho)] at h4i
      · have hp : ¬ Plus Q (m + 1) := fun hp ↦ by
          obtain ⟨q0, h0⟩ := hT'.2 hp
          rw [h] at h0; cases h0
        rw [h] at h4i
        change ¬ 4 ∣ omegaOrder (Even e) q'.card (m + 1 - Nat.lcm 2 e / 2) at h4i
        rw [hm1, omega_one, hqq q' (.inr h)] at h4i
        constructor
        · intro hU; rwa [if_pos (Nat.not_odd_iff_even.1 ((t2 hp).1 hU))] at h4i
        · intro hU
          rwa [if_neg fun ho ↦ hU ((t2 hp).2 (Nat.not_odd_iff_even.2 ho))] at h4i
    rcases hcase with hcase | hcase
    · have hW : ∀ w ∈ Wsp (El g'), El h' w = w := conv _ _ hcase
      by_cases hd1 : finrank F (Usp (El g')) ≤ 1
      · exact hne1 (trivial_of_le_one hP (El_iso g') huF hgu (El_iso h') (El_det h') hW hd1)
      · have hd2 := (hle2 hd1).1
        have hU := neg_on_U hP huF (El_iso g') hgu (El_iso h') (El_det h') hW
          (fun y hy ↦ El_comm_Usp hc' hy) hinv hne1 hd2
        exact no_U hQ hX huF hg' hd2 hW hU (hplane hd2).1 (hplane hd2).2
    · have hW : ∀ w ∈ Wsp (El g'), El h' w = -w := by
        rintro _ ⟨x, rfl⟩
        have h1 := congrArg (fun X ↦ X *ᵥ x) hcase
        change _ = _ at h1
        rw [← mulVec_mulVec, sub_mulVec, one_mulVec, neg_mulVec] at h1
        have h2 : -(El h' (El g' x - x)) = El g' x - x := by
          have e1 : (modO hQ X π h4 h5).ρ g *ᵥ x = El g' x := LinearMap.toMatrix'_mulVec _ _
          have e2 : ∀ z, (modO hQ X π h4 h5).ρ h *ᵥ z = El h' z := fun z ↦ LinearMap.toMatrix'_mulVec _ _
          rw [e1, e2] at h1; exact h1
        change El h' (El g' x - x) = -(El g' x - x)
        rw [← h2, neg_neg, h2]
      -- `h` is trivial on `C_V(g)`
      have hU : ∀ y ∈ Usp (El g'), El h' y = y := by
        intro y hy
        by_contra hy0
        have hz : y - El h' y ∈ Usp (El g') := (Usp (El g')).sub_mem hy (El_comm_Usp hc' hy)
        have hz0 : y - El h' y ≠ 0 := fun h0 ↦ hy0 (sub_eq_zero.1 h0).symm
        have hhz : El h' (y - El h' y) = -(y - El h' y) := by rw [map_sub, hinv]; abel
        by_cases hd1 : finrank F (Usp (El g')) ≤ 1
        · apply hnen
          have hd1' : finrank F (Usp (El g')) = 1 := le_antisymm hd1
            (Submodule.one_le_finrank_iff.2 fun h0 ↦ hz0 (by rw [h0] at hz; exact (Submodule.mem_bot F).1 hz))
          intro x
          obtain ⟨w, hw, y', hy', rfl⟩ := exists_WU huF hgu x
          obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_nonzero' (⟨_, hz⟩ : Usp (El g'))
            (fun h ↦ hz0 (congrArg Subtype.val h))).1 hd1' ⟨y', hy'⟩
          have ht' : y' = t • (y - El h' y) := (congrArg Subtype.val ht).symm
          rw [map_add, hW w hw, ht', map_smul, hhz, smul_neg, neg_add]
        · obtain ⟨hd2, hdim⟩ := hle2 hd1
          let k := (El h').trans (LinearEquiv.neg F)
          have hk : ∀ x, k x = -(El h' x) := fun x ↦ rfl
          have hkdet : LinearEquiv.det k = 1 := by
            refine Units.ext ?_
            rw [LinearEquiv.coe_det]
            have e1 : (k : (Fin (natDim d.val n) → F) →ₗ[F] (Fin (natDim d.val n) → F)) =
                (-1 : F) • ((El h' : (Fin (natDim d.val n) → F) ≃ₗ[F] (Fin (natDim d.val n) → F)) :
                  (Fin (natDim d.val n) → F) →ₗ[F] (Fin (natDim d.val n) → F)) := by
              ext x : 1; exact LinearMap.ext fun z ↦ by simp [hk]
            rw [e1, LinearMap.det_smul, finrank_fin_fun, show (-1 : F) ^ natDim d.val n = 1 by
                rw [hdim, pow_mul, neg_one_sq, one_pow], one_mul]
            have := congrArg Units.val (El_det h')
            rwa [LinearEquiv.coe_det] at this
          have hkne : k ≠ 1 := fun h0 ↦ hnen fun x ↦ by
            have h1 : k x = x := by rw [h0]; rfl
            rw [hk] at h1; exact neg_eq_iff_eq_neg.1 h1
          have := neg_on_U hP huF (El_iso g') hgu (h := k)
            (fun x ↦ by rw [hk, QuadraticMap.map_neg, El_iso]) hkdet
            (fun w hw ↦ by rw [hk, hW w hw, neg_neg])
            (fun y hy ↦ by rw [hk]; exact (Usp (El g')).neg_mem (El_comm_Usp hc' hy))
            (fun x ↦ by rw [hk, hk, map_neg, neg_neg, hinv]) hkne hd2 y hy
          rw [hk] at this
          exact hy0 (neg_injective this)
      have hUne : finrank F (Usp (El g')) ≠ 0 := by
        intro h0
        rw [Submodule.finrank_eq_zero] at h0
        apply hnen
        intro x
        obtain ⟨w, hw, y', hy', rfl⟩ := exists_WU huF hgu x
        rw [h0, Submodule.mem_bot] at hy'
        rw [hy', add_zero, hW w hw]
      obtain ⟨m, hm⟩ : ∃ m, Nat.lcm 2 (orderOf ((Nat.card F : ℕ) : ZMod u)) = 2 * m := by
        rcases hlD with h | h
        · exact ⟨n, h⟩
        · exact ⟨n - 1, by omega⟩
      have hWd : finrank F (Wsp (El g')) = 2 * m := by
        rcases hSm with hl | ⟨hl, q', hq'⟩
        · omega
        · have hdim : natDim d.val n = 2 * n := by rcases hq' with h | h <;> rw [h] <;> rfl
          by_cases hd1 : finrank F (Usp (El g')) = 1
          · exfalso
            let k := (El h').trans (LinearEquiv.neg F)
            have hk : ∀ x, k x = -(El h' x) := fun x ↦ rfl
            have hkdet : LinearEquiv.det k = 1 := by
              refine Units.ext ?_
              rw [LinearEquiv.coe_det]
              have e1 : (k : (Fin (natDim d.val n) → F) →ₗ[F] (Fin (natDim d.val n) → F)) =
                  (-1 : F) • ((El h' : (Fin (natDim d.val n) → F) ≃ₗ[F] (Fin (natDim d.val n) → F)) :
                    (Fin (natDim d.val n) → F) →ₗ[F] (Fin (natDim d.val n) → F)) := by
                ext x : 1; exact LinearMap.ext fun z ↦ by simp [hk]
              rw [e1, LinearMap.det_smul, finrank_fin_fun, show (-1 : F) ^ natDim d.val n = 1 by
                rw [hdim, pow_mul, neg_one_sq, one_pow], one_mul]
              have := congrArg Units.val (El_det h')
              rwa [LinearEquiv.coe_det] at this
            have h0 := trivial_of_le_one hP (El_iso g') huF hgu (h := k)
              (fun x ↦ by rw [hk, QuadraticMap.map_neg, El_iso]) hkdet
              (fun w hw ↦ by rw [hk, hW w hw, neg_neg]) hd1.le
            exact hnen fun x ↦ by
              have h1 : k x = x := by rw [h0]; rfl
              rw [hk] at h1; exact neg_eq_iff_eq_neg.1 h1
          · omega
      exact no_W hQ hX hu2' huF hq1 (lcm_pos_order hlt) hm hg' hWd hW hU h4c

end Kourovka.Blueprint
