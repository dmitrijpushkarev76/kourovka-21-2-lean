import KourovkaLean.TrackB.Split
import KourovkaLean.TrackB.LinkB
import KourovkaLean.TrackB.LinkD

/-!
# Vol. II, Part III: centralizers in `Sp_{2n}(q)`, `Ω^±_{2n}(q)`, `q` even
-/

namespace Kourovka.Blueprint.Quad

open Module

/-! ### Numbers -/

theorem sysCount_eq (q m : ℕ) : sysCount q m = spOrder q m := by
  induction m with
  | zero => simp [sysCount, spOrder]
  | succ m ih =>
    rw [sysCount, ih, spOrder, spOrder, Finset.prod_Icc_succ_top (by omega)]
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, show (m + 1) ^ 2 = m ^ 2 + (2 * m + 1) by ring, pow_add]
    ring

theorem omega_card {q k N : ℕ} (hq : 2 ≤ q) {δ : ℤ} (hδ : δ = 1 ∨ δ = -1)
    (h : (q : ℤ) * N = (q : ℤ) ^ (2 * (k + 1)) - δ * (q : ℤ) ^ (k + 1)) :
    N * sysCount q k = omegaOrder (δ = 1) q (k + 1) := by
  have hq0 : (q : ℤ) ≠ 0 := by positivity
  have h1 : (N : ℤ) = (q : ℤ) ^ k * ((q : ℤ) ^ (k + 1) - δ) := by
    refine mul_left_cancel₀ hq0 (h.trans ?_)
    ring
  have hpos : 1 ≤ q ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
  have h2 : N = q ^ k * (if δ = 1 then q ^ (k + 1) - 1 else q ^ (k + 1) + 1) := by
    rcases hδ with rfl | rfl
    · rw [if_pos rfl]; zify [hpos]; exact h1
    · rw [if_neg (by decide)]; zify; rw [h1]; ring
  rw [sysCount_eq, spOrder, omegaOrder, if_neg (by omega), Nat.add_sub_cancel, h2]
  rw [show (k + 1) * k = k + k ^ 2 by ring, pow_add]
  ring

/-! ### The centralizer -/

variable {F : Type} [Field F] [Finite F] [CharP F 2] {V : Type} [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

omit [Finite F] [CharP F 2] [FiniteDimensional F V] in
theorem commute_map {Γ : Type} [Group Γ] (ρ : Γ →* (V ≃ₗ[F] V)) {x : Γ} (hx : ∀ g, Commute x g)
    (g : Γ) : Commute (ρ x) (ρ g) := (hx g).map ρ

/-- The subgroup of the centralizer that is trivial on `[V,x]`. -/
theorem cent_core {ω : V →ₗ[F] V →ₗ[F] F} (halt : ∀ v, ω v v = 0)
    (hnd : ∀ v, (∀ u, ω u v = 0) → v = 0) {Γ : Type} [Group Γ] [Finite Γ]
    (ρ : Γ →* (V ≃ₗ[F] V)) (hω : ∀ g x y, ω (ρ g x) (ρ g y) = ω x y) (x : Γ)
    (hx : ∀ g, Commute x g) {u : ℕ} (hu : u.Prime) (huF : (u : F) ≠ 0) (hxu : x ^ u = 1)
    {e : ℕ} (he : orderOf (Nat.card F : ZMod u) = e) (he0 : e ≠ 0)
    (hdim : finrank F (comS (ρ x)) = Nat.lcm 2 e) :
    ∃ Δ : Subgroup Γ, Nat.card Γ ∣ cycOrder (Nat.card F) e * Nat.card Δ ∧
      ∀ g ∈ Δ, ∀ v ∈ comS (ρ x), ρ g v = v := by
  have hT : ρ x ^ u = 1 := by rw [← map_pow, hxu, map_one]
  have hc := isCompl_fix_com huF hT
  let ρM := resHom ρ (comS (ρ x)) fun g ↦ (stable_parts (commute_map ρ hx g)).1
  obtain ⟨χ, h1, h2⟩ := char_on_com (V := comS (ρ x)) (ω := restr ω (comS (ρ x)))
    (nd_parts halt hnd (hω x) hc).1 ρM (fun g a b ↦ hω g a b) x hx hu huF hxu
    (fun v hv ↦ Subtype.ext (Submodule.disjoint_def.1 hc.disjoint _ v.2
      (mem_fixS.2 (congrArg Subtype.val hv)))) he he0 hdim
  refine ⟨χ.ker, ?_, fun g hg v hv ↦ ?_⟩
  · rw [← Subgroup.card_mul_index χ.ker, mul_comm, Subgroup.index_ker]
    refine Nat.mul_dvd_mul_right ?_ _
    haveI : Finite χ.range := Finite.of_surjective _ χ.rangeRestrict_surjective
    refine Eigen.card_dvd_of_char χ.range.subtype χ.range.subtype_injective ?_
    rintro ⟨_, g, rfl⟩
    exact h2 g
  · have h3 := h1 g (MonoidHom.mem_ker.1 hg)
    have h4 := LinearEquiv.congr_fun h3 ⟨v, hv⟩
    exact congrArg Subtype.val h4

omit [CharP F 2] in
/-- A faithful group of symplectic maps. -/
theorem card_dvd_sys {ω : V →ₗ[F] V →ₗ[F] F} (halt : ∀ v, ω v v = 0)
    (hnd : ∀ v, (∀ u, ω u v = 0) → v = 0) {Γ : Type} [Group Γ] [Finite Γ]
    (ρ : Γ →* (V ≃ₗ[F] V)) (hρ : ∀ g, ρ g = 1 → g = 1)
    (hω : ∀ g x y, ω (ρ g x) (ρ g y) = ω x y) {k : ℕ} (hk : finrank F V = 2 * k) :
    Nat.card Γ ∣ sysCount (Nat.card F) k := by
  haveI : Finite V := Module.finite_of_finite F
  haveI : Finite (Sys ω k) := Subtype.finite
  obtain ⟨m, h1, h2⟩ := card_sys _ V ω halt hnd rfl
  obtain rfl : m = k := by omega
  letI : MulAction Γ (Sys ω m) :=
    { smul := fun g s ↦ ⟨(fun i ↦ ρ g (s.1.1 i), fun i ↦ ρ g (s.1.2 i)), fun i j ↦ by
        simp only [hω]; exact s.2 i j⟩
      one_smul := fun s ↦ Subtype.ext (Prod.ext
        (funext fun i ↦ by change ρ 1 (s.1.1 i) = _; rw [map_one]; rfl)
        (funext fun i ↦ by change ρ 1 (s.1.2 i) = _; rw [map_one]; rfl))
      mul_smul := fun g h s ↦ Subtype.ext (Prod.ext
        (funext fun i ↦ by change ρ (g * h) (s.1.1 i) = ρ g (ρ h _); rw [map_mul]; rfl)
        (funext fun i ↦ by change ρ (g * h) (s.1.2 i) = ρ g (ρ h _); rw [map_mul]; rfl)) }
  rw [← h2]
  refine card_dvd_of_free fun g s hs ↦ hρ g (LinearEquiv.ext fun v ↦ ?_)
  have hsp := fam_span halt s hk
  have h3 : ∀ p, ρ g (fam s p) = fam s p := by
    rintro (i | i)
    · exact congrArg (fun t : Sys ω m ↦ t.1.1 i) hs
    · exact congrArg (fun t : Sys ω m ↦ t.1.2 i) hs
  have hv : v ∈ Submodule.span F (Set.range (fam s)) := by rw [hsp]; trivial
  induction hv using Submodule.span_induction with
  | mem x hx => obtain ⟨p, rfl⟩ := hx; exact h3 p
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy]; rfl
  | smul a x _ hx => rw [map_smul, hx]; rfl

omit [Finite F] [CharP F 2] in
theorem one_of_parts {T g : V ≃ₗ[F] V} (hc : IsCompl (comS T) (fixS T))
    (h1 : ∀ v ∈ comS T, g v = v) (h2 : ∀ v ∈ fixS T, g v = v) : g = 1 := by
  refine LinearEquiv.ext fun v ↦ ?_
  obtain ⟨m, hm, w, hw, rfl⟩ := Submodule.mem_sup.1
    (show v ∈ comS T ⊔ fixS T by rw [hc.sup_eq_top]; trivial)
  rw [map_add, h1 m hm, h2 w hw]; rfl

theorem cent_symp {ω : V →ₗ[F] V →ₗ[F] F} (halt : ∀ v, ω v v = 0)
    (hnd : ∀ v, (∀ u, ω u v = 0) → v = 0) {Γ : Type} [Group Γ] [Finite Γ]
    (ρ : Γ →* (V ≃ₗ[F] V)) (hρ : Function.Injective ρ)
    (hω : ∀ g x y, ω (ρ g x) (ρ g y) = ω x y) (x : Γ)
    (hx : ∀ g, Commute x g) {u : ℕ} (hu : u.Prime) (huF : (u : F) ≠ 0) (hxu : x ^ u = 1)
    {e : ℕ} (he : orderOf (Nat.card F : ZMod u) = e) (he0 : e ≠ 0)
    (hdim : finrank F (comS (ρ x)) = Nat.lcm 2 e) {k : ℕ}
    (hk : finrank F V = Nat.lcm 2 e + 2 * k) :
    Nat.card Γ ∣ cycOrder (Nat.card F) e * sysCount (Nat.card F) k := by
  obtain ⟨Δ, h1, h2⟩ := cent_core halt hnd ρ hω x hx hu huF hxu he he0 hdim
  have hT : ρ x ^ u = 1 := by rw [← map_pow, hxu, map_one]
  have hc := isCompl_fix_com huF hT
  refine h1.trans (Nat.mul_dvd_mul_left _ ?_)
  refine card_dvd_sys (V := fixS (ρ x)) (ω := restr ω (fixS (ρ x))) (fun v ↦ halt _)
    (nd_parts halt hnd (hω x) hc).2
    ((resHom ρ (fixS (ρ x)) fun g ↦ (stable_parts (commute_map ρ hx g)).2).comp Δ.subtype)
    (fun g hg ↦ Subtype.ext (hρ ?_)) (fun g a b ↦ hω g a b) ?_
  · rw [Subgroup.coe_one, map_one]
    exact one_of_parts hc (h2 g g.2) fun v hv ↦
      congrArg Subtype.val (LinearEquiv.congr_fun hg ⟨v, hv⟩)
  · have := Submodule.finrank_add_eq_of_isCompl hc
    omega

/-- The type of a form: the sign of the Gauss sum. -/
theorem exists_sign (Q : QuadraticForm F V) (hnd : ∀ x, (∀ y, QuadraticMap.polar Q x y = 0) → x = 0)
    {ψ : AddChar F ℤ} {c : F} (hc : ψ c ≠ 1) {k : ℕ} (hk : finrank F V = 2 * k) :
    ∃ δ : ℤ, (δ = 1 ∨ δ = -1) ∧ gs ψ Q = δ * (Nat.card F : ℤ) ^ k := by
  haveI : Finite V := Module.finite_of_finite F
  have h1 := gs_sq Q hc hnd
  rw [Module.natCard_eq_pow_finrank (K := F), hk, mul_comm, pow_mul] at h1
  push_cast at h1
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h | h
  · exact ⟨1, .inl rfl, by rw [h, one_mul]⟩
  · exact ⟨-1, .inr rfl, by rw [h]; ring⟩

/-- The order of a transvection-free group of isometries of a form of given type. -/
theorem card_dvd_omega (Q : QuadraticForm F V)
    (hnd : ∀ x, (∀ y, QuadraticMap.polar Q x y = 0) → x = 0)
    {ψ : AddChar F ℤ} {c : F} (hc : ψ c ≠ 1) {k : ℕ} (hk : finrank F V = 2 * k) {δ : ℤ}
    (hδ : δ = 1 ∨ δ = -1) (hgs : gs ψ Q = δ * (Nat.card F : ℤ) ^ k) {Γ : Type} [Group Γ] [Finite Γ]
    (ρ : Γ →* (V ≃ₗ[F] V)) (hρ : Function.Injective ρ) (hQ : ∀ s x, Q (ρ s x) = Q x)
    (hT : ∀ s v, Q v = 1 → ¬ ∀ x, ρ s x = x + QuadraticMap.polar Q x v • v) :
    Nat.card Γ ∣ omegaOrder (δ = 1) (Nat.card F) k := by
  haveI : Finite V := Module.finite_of_finite F
  rcases k with _ | k
  · have hsub : Subsingleton V := Module.finrank_zero_iff.1 (by simpa using hk)
    have : Subsingleton Γ := ⟨fun a b ↦ hρ (LinearEquiv.ext fun v ↦ Subsingleton.elim _ _)⟩
    simp [omegaOrder]
  · have h1 := card_value Q hc (one_ne_zero (α := F))
    rw [hgs, Module.natCard_eq_pow_finrank (K := F) (V := V), hk] at h1
    push_cast at h1
    rw [← omega_card Finite.one_lt_card hδ h1]
    exact card_isometries Q hnd (by omega) ρ hρ hQ hT

theorem cent_orth (Q : QuadraticForm F V)
    (hnd : ∀ x, (∀ y, QuadraticMap.polar Q x y = 0) → x = 0)
    {ψ : AddChar F ℤ} {c : F} (hc : ψ c ≠ 1) {n : ℕ} (hn : finrank F V = 2 * n) {δ : ℤ}
    (hδ : δ = 1 ∨ δ = -1) (hgs : gs ψ Q = δ * (Nat.card F : ℤ) ^ n) {Γ : Type} [Group Γ] [Finite Γ]
    (ρ : Γ →* (V ≃ₗ[F] V)) (hρ : Function.Injective ρ) (hQ : ∀ s x, Q (ρ s x) = Q x)
    (hT : ∀ s v, Q v = 1 → ¬ ∀ x, ρ s x = x + QuadraticMap.polar Q x v • v) (x : Γ)
    (hx : ∀ g, Commute x g) {u : ℕ} (hu : u.Prime) (huF : (u : F) ≠ 0) (hxu : x ^ u = 1)
    {e : ℕ} (he : orderOf (Nat.card F : ZMod u) = e) (he0 : e ≠ 0)
    (hdim : finrank F (comS (ρ x)) = Nat.lcm 2 e) :
    Nat.card Γ ∣ cycOrder (Nat.card F) e *
      omegaOrder (δ * (if Even e then -1 else 1) = 1) (Nat.card F) (n - Nat.lcm 2 e / 2) := by
  haveI : Finite V := Module.finite_of_finite F
  have hinv : ∀ g a b, pf Q (ρ g a) (ρ g b) = pf Q a b := fun s x y ↦ by
    simp only [pf_apply, QuadraticMap.polar, ← map_add, hQ]
  have halt := pf_alt Q
  have hnd' := pf_nd Q hnd
  obtain ⟨Δ, h1, h2⟩ := cent_core halt hnd' ρ hinv x hx hu huF hxu he he0 hdim
  have hTT : ρ x ^ u = 1 := by rw [← map_pow, hxu, map_one]
  have hcp := isCompl_fix_com huF hTT
  refine h1.trans (Nat.mul_dvd_mul_left _ ?_)
  obtain ⟨l, hl⟩ : 2 ∣ Nat.lcm 2 e := Nat.dvd_lcm_left _ _
  have hsum := Submodule.finrank_add_eq_of_isCompl hcp
  rw [hdim, hn, hl] at hsum
  rw [hl, Nat.mul_div_cancel_left _ two_pos]
  set M := comS (ρ x) with hM
  set W := fixS (ρ x) with hW
  obtain ⟨n1, n2⟩ := nd_parts halt hnd' (hinv x) hcp
  have ndM : ∀ a : M, (∀ b, QuadraticMap.polar (Q.comp M.subtype) a b = 0) → a = 0 := fun a h ↦
    n1 a fun b ↦ by
      rw [restr_apply, pf_comm, pf_apply]
      have := h b
      simpa [QuadraticMap.polar] using this
  have ndW : ∀ a : W, (∀ b, QuadraticMap.polar (Q.comp W.subtype) a b = 0) → a = 0 := fun a h ↦
    n2 a fun b ↦ by
      rw [restr_apply, pf_comm, pf_apply]
      have := h b
      simpa [QuadraticMap.polar] using this
  -- the types
  obtain ⟨δM, hδM, hgM⟩ := exists_sign (Q.comp M.subtype) ndM hc (k := l) (by rw [hdim, hl])
  obtain ⟨δW, hδW, hgW⟩ := exists_sign (Q.comp W.subtype) ndW hc (k := n - l) (by omega)
  have hprod : gs ψ Q = gs ψ (Q.comp M.subtype) * gs ψ (Q.comp W.subtype) :=
    gs_prod ψ (Submodule.prodEquivOfIsCompl M W hcp).toEquiv fun a b ↦ by
      change Q ((a : V) + b) = Q a + Q b
      rw [Q_add, com_fix_orth (hinv x) a.2 b.2, add_zero]
  have hq0 : (Nat.card F : ℤ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have h3 : δ = δM * δW := by
    rw [hgs, hgM, hgW] at hprod
    have h4 : (Nat.card F : ℤ) ^ n = (Nat.card F : ℤ) ^ l * (Nat.card F : ℤ) ^ (n - l) := by
      rw [← pow_add]; congr 1; omega
    refine mul_right_cancel₀ (pow_ne_zero n hq0) ?_
    rw [hprod, h4]; ring
  have hu2 : u ≠ 2 := by rintro rfl; exact huF (by exact_mod_cast CharTwo.two_eq_zero (R := F))
  haveI := Fact.mk hu
  have hneg : (-1 : ZMod u) ≠ 1 := by
    haveI : Fact (2 < u) := ⟨by have := hu.two_le; omega⟩
    exact ZMod.neg_one_ne_one
  have h5 : δM = if Even e then -1 else 1 := by
    have h6 := gs_modEq (Q.comp M.subtype) ψ hu
      (resHom ρ M (fun g ↦ (stable_parts (commute_map ρ hx g)).1) x)
      (by rw [← map_pow, hxu, map_one])
      (fun v hv ↦ Subtype.ext (Submodule.disjoint_def.1 hcp.disjoint _ v.2
        (mem_fixS.2 (congrArg Subtype.val hv)))) (fun v ↦ hQ _ _)
    rw [hgM] at h6
    have h7 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h6
    push_cast at h7
    have hqe : (Nat.card F : ZMod u) ^ e = 1 := he ▸ pow_orderOf_eq_one _
    split_ifs with hev
    · rw [Nat.lcm_eq_right hev.two_dvd] at hl
      have h8 : (Nat.card F : ZMod u) ^ l = -1 := by
        have h5 : (Nat.card F : ZMod u) ^ l * (Nat.card F : ZMod u) ^ l = 1 := by
          rw [← pow_add, ← two_mul, ← hl, hqe]
        rcases mul_self_eq_one_iff.1 h5 with h6 | h6
        · have := Nat.le_of_dvd (by omega) (he ▸ orderOf_dvd_of_pow_eq_one h6)
          omega
        · exact h6
      rcases hδM with h | h
      · exfalso
        rw [h, h8] at h7
        push_cast at h7
        exact hneg (by linear_combination h7)
      · exact h
    · have hodd := Nat.not_even_iff_odd.1 hev
      rw [(Nat.coprime_two_left.2 hodd).lcm_eq_mul] at hl
      obtain rfl : e = l := by omega
      rcases hδM with h | h
      · exact h
      · exfalso
        rw [h, hqe] at h7
        push_cast at h7
        exact hneg (by linear_combination h7)
  have h8 : δW = δ * (if Even e then -1 else 1) := by
    rw [h3, h5]; split_ifs <;> ring
  rw [← h8]
  refine card_dvd_omega (V := W) (Q.comp W.subtype) ndW hc (by omega) hδW hgW
    ((resHom ρ W fun g ↦ (stable_parts (commute_map ρ hx g)).2).comp Δ.subtype) ?_
    (fun g v ↦ hQ _ _) ?_
  · rw [injective_iff_map_eq_one]
    intro g hg
    refine Subtype.ext (hρ ?_)
    rw [Subgroup.coe_one, map_one]
    exact one_of_parts hcp (h2 g g.2) fun v hv ↦
      congrArg Subtype.val (LinearEquiv.congr_fun hg ⟨v, hv⟩)
  · intro g v hv ht
    refine hT g v hv fun y ↦ ?_
    obtain ⟨m, hm, w, hw, rfl⟩ := Submodule.mem_sup.1
      (show y ∈ M ⊔ W by rw [hcp.sup_eq_top]; trivial)
    have h9 : ρ g w = w + QuadraticMap.polar Q w v • (v : V) := by
      have h10 := congrArg Subtype.val (ht ⟨w, hw⟩)
      refine h10.trans ?_
      simp [QuadraticMap.polar]
    rw [map_add, h2 g g.2 m hm, h9, ← pf_apply, ← pf_apply, map_add, LinearMap.add_apply,
      com_fix_orth (hinv x) hm v.2, zero_add, add_assoc]

end Kourovka.Blueprint.Quad
