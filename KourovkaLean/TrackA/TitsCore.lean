import KourovkaLean.TrackA.TorusWeyl
import KourovkaLean.TrackA.TorusRank

/-!
# Lemma I.7: rank at most 4, `|T^F| = 13`, `|C^F| = 13`

`H` stands for the ambient group of type `F₄`, `F` for its Steinberg map, `F²` is the entrywise
squaring map.
-/

namespace Kourovka.Blueprint

open Subgroup Allowed

set_option maxRecDepth 100000

variable {p : ℕ} [hp : Fact p.Prime] {N : ℕ}

local notation "k" => AlgebraicClosure (ZMod p)

theorem stable_iff {T H : Subgroup (GL (Fin N) k)} {F : H →* H} (hTH : T ≤ H) :
    IsStable F T ↔ (∀ x (hx : x ∈ T), (F ⟨x, hTH hx⟩ : GL (Fin N) k) ∈ T) ∧
      ∀ x (_ : x ∈ T), ∃ (z : GL (Fin N) k) (hz : z ∈ T), (F ⟨z, hTH hz⟩ : GL (Fin N) k) = x := by
  constructor
  · intro h
    refine ⟨IsStable.mem h hTH, fun x hx ↦ ?_⟩
    have h1 : (⟨x, hTH hx⟩ : H) ∈ (T.subgroupOf H).map F := by
      rw [show (T.subgroupOf H).map F = T.subgroupOf H from h]; exact mem_subgroupOf.2 hx
    obtain ⟨z, hz, h2⟩ := h1
    exact ⟨z, hz, congrArg Subtype.val h2⟩
  · rintro ⟨h1, h2⟩
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact mem_subgroupOf.2 (h1 z hz)
    · intro hx
      obtain ⟨z, hz, h3⟩ := h2 x hx
      exact ⟨⟨z, hTH hz⟩, hz, Subtype.ext h3⟩

theorem stable_iter {T H : Subgroup (GL (Fin N) k)} {F : H →* H} (h : IsStable F T) (n : ℕ) :
    IsStable (iter F n) T := by
  induction n with
  | zero => exact Subgroup.map_id _
  | succ n ih =>
    change (T.subgroupOf H).map (F.comp (iter F n)) = _
    rw [← Subgroup.map_map, show (T.subgroupOf H).map (iter F n) = T.subgroupOf H from ih]
    exact h

theorem iterate_two_mul {H : Subgroup (GL (Fin N) k)} {F : H →* H}
    (hF2 : ∀ x : H, ((F (F x) : H) : GL (Fin N) k) = frobGL 1 (x : GL (Fin N) k)) (b : ℕ) (x : H) :
    ((⇑F)^[2 * b] x : GL (Fin N) k) = frobGL b (x : GL (Fin N) k) := by
  induction b with
  | zero => rw [mul_zero, frobGL_zero]; rfl
  | succ b ih =>
    rw [Nat.mul_succ, add_comm (2 * b), Function.iterate_add_apply, add_comm b, frobGL_add, ← ih]
    exact hF2 _

/-- A maximal torus of `H` stable under `F` has rank at most 4, if `|H^{F⁵}| = |²F₄(32)|`. -/
theorem rank_le_four (hL : Ext_LangSteinberg) (hTC : Ext_TorusCount)
    (hTP : Ext_TorusParametrization) (hTO : Ext_TorusOrder) (hp2 : p = 2)
    {H : Subgroup (GL (Fin N) k)} {F : H →* H} (hH : IsConnReductive H) (hF : IsSteinberg p F)
    (hF2 : ∀ x : H, ((F (F x) : H) : GL (Fin N) k) = frobGL 1 (x : GL (Fin N) k))
    (hcen : ∀ T₀, IsMaxTorus T₀ H → ∀ u ∈ H, (∀ t ∈ T₀, u * t = t * u) → u ∈ T₀)
    (h5 : Nat.card (fixedPts (iter F 5)) = lieOrder (.reeF4 2))
    {T : Subgroup (GL (Fin N) k)} (hT : IsMaxTorus T H) (hTF : IsStable F T) {r : ℕ}
    (hr : IsRank T r) : r ≤ 4 := by
  classical
  have hF5 := steinberg_iter hF (show 1 ≤ 5 by norm_num)
  obtain ⟨s, hs1, hs2, hs3⟩ := torus_sum hL hTC hTP hH hF5 hcen
  have hsq : Real.sqrt 32 ^ 2 = 32 := Real.sq_sqrt (by norm_num)
  have hs5 : (5 : ℝ) ≤ Real.sqrt 32 := Real.le_sqrt_of_sq_le (by norm_num)
  have low : ∀ S ∈ s, (4 : ℝ) ^ r ≤ (Nat.card ↥(fixedPts (iter F 5) ⊓ S) : ℝ) := by
    intro S hS
    obtain ⟨T', hT', hT'F, rfl⟩ := hs2 S hS
    have hm := IsStable.mem hT'F hT'.2.1
    rw [card_fixedIn hT'.2.1 hm]
    obtain ⟨r', hr', h1, -⟩ := torus_bounds hTO hT'.1 (steinberg_restr hF5 hT'.2.1 hm)
      (n := 2) (m := 5) (by norm_num) (by norm_num) (fun t ↦ by
        rw [restr_iterate, show ⇑(iter F 5) = (⇑F)^[5] from funext (iter_apply F 5),
          ← Function.iterate_mul]
        exact iterate_two_mul hF2 5 _) (ρ := Real.sqrt 32) (by linarith)
      (by rw [hsq, hp2]; norm_num)
    -- `T'` is conjugate to `T`
    obtain ⟨g, hg⟩ := ((hTP p N H (iter F 5) hH hF5).2 T hT (stable_iter hTF 5)).1 T' hT' hT'F
    have h2 : T' = cj (g : GL (Fin N) k) T := by
      ext x
      constructor
      · intro hx
        have h3 : (⟨x, hT'.2.1 hx⟩ : H) ∈ cj g (T.subgroupOf H) := by
          change _ ∈ (T.subgroupOf H).map (MulAut.conj g).toMonoidHom
          rw [← hg]; exact mem_subgroupOf.2 hx
        have h4 : g⁻¹ * ⟨x, hT'.2.1 hx⟩ * g ∈ T.subgroupOf H := mem_cj.1 h3
        exact mem_cj.2 h4
      · intro hx
        have hxH : x ∈ H := (maxTorus_cj hT g.2).2.1 hx
        have h3 : (⟨x, hxH⟩ : H) ∈ T'.subgroupOf H := by
          have h5 : (g : GL (Fin N) k)⁻¹ * x * g ∈ T := mem_cj.1 hx
          have h4 : g⁻¹ * ⟨x, hxH⟩ * g ∈ T.subgroupOf H := h5
          rw [hg]; exact mem_cj.2 h4
        exact h3
    obtain rfl : r = r' := (h2 ▸ hr.cj (g : GL (Fin N) k)).unique hr'
    exact (pow_le_pow_left₀ (by norm_num) (by linarith) _).trans h1
  have h60 : (2 ^ 60) ^ 2 ≤ s.card := by
    have h1 : 2 ^ 60 ∣ lieOrder (.reeF4 2) := by decide +kernel
    rw [hs1, h5, hp2]
    refine Nat.pow_le_pow_left (Nat.pow_le_pow_right two_pos ?_) 2
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by decide +kernel)).1 h1
  have hsum : (s.card : ℝ) * 4 ^ r ≤ (lieOrder (.reeF4 2) : ℝ) := by
    rw [← h5, ← hs3]
    push_cast
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum low
  have hsum' : s.card * 4 ^ r ≤ lieOrder (.reeF4 2) := by exact_mod_cast hsum
  by_contra hr5
  have h2 : (2 ^ 60) ^ 2 * 4 ^ 5 ≤ s.card * 4 ^ r :=
    Nat.mul_le_mul h60 (Nat.pow_le_pow_right (by norm_num) (by omega))
  exact absurd (h2.trans hsum') (by decide +kernel)

/-- **The count.** An element `y ≠ 1` of `H^F` of 13-power order has `|C_H(y)^F| = 13`. -/
theorem card_centralizer_13 (hL : Ext_LangSteinberg) (hU : Ext_UnipotentCount)
    (hTC : Ext_TorusCount) (hTP : Ext_TorusParametrization) (hTO : Ext_TorusOrder) (hp2 : p = 2)
    {H : Subgroup (GL (Fin N) k)} {F : H →* H} (hF : IsSteinberg p F)
    (hss : ∀ s ∈ H, IsSemisimpleElt s → IsConnReductive (centralizer {s} ⊓ H) ∧
      ∀ T, IsMaxTorus T (centralizer {s} ⊓ H) → s ∈ T ∧ IsMaxTorus T H)
    (hfr : ∀ g ∈ H, frobGL 1 g ∈ H)
    (hF2 : ∀ x : H, ((F (F x) : H) : GL (Fin N) k) = frobGL 1 (x : GL (Fin N) k))
    (h5 : Nat.card (fixedPts (iter F 5)) = lieOrder (.reeF4 2)) {y : H} (hy : F y = y) {j : ℕ}
    (hyj : y ^ 13 ^ j = 1) (hy1 : y ≠ 1) :
    Nat.card ↥(fixedPts F ⊓ centralizer {y}) = 13 := by
  classical
  have hH : IsConnReductive H := by
    have h1 := (hss 1 H.one_mem ⟨1, fun t ht ↦ by
      rw [zpowers_one_eq_bot, mem_bot] at ht
      rw [ht]; simpa using Matrix.isDiag_one⟩).1
    have h2 : centralizer {(1 : GL (Fin N) k)} ⊓ H = H := by
      ext x; rw [mem_cen]; simp
    rwa [h2] at h1
  have hcen := fun T₀ (h0 : IsMaxTorus T₀ H) ↦ centralizer_torus hU hTC hTP hss hfr h0
  have h13 : Nat.Prime 13 := by norm_num
  have hyss : IsSemisimpleElt (y : GL (Fin N) k) := by
    refine semisimple_of_pow (n := 13 ^ j) (fun h ↦ ?_) _ (by
      have := congrArg (Subtype.val : H → GL (Fin N) k) hyj
      simpa using this)
    have := (Nat.prime_dvd_prime_iff_eq hp.out h13).1 (hp.out.dvd_of_dvd_pow h)
    omega
  obtain ⟨hC, hCT⟩ := hss y y.2 hyss
  set C := centralizer {(y : GL (Fin N) k)} ⊓ H with hCd
  have hCH : C ≤ H := inf_le_right
  have hyC : (y : GL (Fin N) k) ∈ C := mem_cen.2 ⟨rfl, y.2⟩
  have hFC : ∀ x (hx : x ∈ C), (F ⟨x, hCH hx⟩ : GL (Fin N) k) ∈ C := by
    intro x hx
    refine mem_cen.2 ⟨?_, (F _).2⟩
    have h1 : (⟨x, hCH hx⟩ : H) * y = y * ⟨x, hCH hx⟩ := Subtype.ext (mem_cen.1 hx).1
    have h2 := congrArg F h1
    rw [map_mul, map_mul, hy] at h2
    exact congrArg (Subtype.val : H → GL (Fin N) k) h2
  have hFCs := steinberg_restr hF hCH hFC
  set F' := restr F hCH hFC with hF'
  have hcenC : ∀ T₀, IsMaxTorus T₀ C → ∀ u ∈ C, (∀ t ∈ T₀, u * t = t * u) → u ∈ T₀ :=
    fun T₀ h0 u hu ↦ hcen T₀ (hCT T₀ h0).2 u (hCH hu)
  obtain ⟨s, hs1, hs2, hs3⟩ := torus_sum hL hTC hTP hC hFCs hcenC
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2l : (1 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hs2u : Real.sqrt 2 < 17 / 12 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hF'2 : ∀ x : C, ((F' (F' x) : C) : GL (Fin N) k) = frobGL 1 (x : GL (Fin N) k) := fun x ↦
    hF2 ⟨x, hCH x.2⟩
  have hT13 : ∀ S ∈ s, Nat.card ↥(fixedPts F' ⊓ S) = 13 := by
    intro S hS
    obtain ⟨T, hT, hTF, rfl⟩ := hs2 S hS
    obtain ⟨hyT, hTH⟩ := hCT T hT
    have hm := IsStable.mem hTF hT.2.1
    have hTF' : IsStable F T := by
      obtain ⟨a1, a2⟩ := (stable_iff hT.2.1).1 hTF
      exact (stable_iff hTH.2.1).2 ⟨a1, a2⟩
    rw [card_fixedIn hT.2.1 hm]
    have hst := steinberg_restr hFCs hT.2.1 hm
    obtain ⟨r, hr, -, h1⟩ := torus_bounds hTO hT.1 hst (n := 2) (m := 1) (by norm_num) le_rfl
      (fun t ↦ by rw [restr_iterate]; exact hF'2 _) (ρ := Real.sqrt 2) hs2l
      (by rw [hsq, hp2]; norm_num)
    have hr4 := rank_le_four hL hTC hTP hTO hp2 hH hF hF2 hcen h5 hTH hTF' hr
    set FT := restr F' hT.2.1 hm with hFT
    haveI := finite_fixedPts hst
    have h34 : Nat.card (fixedPts FT) < 34 := by
      have h2 : (Real.sqrt 2 + 1) ^ r ≤ (Real.sqrt 2 + 1) ^ 4 :=
        pow_le_pow_right₀ (by linarith) hr4
      have h3 : (Real.sqrt 2 + 1) ^ 4 = 17 + 12 * Real.sqrt 2 := by
        have : (Real.sqrt 2 + 1) ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 + 4 * Real.sqrt 2 * Real.sqrt 2 ^ 2 +
          6 * Real.sqrt 2 ^ 2 + 4 * Real.sqrt 2 + 1 := by ring
        rw [this, hsq]; ring
      have h4 : (Nat.card (fixedPts FT) : ℝ) < 34 := by linarith
      exact_mod_cast h4
    -- `y ∈ T^F`
    have hyF : (⟨y, hyT⟩ : T) ∈ fixedPts FT :=
      Subtype.ext (congrArg (Subtype.val : H → GL (Fin N) k) hy)
    have h13d : 13 ∣ Nat.card (fixedPts FT) := by
      let z : fixedPts FT := ⟨⟨y, hyT⟩, hyF⟩
      have h2 : z ^ 13 ^ j = 1 := Subtype.ext (Subtype.ext (by
        have := congrArg (Subtype.val : H → GL (Fin N) k) hyj
        simpa [z] using this))
      have h3 : orderOf z ≠ 1 := by
        intro h
        apply hy1
        have h4 := congrArg (fun z : fixedPts FT ↦ ((z : T) : GL (Fin N) k)) (orderOf_eq_one_iff.1 h)
        exact Subtype.ext h4
      obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow h13).1 (orderOf_dvd_of_pow_eq_one h2)
      have hi0 : i ≠ 0 := by rintro rfl; exact h3 (by rw [hi, pow_zero])
      exact ((dvd_pow_self 13 hi0).trans hi.symm.dvd).trans (orderOf_dvd_natCard z)
    have hodd : ¬ 2 ∣ Nat.card (fixedPts FT) := by
      intro h
      haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := fixedPts FT) 2 h
      have h2 : ((z : T) : GL (Fin N) k) ^ p = 1 := by
        have h3 : z ^ 2 = 1 := by rw [← hz]; exact pow_orderOf_eq_one z
        exact (congrArg (fun m ↦ ((z : T) : GL (Fin N) k) ^ m) hp2).trans
          (congrArg (fun z : fixedPts FT ↦ ((z : T) : GL (Fin N) k)) h3)
      have h4 := no_p_element hT.1.2 (z : T).2 h2
      have h5 : z = 1 := Subtype.ext (Subtype.ext h4)
      rw [h5, orderOf_one] at hz
      norm_num at hz
    have hpos : 0 < Nat.card (fixedPts FT) := Nat.card_pos
    omega
  have e2 : ∀ n : ℕ, (p ^ n.factorization p) ^ 2 = (2 ^ n.factorization 2) ^ 2 := fun n ↦ by rw [hp2]
  rw [Finset.sum_congr rfl hT13, Finset.sum_const, smul_eq_mul, hs1, e2] at hs3
  have hcard : Nat.card (fixedPts F') = 13 := by
    set n := Nat.card (fixedPts F')
    set v := n.factorization 2 with hv
    have h1 : v = 2 * v := by
      conv_lhs => rw [hv, ← hs3, ← pow_mul, Nat.factorization_mul (by positivity) (by norm_num),
        Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ 13 by norm_num)]
      omega
    have h2 : v = 0 := by omega
    rw [h2] at hs3; omega
  rw [← hcard]
  exact Nat.card_congr
    { toFun := fun x ↦ ⟨⟨(x : H), mem_cen.2
        ⟨congrArg (Subtype.val : H → GL (Fin N) k) (mem_centralizer_singleton_iff.1 x.2.2), (x : H).2⟩⟩,
        Subtype.ext (congrArg (Subtype.val : H → GL (Fin N) k) x.2.1)⟩
      invFun := fun x ↦ ⟨⟨(x : C), hCH x.1.2⟩,
        Subtype.ext (congrArg (Subtype.val : C → GL (Fin N) k) x.2),
        mem_centralizer_singleton_iff.2 (Subtype.ext (mem_cen.1 x.1.2).1)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

end Kourovka.Blueprint
