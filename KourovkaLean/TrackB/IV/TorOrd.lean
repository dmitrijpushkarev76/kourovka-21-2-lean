import KourovkaLean.TrackB.IV.TorSum
import KourovkaLean.TrackB.IV.CycChar
import KourovkaLean.TrackB.IV.PowerNum
import KourovkaLean.TrackB.IV.Zsig
import KourovkaLean.TrackB.IV.Ident

/-!
# The orders `|T^F|` (`IV_torus_order`, `IV_torus_ree`)
-/

namespace Kourovka.Blueprint.TB4

open Subgroup Allowed
open TauCeti (LieTypeIndex ValidLieTypeIndex GraphTwistedIndex fixedSubgroup)

section
variable {p : ℕ} [hp : Fact p.Prime] {N : ℕ}

local notation "k" => AlgebraicClosure (ZMod p)

/-- The matrix of `F` on the characters: the proof of `torus_bounds` of `TrackA/TorusRank.lean`. -/
theorem torus_matrix (hTO : Ext_TorusOrder) {T : Subgroup (GL (Fin N) k)} (hT : IsTorusSub T)
    {F : T →* T} (hF : IsSteinberg p F) {n m : ℕ}
    (hFn : ∀ t : T, ((⇑F)^[n] t : GL (Fin N) k) = frobGL m (t : GL (Fin N) k)) :
    ∃ (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (a : ℕ), 1 ≤ a ∧ IsRank T r ∧
      Nat.card (fixedPts F) = (A - 1).det.natAbs ∧
        A ^ (n * a) = ((p ^ (m * a) : ℕ) : ℤ) • 1 := by
  classical
  obtain ⟨r, χ, hχ, huniq, A, hA, hcard⟩ := hTO p N T F hT hF
  have hrank : IsRank T r := by
    -- the rank
    let g : Multiplicative (Fin r → ℤ) →* charSub T :=
      { toFun := fun c ↦ ∏ i, (⟨χ i, hχ i⟩ : charSub T) ^ (c.toAdd i)
        map_one' := by simp
        map_mul' := fun a b ↦ by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun i _ ↦ by rw [toAdd_mul, Pi.add_apply, zpow_add] }
    have hg : ∀ c t, ((g c : charSub T) : T →* kˣ) t = ∏ i, χ i t ^ (c.toAdd i) := by
      intro c t
      change ((charSub T).subtype (∏ i, (⟨χ i, hχ i⟩ : charSub T) ^ (c.toAdd i))) t = _
      rw [map_prod, MonoidHom.finsetProd_apply]
      rfl
    refine ⟨MulEquiv.ofBijective g ⟨fun a b hab ↦ ?_, fun ψ ↦ ?_⟩⟩
    · obtain ⟨c, -, hc⟩ := huniq (g a : charSub T) (g a).2
      have h1 := hc a.toAdd fun t ↦ hg a t
      have h2 := hc b.toAdd fun t ↦ by rw [hab]; exact hg b t
      exact Multiplicative.toAdd.injective (h1.trans h2.symm)
    · obtain ⟨c, hc, -⟩ := huniq ψ ψ.2
      exact ⟨Multiplicative.ofAdd c, Subtype.ext (MonoidHom.ext fun t ↦ by rw [hg, hc]; rfl)⟩
  · -- the iterates of `F` on characters
    have hit : ∀ a : ℕ, ∀ i t, χ i ((⇑F)^[a] t) = ∏ j, χ j t ^ (A ^ a) i j := by
      intro a
      induction a with
      | zero =>
        intro i t
        rw [pow_zero, Finset.prod_eq_single i (fun j _ hj ↦ by
          rw [Matrix.one_apply_ne (Ne.symm hj), zpow_zero]) (by simp), Matrix.one_apply_eq, zpow_one]
        rfl
      | succ a ih =>
        intro i t
        rw [Function.iterate_succ_apply, ih]
        simp_rw [hA, ← Finset.prod_zpow]
        rw [Finset.prod_comm]
        refine Finset.prod_congr rfl fun l _ ↦ ?_
        rw [pow_succ, Matrix.mul_apply]
        simp_rw [← zpow_mul]
        rw [← Finset.prod_zpow_eq_zpow_sum]
        exact Finset.prod_congr rfl fun j _ ↦ by rw [mul_comm]
    choose f hf using hχ
    obtain ⟨a, ha, hfix⟩ := exists_frob_fix (p := p)
      (Finset.univ.biUnion fun i ↦ (f i).support.image fun s ↦ (f i).coeff s)
    have hco : ∀ i, ∀ s ∈ (f i).support, (f i).coeff s ^ p ^ (m * a) = (f i).coeff s := by
      intro i s hs
      rw [mul_comm]
      exact pow_iter (hfix _ (Finset.mem_biUnion.2
        ⟨i, Finset.mem_univ _, Finset.mem_image.2 ⟨s, hs, rfl⟩⟩)) m
    have hFa : ∀ (b : ℕ) (t : T), ((⇑F)^[n * b] t : GL (Fin N) k) = frobGL (m * b) (t : GL (Fin N) k) := by
      intro b
      induction b with
      | zero => intro t; rw [mul_zero, mul_zero, frobGL_zero]; rfl
      | succ b ih =>
        intro t
        rw [Nat.mul_succ, Function.iterate_add_apply, ih, hFn, ← frobGL_add, Nat.mul_succ]
    have hpow : ∀ i t, χ i ((⇑F)^[n * a] t) = χ i t ^ p ^ (m * a) := by
      intro i t
      refine Units.ext ?_
      rw [Units.val_pow_eq_pow_val]
      refine (hf i _).trans ?_
      refine Eq.trans ?_ (congrArg (· ^ p ^ (m * a)) (hf i t).symm)
      rw [← eval_frob (f i) (hco i)]
      congr 1
      congr 1
      funext z
      rw [hFa]
      rcases z with z | z
      · rfl
      · change (((frobGL (m * a) (t : GL (Fin N) k))⁻¹ : GL (Fin N) k) :
          Matrix (Fin N) (Fin N) k) z.1 z.2 = _
        rw [← map_inv]; rfl
    have hAa : A ^ (n * a) = ((p ^ (m * a) : ℕ) : ℤ) • 1 := by
      ext i j
      have hψ : IsCharacter (χ i ^ p ^ (m * a)) := by
        exact (charSub T).pow_mem (show χ i ∈ charSub T from ⟨f i, hf i⟩) _
      obtain ⟨c, -, hc⟩ := huniq _ hψ
      have h1 := hc ((A ^ (n * a)) i) fun t ↦ by rw [← hit, hpow]; rfl
      have h2 := hc (Pi.single i ((p ^ (m * a) : ℕ) : ℤ)) fun t ↦ by
        rw [Finset.prod_eq_single i (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj, zpow_zero]) (by simp),
          Pi.single_eq_same, zpow_natCast]; rfl
      rw [h1, ← h2, Matrix.smul_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp
      · rw [Pi.single_eq_of_ne (Ne.symm hij), if_neg hij, smul_zero]
    exact ⟨r, A, a, ha, hrank, hcard, hAa⟩

/-- A torus of rank `r` has `n^r` elements of `n`-torsion for some `n ≥ 3`. -/
theorem torsion_ge (hTO : Ext_TorusOrder) {T : Subgroup (GL (Fin N) k)} (hT : IsTorusSub T) {r : ℕ}
    (hr : IsRank T r) : ∃ n : ℕ, 3 ≤ n ∧ ¬ p ∣ n ∧ n ^ r ≤ Nat.card {t : T // t ^ n = 1} := by
  classical
  obtain ⟨P, hP⟩ := id hT.2
  obtain ⟨m0, hm0, hfix0⟩ := exists_frobGL_fix (p := p) {P}
  obtain ⟨m, hm⟩ : ∃ m, m = m0 * 2 := ⟨_, rfl⟩
  have hfix : frobGL m P = P := by
    have h1 := hfix0 P (by simp)
    rw [hm, mul_two, frobGL_add, h1, h1]
  have hq4 : 4 ≤ p ^ m := by
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ m := Nat.pow_le_pow_right two_pos (by omega)
      _ ≤ p ^ m := Nat.pow_le_pow_left hp.out.two_le m
  have hfr : ∀ t ∈ T, frobGL m t = t ^ p ^ m := by
    intro t ht
    have h1 : P * frobGL m t * P⁻¹ = (P * t * P⁻¹) ^ p ^ m := by
      have h2 : P * frobGL m t * P⁻¹ = frobGL m (P * t * P⁻¹) := by
        rw [map_mul, map_mul, map_inv, hfix]
      rw [h2]
      refine Units.ext (Matrix.ext fun i j ↦ ?_)
      rw [frobGL_apply, Units.val_pow_eq_pow_val, eq_diagonal hP ht, Matrix.diagonal_pow,
        Matrix.diagonal_apply, Matrix.diagonal_apply]
      split_ifs
      · rfl
      · rw [zero_pow (by omega)]
    rw [conj_pow] at h1
    exact mul_left_cancel (mul_right_cancel h1)
  have hcl : ∀ t ∈ T, frobGL m t ∈ T := fun t ht ↦ by rw [hfr t ht]; exact T.pow_mem ht _
  have hm1 : 1 ≤ m := by omega
  obtain ⟨r', hr', h1, -⟩ := torus_bounds hTO hT (steinberg_frobSub T hm1 hcl) (n := 1) (m := m)
    le_rfl hm1 (fun t ↦ rfl) (ρ := (p : ℝ) ^ m) (by
      have : (4 : ℝ) ≤ (p : ℝ) ^ m := by exact_mod_cast hq4
      linarith) (pow_one _)
  obtain rfl := hr'.unique hr
  refine ⟨p ^ m - 1, by omega, fun hd ↦ ?_, ?_⟩
  · have h2 : p ∣ p ^ m := dvd_pow_self _ (by omega)
    have h3 := (Nat.dvd_sub_iff_right (by omega) h2).1 hd
    exact hp.out.one_lt.not_ge (Nat.le_of_dvd one_pos h3)
  · have h2 : Nat.card (fixedPts (frobSub T m hcl)) = Nat.card {t : T // t ^ (p ^ m - 1) = 1} := by
      refine Nat.card_congr (Equiv.subtypeEquivRight fun t ↦ ?_)
      have h3 : t ∈ fixedPts (frobSub T m hcl) ↔ frobGL m (t : GL (Fin N) k) = t :=
        ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩
      rw [h3, hfr t t.2]
      have h4 : (t : GL (Fin N) k) ^ p ^ m = (t : GL (Fin N) k) ^ (p ^ m - 1) * t := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [h4, mul_eq_right]
      exact ⟨fun h ↦ Subtype.ext (by simpa using h), fun h ↦ by simpa using congrArg Subtype.val h⟩
    rw [h2] at h1
    have h5 : ((p ^ m - 1 : ℕ) : ℝ) = (p : ℝ) ^ m - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; rfl
    rw [← h5] at h1
    exact_mod_cast h1
end

section
variable {d : ValidLieTypeIndex} {N : ℕ} {ι : d.AmbientGroup →* GL (Fin N) d.Closure}

/-- The rank of every maximal torus is the rank of `d`. -/
theorem rank_eq (hTO : Ext_TorusOrder) (hTP : Ext_TorusParametrization) (h : Real d N ι)
    (hd : TorusCase d.val) (h0 : IsMaxTorus (d.weightTorus.range.map ι) ι.range)
    {T : Subgroup (GL (Fin N) d.Closure)} (hT : IsMaxTorus T ι.range) {r : ℕ} (hr : IsRank T r) :
    r = d.rank := by
  classical
  obtain ⟨g, hg⟩ := maxTorus_conj h.cen h.fr hTP h.red h0 hT
  have hS : IsRank (d.weightTorus.range.map ι) r := hg ▸ hr.cj _
  let φ : (Fin d.rank → d.Closureˣ) →* GL (Fin N) d.Closure := ι.comp d.weightTorus
  have hφ : Function.Injective φ := h.inj.comp (weightTorus_inj d hd)
  have hφS : φ.range = d.weightTorus.range.map ι := by rw [MonoidHom.range_comp]
  obtain ⟨n, hn3, hpn, hge⟩ := torsion_ge hTO h0.1 hS
  have hn0 : n ≠ 0 := by omega
  haveI : NeZero n := ⟨hn0⟩
  haveI : NeZero ((n : ℕ) : d.Closure) :=
    ⟨fun h ↦ hpn ((CharP.cast_eq_zero_iff d.Closure d.val.characteristic n).1 h)⟩
  obtain ⟨hfin, hle⟩ := torsion_le h0.1.2 hS hn0
  haveI := hfin
  have hcard : Nat.card (Fin d.rank → rootsOfUnity n d.Closure) = n ^ d.rank := by
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin d.rank), Fintype.card_fin,
      HasEnoughRootsOfUnity.natCard_rootsOfUnity]
  let e : (Fin d.rank → rootsOfUnity n d.Closure) →
      {t : ↥(d.weightTorus.range.map ι) // t ^ n = 1} := fun s ↦
    ⟨⟨φ fun i ↦ (s i : d.Closureˣ), hφS ▸ ⟨_, rfl⟩⟩, by
      refine Subtype.ext ?_
      rw [SubmonoidClass.coe_pow, ← map_pow]
      refine (congrArg φ (funext fun i ↦ ?_)).trans (map_one φ)
      exact (mem_rootsOfUnity n _).1 (s i).2⟩
  have he : Function.Bijective e := by
    refine ⟨fun s u h1 ↦ ?_, ?_⟩
    · have h2 := hφ (congrArg (fun z ↦ ((z.1 : ↥(d.weightTorus.range.map ι)) : GL (Fin N) d.Closure)) h1)
      exact funext fun i ↦ Subtype.ext (congrFun h2 i)
    · rintro ⟨⟨t, ht⟩, htn⟩
      obtain ⟨s, hs⟩ : t ∈ φ.range := hφS ▸ ht
      have h2 : s ^ n = 1 := hφ (by
        rw [map_pow, hs, map_one]; exact congrArg Subtype.val htn)
      exact ⟨fun i ↦ ⟨s i, (mem_rootsOfUnity n _).2 (congrFun h2 i)⟩, Subtype.ext (Subtype.ext hs)⟩
  rw [← Nat.card_congr (Equiv.ofBijective e he), hcard] at hge hle
  exact le_antisymm ((Nat.pow_le_pow_iff_right (by omega)).1 hge)
    ((Nat.pow_le_pow_iff_right (by omega)).1 hle)

/-- `|T^F| = |det(A - 1)|` with an integral matrix `A` of size `rank d`. -/
theorem stable_data (hTO : Ext_TorusOrder) (hTP : Ext_TorusParametrization) (h : Real d N ι)
    (hd : TorusCase d.val) (h0 : IsMaxTorus (d.weightTorus.range.map ι) ι.range)
    {T : Subgroup d.AmbientGroup} (hT : IsMaxTorus (T.map ι) ι.range) (hTs : T.map d.steinberg = T)
    {n m : ℕ} (hnm : ∀ g, (⇑d.steinberg)^[n] g = (⇑d.primeFrobenius)^[m] g) :
    ∃ (A : Matrix (Fin d.rank) (Fin d.rank) ℤ) (a : ℕ), 1 ≤ a ∧
      Nat.card (ambientFixed d T) = (A - 1).det.natAbs ∧
        A ^ (n * a) = ((d.val.characteristic ^ (m * a) : ℕ) : ℤ) • 1 := by
  obtain ⟨F, hF, hFι⟩ := h.stein
  have hTH : T.map ι ≤ ι.range := hT.2.1
  have hcl : ∀ x (hx : x ∈ T.map ι), (F ⟨x, hTH hx⟩ : GL (Fin N) d.Closure) ∈ T.map ι := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨d.steinberg t, hTs ▸ mem_map_of_mem _ ht, (hFι t).symm⟩
  have hF1 := steinberg_restr hF hTH hcl
  have hit : ∀ i g, ((⇑F)^[i] ⟨ι g, g, rfl⟩ : ι.range) = ⟨ι ((⇑d.steinberg)^[i] g), _, rfl⟩ := by
    intro i
    induction i with
    | zero => intro g; rfl
    | succ i ih =>
      intro g
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      exact Subtype.ext (hFι _)
  obtain ⟨r, A, a, ha, hr, h1, h2⟩ := torus_matrix hTO hT.1 hF1 (n := n) (m := m) (by
    rintro ⟨_, t, ht, rfl⟩
    rw [restr_iterate, prime_iter h, ← hnm]
    exact congrArg Subtype.val (hit n t))
  obtain rfl := rank_eq hTO hTP h hd h0 hT hr
  refine ⟨A, a, ha, ?_, h2⟩
  rw [← h1]
  refine Nat.card_congr (Equiv.ofBijective
    (fun g : ambientFixed d T ↦ (⟨⟨ι g, g, g.2.1, rfl⟩,
      Subtype.ext ((hFι g).trans (congrArg ι g.2.2))⟩ : fixedPts (restr F hTH hcl)))
        ⟨fun x y hxy ↦ ?_, ?_⟩)
  · exact Subtype.ext (h.inj (congrArg (fun z : fixedPts (restr F hTH hcl) ↦
      ((z : ↥(T.map ι)) : GL (Fin N) d.Closure)) hxy))
  · rintro ⟨⟨_, t, ht, rfl⟩, hfix⟩
    exact ⟨⟨t, ht, h.inj ((hFι t).symm.trans (congrArg Subtype.val hfix))⟩, rfl⟩
end

theorem tw_pos (d : GraphTwistedIndex) : 1 ≤ d.twistOrder := by
  obtain ⟨⟨d, hv⟩, h⟩ := d
  cases d <;> first | exact absurd ((LieTypeIndex.usesHalfFrobenius_iff _).2 trivial) h | exact Nat.le_refl 1 | exact (by decide : 1 ≤ 2) | exact (by decide : 1 ≤ 3)

theorem iv_torus_order : IV_torus_order := by
  intro hO hQ hL hU hTC hTP hTO hCC d hd hnh T hT
  obtain ⟨N, ι, hι⟩ := hCC d
  have h := Real.of hι
  have hlink := iv_torus_link hO hQ hL hU hTC hTP hTO d hd N ι hι
  obtain ⟨t, ht⟩ : ∃ t, t = GraphTwistedIndex.twistOrder ⟨d, hnh⟩ := ⟨_, rfl⟩
  have ht1 : 1 ≤ t := ht ▸ tw_pos _
  have hnm : ∀ g, (⇑d.steinberg)^[t] g = (⇑d.primeFrobenius)^[d.val.fieldExponent * t] g := by
    intro g
    rw [ht, d.iterate_steinberg_twistOrder_of_not_usesHalfFrobenius hnh,
      Function.iterate_mul]
    have h1 : ⇑d.frobenius = (⇑d.primeFrobenius)^[d.val.fieldExponent] := by
      rw [d.frobenius_eq_primeFrobenius_pow]
      exact Monoid.End.coe_pow _ _ _
    rw [h1]
  obtain ⟨A, a, ha, h1, h2⟩ := stable_data hTO hTP h hd (split_max hO hQ hL hU hTC hTP hTO d hd h)
    ((hlink T).2 hT.1) hT.2 hnm
  have hq : 0 < d.val.fieldOrder := by
    rw [d.val.fieldOrder_eq_characteristic_pow]; exact pow_pos d.val.characteristic_prime.pos _
  obtain ⟨l, B, B', -, -, -, -, l1, l2, l3⟩ := det_cyc (Nat.mul_pos ht1 ha) hq A (by
    rw [h2, d.val.fieldOrder_eq_characteristic_pow, ← pow_mul, mul_assoc])
  exact ⟨l, fun i hi ↦ Nat.pos_of_dvd_of_pos (l1 i hi) (Nat.mul_pos ht1 ha), l2, h1.trans l3⟩

/-! ### `2F4` -/

/-- `x⁴ + ax³ + bx² + cx + d` with `f(x) f(-x) = x⁸ - q²x⁴ + q⁴`, `2q = s²`. -/
theorem quartic {a b c d q s : ℤ} (hq : 0 < q) (hs : s ^ 2 = 2 * q) (h3 : ¬ (3 : ℤ) ∣ s)
    (h : ∀ x : ℤ, (x ^ 4 + a * x ^ 3 + b * x ^ 2 + c * x + d) *
      (x ^ 4 - a * x ^ 3 + b * x ^ 2 - c * x + d) = x ^ 8 - q ^ 2 * x ^ 4 + q ^ 4) :
    (a = s ∨ a = -s) ∧ b = q ∧ c = a * q ∧ d = q ^ 2 := by
  have e0 := h 0
  have e1 := h 1
  have e2 := h 2
  have e3 := h 3
  have hd : d ^ 2 = q ^ 4 := by linear_combination e0
  have f1 : (2 * b - a ^ 2) + (b ^ 2 + 2 * d - 2 * a * c + q ^ 2) + (2 * b * d - c ^ 2) = 0 := by
    linear_combination e1 - hd
  have f2 : 64 * (2 * b - a ^ 2) + 16 * (b ^ 2 + 2 * d - 2 * a * c + q ^ 2) +
      4 * (2 * b * d - c ^ 2) = 0 := by linear_combination e2 - hd
  have f3 : 729 * (2 * b - a ^ 2) + 81 * (b ^ 2 + 2 * d - 2 * a * c + q ^ 2) +
      9 * (2 * b * d - c ^ 2) = 0 := by linear_combination e3 - hd
  have hP : 2 * b - a ^ 2 = 0 := by omega
  have hQ : b ^ 2 + 2 * d - 2 * a * c + q ^ 2 = 0 := by omega
  have hR : 2 * b * d - c ^ 2 = 0 := by omega
  have hb : b ≠ 0 := by
    rintro rfl
    have ha : a = 0 := by nlinarith
    subst ha
    have hd2 : 2 * d = -q ^ 2 := by linarith
    nlinarith [pow_pos hq 4]
  have hac : (a * c) ^ 2 = 4 * b ^ 2 * d := by linear_combination -c ^ 2 * hP - 2 * b * hR
  have hd' : d = q ^ 2 := by
    have h1 : (d - q ^ 2) * (d + q ^ 2) = 0 := by linear_combination hd
    rcases mul_eq_zero.1 h1 with h1 | h1
    · linarith
    · exfalso
      have h2 : d = -q ^ 2 := by linarith
      rw [h2] at hac
      have h3 : 0 < b ^ 2 * q ^ 2 := by positivity
      nlinarith [sq_nonneg (a * c)]
  subst hd'
  have hb0 : 0 < b := lt_of_le_of_ne (by nlinarith [sq_nonneg a]) (Ne.symm hb)
  have hac2 : a * c = 2 * b * q := by
    have h1 : (a * c - 2 * b * q) * (a * c + 2 * b * q) = 0 := by linear_combination hac
    rcases mul_eq_zero.1 h1 with h1 | h1
    · linarith
    · exfalso
      have h2 : 0 < b * q := mul_pos hb0 hq
      nlinarith [sq_nonneg b, sq_nonneg q]
  have hbq : (b - q) * (b - 3 * q) = 0 := by linear_combination hQ + 2 * hac2
  have hb1 : b = q := by
    rcases mul_eq_zero.1 hbq with h1 | h1
    · linarith
    · exfalso
      have h2 : a ^ 2 = 3 * s ^ 2 := by rw [hs]; linarith
      have h4 : (3 : ℤ) ∣ a := Int.prime_three.dvd_of_dvd_pow (h2 ▸ dvd_mul_right _ _)
      obtain ⟨e, rfl⟩ := h4
      have h5 : s ^ 2 = 3 * e ^ 2 := by linarith
      exact h3 (Int.prime_three.dvd_of_dvd_pow (h5 ▸ dvd_mul_right _ _))
  subst hb1
  have has : a ^ 2 = s ^ 2 := by rw [hs]; linarith
  have ha0 : a ≠ 0 := by rintro rfl; nlinarith
  refine ⟨sq_eq_sq_iff_eq_or_eq_neg.1 has, rfl, ?_, rfl⟩
  have h1 : a * (c - a * b) = 0 := by linear_combination hac2 - b * (by linarith : a ^ 2 = 2 * b)
  have := (mul_eq_zero.1 h1).resolve_left ha0
  linarith

open Polynomial in
theorem cyc12 (y : ℚ) : (cyclotomic 12 ℚ).eval y = y ^ 4 - y ^ 2 + 1 := by
  have h1 := Polynomial.expand_cyclotomic_of_dvd (show 2 ∣ 6 by norm_num) ℚ
  rw [show (6 * 2 : ℕ) = 12 from rfl] at h1
  rw [← h1, expand_eval, cyclotomic_six]
  simp; ring

open Polynomial Matrix in
/-- The numbers of `A` for `2F4`. -/
theorem ree_det {n a u : ℕ} (hn : 1 ≤ n) (ha : 1 ≤ a) (A : Matrix (Fin 4) (Fin 4) ℤ)
    (hA : A ^ (2 * a) = ((2 ^ ((2 * n + 1) * a) : ℕ) : ℤ) • 1) (hu : u.Prime)
    (h1 : u ∣ (A - 1).det.natAbs) (h2 : u ∣ ivM (.reeF4 n)) :
    (A - 1).det.natAbs = reePlus n ∨ (A - 1).det.natAbs = reeMinus n := by
  obtain ⟨q, hq⟩ : ∃ q, q = 2 ^ (2 * n + 1) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = 2 ^ (n + 1) := ⟨_, rfl⟩
  have hs2 : s ^ 2 = 2 * q := by rw [hs, hq, ← pow_mul, ← pow_succ']; congr 1; ring
  have hq0 : 0 < q := hq ▸ Nat.two_pow_pos _
  have hq4 : 4 ≤ q := by
    rw [hq]; calc 4 = 2 ^ 2 := rfl
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega)
  obtain ⟨l, B, B', b1, b2, b3, b4, l1, l2, l3⟩ := det_cyc (K := a) ha hq0 (A ^ 2) (by
    rw [← pow_mul, hA, hq, ← pow_mul])
  -- `u` divides `Φ_i(q)` for some `i` of the list, and `i = 12`
  have h3 : u ∣ (A ^ 2 - 1).det.natAbs := by
    have e : A ^ 2 - 1 = (A - 1) * (A + 1) := by
      rw [sub_mul, mul_add, mul_one, one_mul, sq]; abel
    rw [e, det_mul, Int.natAbs_mul]; exact h1.mul_right _
  have h12 : u ∣ q ^ 12 - 1 := by
    have e1 : ivM (.reeF4 n) = q ^ 4 - q ^ 2 + 1 := by rw [ivM, hq]
    rw [e1] at h2
    have e2 : q ^ 2 ≤ q ^ 4 := Nat.pow_le_pow_right hq0 (by norm_num)
    have e3 : q ^ 6 + 1 = (q ^ 4 - q ^ 2 + 1) * (q ^ 2 + 1) := by
      obtain ⟨w, hw⟩ : ∃ w, w = q ^ 4 - q ^ 2 + 1 := ⟨_, rfl⟩
      have hw' : w + q ^ 2 = q ^ 4 + 1 := by omega
      rw [← hw]
      have : (w + q ^ 2) * (q ^ 2 + 1) = (q ^ 4 + 1) * (q ^ 2 + 1) := by rw [hw']
      nlinarith
    rw [twelve_fac', e3]
    exact (h2.mul_right _).mul_left _
  haveI := Fact.mk hu
  have hord : orderOf (q : ZMod u) = 12 := by
    have e1 : ((ivM (.reeF4 n) : ℕ) : ZMod u) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 h2
    have e2 : (q : ZMod u) ^ 4 - (q : ZMod u) ^ 2 + 1 = 0 := by
      have e3 : ivM (.reeF4 n) = q ^ 4 - q ^ 2 + 1 := by rw [ivM, hq]
      have e4 : q ^ 2 ≤ q ^ 4 := Nat.pow_le_pow_right hq0 (by norm_num)
      rw [e3, Nat.cast_add, Nat.cast_sub e4] at e1
      push_cast at e1; exact e1
    have hu2 : (2 : ZMod u) ≠ 0 := by
      intro h
      have h5 := two_of h
      subst h5
      have e3 := iv_m (.reeF4 n) (.inr hn)
      exact (Nat.not_even_iff_odd.2 e3.2.1) (even_iff_two_dvd.2 h2)
    have hu3 : (3 : ZMod u) ≠ 0 := by
      intro h
      have e5 : ((q : ZMod u) ^ 2 + 1) ^ 2 = 0 := by linear_combination e2 + (q : ZMod u) ^ 2 * h
      have e6 : (q : ZMod u) ^ 2 + 1 = 0 := by simpa using e5
      have h7 := three_of h
      subst h7
      have h8 : (3 : ℕ) ∣ q ^ 2 + 1 := (ZMod.natCast_eq_zero_iff _ _).1 (by push_cast; exact e6)
      have h9 := Nat.mod_eq_zero_of_dvd h8
      have h10 : q % 3 = 2 := by rw [hq, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; simp
      rw [Nat.add_mod, Nat.pow_mod, h10] at h9
      norm_num at h9
    have h6 : (q : ZMod u) ^ 6 = -1 := by linear_combination ((q : ZMod u) ^ 2 + 1) * e2
    refine orderOf_eq_of_pow_and_pow_div_prime ?_ ?_
    · rw [show 12 = 6 * 2 by norm_num, pow_mul, h6]; ring
    · intro r hr hr12
      have : r = 2 ∨ r = 3 := by
        have h7 : r ∣ 2 ^ 2 * 3 := hr12
        rcases hr.dvd_mul.1 h7 with h | h
        · exact .inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow h))
        · exact .inr ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).1 h)
      rcases this with rfl | rfl
      · norm_num; rw [h6]; intro h; apply hu2; linear_combination -h
      · norm_num
        intro h
        have h7 : (q : ZMod u) ^ 2 = 2 := by linear_combination -e2 + h
        apply hu3
        linear_combination e2 - ((q : ZMod u) ^ 2 + 1) * h7
  have hK0 : ∀ i ∈ l, 0 < i := fun i hi ↦ Nat.pos_of_dvd_of_pos (l1 i hi) ha
  have h12l : 12 ∈ l := by
    rw [l3] at h3
    obtain ⟨v, hv, hdv⟩ := hu.prime.exists_mem_multiset_dvd h3
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 hv
    have h5 : u ∣ q ^ i - 1 := by
      have h6 : cyclotomic i ℤ ∣ X ^ i - 1 := cyclotomic.dvd_X_pow_sub_one i ℤ
      have h7 := eval_dvd (x := (q : ℤ)) h6
      have h8 : (u : ℤ) ∣ (q : ℤ) ^ i - 1 := by
        refine (Int.natCast_dvd.2 hdv).trans ?_
        simpa using h7
      have h9 : ((q ^ i - 1 : ℕ) : ℤ) = (q : ℤ) ^ i - 1 := by
        rw [Nat.cast_sub (Nat.one_le_pow _ _ hq0)]; push_cast; rfl
      rw [← h9] at h8; exact_mod_cast h8
    have h6 : 12 ∣ i := by
      rw [← hord]
      refine orderOf_dvd_of_pow_eq_one ?_
      have := (ZMod.natCast_eq_zero_iff _ _).2 h5
      rw [Nat.cast_sub (Nat.one_le_pow _ _ hq0), sub_eq_zero] at this
      push_cast at this; exact this
    have h7 : i.totient ≤ 4 := by
      rw [← l2]; exact Multiset.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ (Multiset.mem_map_of_mem _ hi)
    have h8 : i < 13 := by
      by_contra h8
      have := totient_ge (not_lt.1 h8); omega
    have h9 := Nat.le_of_dvd (hK0 i hi) h6
    rwa [show i = 12 by omega] at hi
  have hl : l = {12} := by
    obtain ⟨l', rfl⟩ := Multiset.exists_cons_of_mem h12l
    rw [Multiset.map_cons, Multiset.sum_cons, show Nat.totient 12 = 4 by decide +kernel] at l2
    have h4 : (l'.map Nat.totient).sum = 0 := by omega
    have h5 : l' = 0 := by
      refine Multiset.eq_zero_of_forall_notMem fun i hi ↦ ?_
      have h6 := Multiset.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ (Multiset.mem_map_of_mem Nat.totient hi)
      have h7 := Nat.totient_pos.2 (hK0 i (Multiset.mem_cons_of_mem hi))
      omega
    rw [h5]; rfl
  subst hl
  rw [Multiset.map_singleton, Multiset.prod_singleton] at b4
  -- `Φ₁₂(B) = 0`, so `χ_B = Φ₁₂`
  have hB' : B' ^ 4 - B' ^ 2 + 1 = 0 := by
    have h4 := B'.aeval_self_charpoly
    rw [b4, ← Polynomial.expand_cyclotomic_of_dvd (show 2 ∣ 6 by norm_num) ℚ,
      expand_aeval, cyclotomic_six] at h4
    simp only [map_add, map_sub, map_pow, map_one, aeval_X] at h4
    rw [← pow_mul] at h4; exact h4
  have hcom : Commute B B' := b2.trans b3.symm
  have hB : aeval B (cyclotomic 12 ℚ) = 0 := by
    rw [← Polynomial.expand_cyclotomic_of_dvd (show 2 ∣ 6 by norm_num) ℚ,
      expand_aeval, cyclotomic_six]
    simp only [map_add, map_sub, map_pow, map_one, aeval_X]
    have p4 : B ^ 4 * B' ^ 4 = 1 := by rw [← hcom.mul_pow, b2, one_pow]
    have p2 : B ^ 4 * B' ^ 2 = B ^ 2 := by
      calc B ^ 4 * B' ^ 2 = B ^ 2 * (B ^ 2 * B' ^ 2) := by rw [← mul_assoc, ← pow_add]
        _ = B ^ 2 * (B * B') ^ 2 := by rw [hcom.mul_pow]
        _ = B ^ 2 := by rw [b2, one_pow, mul_one]
    have h5 : B ^ 4 * (B' ^ 4 - B' ^ 2 + 1) = 0 := by rw [hB', mul_zero]
    rw [mul_add, mul_sub, p4, p2, mul_one] at h5
    rw [← pow_mul, ← h5]; abel
  have hBc : B.charpoly = cyclotomic 12 ℚ := by
    have hnu : ¬ IsUnit B.charpoly := fun h ↦ by
      have := natDegree_eq_zero_of_isUnit h
      simp at this
    obtain ⟨g, hgm, hg, hgd⟩ := exists_monic_irreducible_factor _ hnu
    have h6 := eig_dvd hB hg hgm hgd
    have h7 : g = cyclotomic 12 ℚ := eq_of_monic_of_associated hgm (cyclotomic.monic _ _)
      (hg.associated_of_dvd (cyclotomic.irreducible_rat (by norm_num)) h6)
    rw [h7] at hgd
    refine (eq_of_monic_of_associated (cyclotomic.monic _ _) B.charpoly_monic
      (associated_of_dvd_of_natDegree_le hgd B.charpoly_monic.ne_zero ?_)).symm
    rw [natDegree_cyclotomic, show Nat.totient 12 = 4 by decide +kernel]; simp
  -- the characteristic polynomial of `A`
  have hdeg : A.charpoly.natDegree = 4 := by simp
  obtain ⟨c0, c1, c2, c3, hf⟩ : ∃ c0 c1 c2 c3 : ℤ, ∀ x : ℤ,
      A.charpoly.eval x = x ^ 4 + c3 * x ^ 3 + c2 * x ^ 2 + c1 * x + c0 := by
    refine ⟨A.charpoly.coeff 0, A.charpoly.coeff 1, A.charpoly.coeff 2, A.charpoly.coeff 3, fun x ↦ ?_⟩
    have h4 : A.charpoly.coeff 4 = 1 := by
      have := A.charpoly_monic; rwa [Monic, leadingCoeff, hdeg] at this
    rw [eval_eq_sum_range, hdeg]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, h4]
    ring
  have hev : ∀ x : ℤ, A.charpoly.eval x = (Matrix.scalar (Fin 4) x - A).det := fun x ↦
    Matrix.eval_charpoly _ _
  have key : ∀ x : ℤ, A.charpoly.eval x * A.charpoly.eval (-x) = x ^ 8 - (q : ℤ) ^ 2 * x ^ 4 + (q : ℤ) ^ 4 := by
    intro x
    have h4 : A.charpoly.eval x * A.charpoly.eval (-x) = (Matrix.scalar (Fin 4) (x ^ 2) - A ^ 2).det := by
      have h5 : (Matrix.scalar (Fin 4) (-x) - A).det = (Matrix.scalar (Fin 4) x + A).det := by
        have : Matrix.scalar (Fin 4) (-x) - A = -(Matrix.scalar (Fin 4) x + A) := by
          rw [map_neg]; abel
        rw [this, det_neg]; simp
      rw [hev, hev, h5, ← det_mul]
      congr 1
      have h6 : Matrix.scalar (Fin 4) x * A = A * Matrix.scalar (Fin 4) x :=
        (Matrix.scalar_commute x (fun _ ↦ Commute.all _ _) A).eq
      rw [sub_mul, mul_add, mul_add, h6, map_pow, sq, sq]; abel
    have h5 : (((Matrix.scalar (Fin 4) (x ^ 2) - A ^ 2).det : ℤ) : ℚ) =
        (x : ℚ) ^ 8 - (q : ℚ) ^ 2 * (x : ℚ) ^ 4 + (q : ℚ) ^ 4 := by
      have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq0.ne'
      have h6 : (Int.castRingHom ℚ).mapMatrix (Matrix.scalar (Fin 4) (x ^ 2) - A ^ 2) =
          (q : ℚ) • (Matrix.scalar (Fin 4) ((x : ℚ) ^ 2 / q) - B) := by
        rw [map_sub, smul_sub]
        congr 1
        · ext i j
          simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.scalar_apply, Matrix.smul_apply,
            Matrix.diagonal_apply]
          split_ifs
          · simp; field_simp
          · simp
      have h7 := RingHom.map_det (Int.castRingHom ℚ) (Matrix.scalar (Fin 4) (x ^ 2) - A ^ 2)
      have h8 : (Matrix.scalar (Fin 4) ((x : ℚ) ^ 2 / q) - B).det = B.charpoly.eval ((x : ℚ) ^ 2 / q) :=
        (Matrix.eval_charpoly B _).symm
      rw [h6, det_smul, h8, hBc, cyc12, Fintype.card_fin] at h7
      have h9 : (((Matrix.scalar (Fin 4) (x ^ 2) - A ^ 2).det : ℤ) : ℚ) =
          (q : ℚ) ^ 4 * (((x : ℚ) ^ 2 / q) ^ 4 - ((x : ℚ) ^ 2 / q) ^ 2 + 1) := h7
      rw [h9]
      field_simp
    rw [h4]; exact_mod_cast h5
  have h3s : ¬ (3 : ℤ) ∣ (s : ℤ) := by
    intro h
    have h4 : 3 ∣ s := by exact_mod_cast h
    rw [hs] at h4
    have := Nat.prime_three.dvd_of_dvd_pow h4; omega
  obtain ⟨r1, r2, r3, r4⟩ := quartic (a := c3) (b := c2) (c := c1) (d := c0) (q := q) (s := s)
    (by exact_mod_cast hq0) (by exact_mod_cast hs2) h3s (fun x ↦ by
      rw [← key x, hf, hf]; ring)
  have hdet : ((A - 1).det : ℤ) = q ^ 2 + q + 1 + c3 * (q + 1) := by
    have h4 : (A - 1).det = A.charpoly.eval 1 := by
      rw [hev, map_one, ← neg_sub, det_neg]; simp
    rw [h4, hf, r2, r3, r4]; ring
  have hle : s * (q + 1) ≤ q ^ 2 + q := by
    have h5 : s ≤ q := by
      rw [hs, hq]; exact Nat.pow_le_pow_right two_pos (by omega)
    nlinarith
  rcases r1 with r1 | r1
  · left
    rw [reePlus, ← hq, ← hs, ← Int.natCast_inj]
    rw [hdet, r1]
    have : (0 : ℤ) ≤ (q : ℤ) ^ 2 + q + 1 + s * (q + 1) := by positivity
    push_cast; rw [abs_of_nonneg this]
  · right
    have h5 : ((q ^ 2 + q + 1 - s * (q + 1) : ℕ) : ℤ) = (q : ℤ) ^ 2 + q + 1 - s * (q + 1) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [reeMinus, ← hq, ← hs, ← Int.natCast_inj, h5, hdet, r1]
    have : (0 : ℤ) ≤ (q : ℤ) ^ 2 + q + 1 + -s * (q + 1) := by
      have h6 : (s : ℤ) * (q + 1) ≤ q ^ 2 + q := by exact_mod_cast hle
      linarith
    push_cast; rw [abs_of_nonneg this]; ring

theorem iv_torus_ree : IV_torus_ree := by
  intro hO hQ hL hU hTC hTP hTO hCC d n hd T hT u hu hud
  obtain ⟨N, ι, hι⟩ := hCC d
  have h := Real.of hι
  have hcase : TorusCase d.val := by rw [hd]; trivial
  have hn : 1 ≤ n := by
    have := d.2.1
    rw [hd, LieTypeIndex.inStandardRange_iff] at this; exact this
  have hlink := iv_torus_link hO hQ hL hU hTC hTP hTO d hcase N ι hι
  have hnm : ∀ g, (⇑d.steinberg)^[2] g = (⇑d.primeFrobenius)^[d.val.fieldExponent] g := by
    intro g
    have h2 := d.steinberg_steinberg_of_usesHalfFrobenius
      (by rw [hd, LieTypeIndex.usesHalfFrobenius_iff]; trivial) g
    rw [d.frobenius_eq_primeFrobenius_pow] at h2
    exact h2.trans (congrFun (Monoid.End.coe_pow _ _ _) _)
  obtain ⟨A, a, ha, h1, h2⟩ := stable_data hTO hTP h hcase
    (split_max hO hQ hL hU hTC hTP hTO d hcase h) ((hlink T).2 hT.1) hT.2 hnm
  have hr : d.rank = 4 := by
    have : d.val.dynkinType = (LieTypeIndex.reeF4 n).dynkinType := by rw [hd]
    change d.val.dynkinType.rank = 4
    rw [this]; rfl
  have hp : d.val.characteristic = 2 := by rw [hd]; rfl
  have he : d.val.fieldExponent = 2 * n + 1 := by rw [hd]; rfl
  rw [hp, he] at h2
  obtain ⟨m1, m2, m3, m4⟩ := iv_71_num n hn
  have key : u ∣ ivM (.reeF4 n) → Nat.card (ambientFixed d T) = reePlus n ∨
      Nat.card (ambientFixed d T) = reeMinus n := by
    intro hum
    rw [h1] at hud ⊢
    clear h1
    revert A
    rw [hr]
    intro A x1 x2
    first | exact ree_det hn ha A x1 hu x2 hum | exact ree_det hn ha A x2 hu x1 hum
  have hnd : u ∣ reePlus n → u ∣ reeMinus n → False := fun a b ↦
    hu.one_lt.not_ge (Nat.le_of_dvd one_pos (m2 ▸ Nat.dvd_gcd a b))
  constructor
  · intro hp
    rcases key (m1 ▸ hp.mul_right _) with h3 | h3
    · exact h3
    · exact (hnd hp (h3 ▸ hud)).elim
  · intro hm
    rcases key (m1 ▸ hm.mul_left _) with h3 | h3
    · exact (hnd (h3 ▸ hud) hm).elim
    · exact h3

end Kourovka.Blueprint.TB4
