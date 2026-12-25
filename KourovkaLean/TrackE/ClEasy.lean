import KourovkaLean.TrackE.Model
import KourovkaLean.Blueprint.SFactsReal
import KourovkaLean.TrackB.General
import KourovkaLean.TrackE.Unipotent

/-!
# `Cl_p_elements`, `Cl_J`, `I_13_sq`
-/

namespace Kourovka.Blueprint.TrackE

open Matrix Module Subgroup Allowed

variable {F K : Type} [Field F] [Finite F] [Field K] [Algebra F K] {ι : Type} [Fintype ι]
  [DecidableEq ι] [IsAlgClosed K] {J a b : Matrix ι ι F} {u : ℕ}

omit [Finite F] in
/-- A property of all eigenvectors holds for all vectors. -/
theorem end_ext (hu : (u : F) ≠ 0) (ha : a ^ u = 1) {X Y : Matrix ι ι K}
    (h : ∀ ν : K, ∀ v ∈ ES a ν, X *ᵥ v = Y *ᵥ v) : X = Y := by
  have h3 : (⊤ : Submodule K (ι → K)) ≤ LinearMap.eqLocus (toLin' X) (toLin' Y) := by
    rw [← iSup_ES (K := K) hu ha]
    exact iSup_le fun ν w hw ↦ h ν w hw
  exact toLin'.injective (LinearMap.ext fun x ↦ h3 (Submodule.mem_top (x := x)))

/-- `dim C_V(a) + e* ≤ D`. -/
theorem fixed_le [hup : Fact u.Prime] (hJ : IsUnit J.det) (hu : (u : F) ≠ 0) (ha : a ^ u = 1)
    (ha1 : a ≠ 1) (hI : Iso J a) (hu2 : u ≠ 2) (hq : ((Nat.card F : ℕ) : ZMod u) ≠ 0) :
    finrank K (ES a (1 : K)) + Nat.lcm 2 (orderOf ((Nat.card F : ℕ) : ZMod u)) ≤ Fintype.card ι := by
  classical
  haveI : NeZero u := ⟨hup.out.ne_zero⟩
  obtain ⟨ζ, v0, hv0E, hv00, hζ1⟩ : ∃ ζ : K, ∃ v ∈ ES a ζ, v ≠ 0 ∧ ζ ≠ 1 := by
    by_contra hcon
    push Not at hcon
    apply ha1
    apply emb_inj (K := K)
    rw [map_one]
    refine end_ext hu ha fun ν w hw ↦ ?_
    by_cases hw0 : w = 0
    · rw [hw0, mulVec_zero, mulVec_zero]
    · rw [mem_ES.1 hw, hcon ν w hw hw0, one_smul, one_mulVec]
  have hζ : ζ ^ u = 1 := by
    have h1 : ∀ n : ℕ, emb K (a ^ n) *ᵥ v0 = ζ ^ n • v0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, map_mul, ← mulVec_mulVec, mem_ES.1 hv0E, mulVec_smul, ih,
          smul_smul, pow_succ, mul_comm]
    have h2 := h1 u
    rw [ha, map_one, one_mulVec] at h2
    by_contra hcon
    apply hv00
    have h3 : (ζ ^ u - 1) • v0 = 0 := by rw [sub_smul, one_smul, ← h2, sub_self]
    exact (smul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hcon)
  have hm : mlt a ζ ≠ 0 := by
    intro h0
    rw [← finrank_ES hu ha, Submodule.finrank_eq_zero] at h0
    rw [h0] at hv0E
    exact hv00 ((Submodule.mem_bot K).1 hv0E)
  set H := Hq u (Nat.card F) hq
  have hinj := zp_inj (u := u) hζ hζ1
  have h0 : ∀ h : H, mlt a (zp ζ (((h : (ZMod u)ˣ)) : ZMod u)) = mlt a ζ := by
    intro h
    have := mlt_orbit hJ hu ha hI hζ hq 1 h h.2
    rwa [mul_one, Units.val_one, zp_one] at this
  have h2 := sum_mlt_le (K := K) a
    (fun t : Option H ↦ Option.elim t 1 fun h : H ↦ zp ζ ((h : (ZMod u)ˣ) : ZMod u)) (by
      have hz : zp ζ (0 : ZMod u) = 1 := by rw [zp, ZMod.val_zero, pow_zero]
      have hne : ∀ h : H, (1 : K) ≠ zp ζ ((h : (ZMod u)ˣ) : ZMod u) := fun h hh ↦
        (h : (ZMod u)ˣ).ne_zero (hinj (hz.trans hh)).symm
      rintro (_ | x) (_ | y) h
      · rfl
      · exact (hne _ h).elim
      · exact (hne _ h.symm).elim
      · exact congrArg some (Subtype.ext (Units.ext (hinj h))))
  rw [Fintype.sum_option] at h2
  simp only [Option.elim_none, Option.elim_some, h0, Finset.sum_const, Finset.card_univ,
    smul_eq_mul] at h2
  rw [← Nat.card_eq_fintype_card] at h2
  have h3 : Nat.lcm 2 (orderOf ((Nat.card F : ℕ) : ZMod u)) ≤ Nat.card H :=
    Nat.le_of_dvd Nat.card_pos (lcm_dvd_card hu2 hq)
  have h4 : Nat.card H ≤ Nat.card H * mlt a ζ := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hm)
  rw [finrank_ES hu ha]
  omega

omit [Finite F] [IsAlgClosed K] in
/-- `b` trivial on `[V,a]`. -/
theorem fixed_add (h : b * (a - 1) = a - 1) :
    Fintype.card ι ≤ finrank K (ES a (1 : K)) + finrank K (ES b (1 : K)) := by
  let f : End K (ι → K) := toLin' (emb K a - 1)
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  rw [finrank_fintype_fun_eq_card] at h1
  have h2 : LinearMap.ker f = ES a (1 : K) := by
    ext v
    rw [LinearMap.mem_ker, mem_ES, toLin'_apply, sub_mulVec, one_mulVec, one_smul, sub_eq_zero]
  have h3 : LinearMap.range f ≤ ES b (1 : K) := by
    rintro _ ⟨v, rfl⟩
    have h4 := congrArg (emb K) h
    rw [map_mul, map_sub, map_one] at h4
    rw [mem_ES, toLin'_apply, mulVec_mulVec, h4, one_smul]
  have h4 := Submodule.finrank_mono h3
  rw [h2] at h1
  omega

/-- The value of the character on powers. -/
theorem chi_pow {χ : Matrix ι ι F → K}
    (h1 : ∀ b c, Cen J a b → Cen J a c → χ (b * c) = χ b * χ c) (h2 : χ 1 = 1) (hb : Cen J a b)
    (n : ℕ) : Cen J a (b ^ n) ∧ χ (b ^ n) = χ b ^ n := by
  induction n with
  | zero => exact ⟨by rw [pow_zero]; exact Cen.one J a, by rw [pow_zero, pow_zero, h2]⟩
  | succ n ih => exact ⟨by rw [pow_succ]; exact ih.1.mul hb, by rw [pow_succ, h1 _ _ ih.1 hb, ih.2, pow_succ]⟩

/-- A prime that divides `|C_W|` for another long class does not exist. -/
theorem arith_J {q x y n : ℕ} [Fact y.Prime] (hy2 : y ≠ 2) (hq : 0 < q)
    (hx : n < Nat.lcm 2 (orderOf (q : ZMod x))) (hy : n < Nat.lcm 2 (orderOf (q : ZMod y)))
    (hD : Nat.lcm 2 (orderOf (q : ZMod x)) ≤ 2 * n + 1)
    (hne : orderOf (q : ZMod x) ≠ orderOf (q : ZMod y))
    (hd : y ∣ cycOrder q (orderOf (q : ZMod x))) : False := by
  have hex := lcm_pos_order hx
  have hey := lcm_pos_order hy
  set e := orderOf (q : ZMod x)
  set e' := orderOf (q : ZMod y) with he'
  rw [cycOrder] at hd
  split_ifs at hd with heven
  · obtain ⟨k, hk⟩ := heven.two_dvd
    have hl : Nat.lcm 2 e = e := Nat.lcm_eq_right heven.two_dvd
    rw [hl] at hd hD hx
    have hk2 : e / 2 = k := by omega
    rw [hk2] at hd
    have h1 : (q : ZMod y) ^ k = -1 := by
      have := (ZMod.natCast_eq_zero_iff _ _).2 hd
      push_cast at this
      exact eq_neg_of_add_eq_zero_left this
    haveI : Fact (2 < y) := ⟨lt_of_le_of_ne (Fact.out : y.Prime).two_le (Ne.symm hy2)⟩
    have h2 : ¬ e' ∣ k := fun h ↦ by
      have := orderOf_dvd_iff_pow_eq_one.1 h
      rw [h1] at this
      exact ZMod.neg_one_ne_one this
    have h3 : e' ∣ e := by
      refine orderOf_dvd_of_pow_eq_one ?_
      rw [hk, mul_comm, pow_mul, h1]; simp
    obtain ⟨j, hj⟩ := h3
    have hjodd : ¬ 2 ∣ j := by
      rintro ⟨i, rfl⟩
      exact h2 ⟨i, by nlinarith⟩
    have he2 : 2 ∣ e' := by
      have : 2 ∣ e' * j := hj ▸ heven.two_dvd
      exact (Nat.prime_two.dvd_mul.1 this).resolve_right hjodd
    rw [Nat.lcm_eq_right he2] at hy
    have hj3 : 3 ≤ j := by
      have : j ≠ 0 := by rintro rfl; omega
      have : j ≠ 1 := by rintro rfl; rw [mul_one] at hj; exact hne hj
      omega
    have := Nat.mul_le_mul_left e' hj3
    omega
  · have hodd : Odd e := Nat.not_even_iff_odd.1 heven
    have hl : Nat.lcm 2 e = 2 * e := Nat.Coprime.lcm_eq_mul ((Nat.coprime_two_left).2 hodd)
    rw [hl] at hd hD hx
    rw [show 2 * e / 2 = e by omega, ← ZMod.natCast_eq_zero_iff,
      Nat.cast_sub (Nat.one_le_pow _ _ hq), sub_eq_zero] at hd
    push_cast at hd
    obtain ⟨j, hj⟩ := orderOf_dvd_of_pow_eq_one hd
    rw [← he'] at hj
    have hjo : Odd e' ∧ Odd j := by rw [hj, Nat.odd_mul] at hodd; exact hodd
    have hl' : Nat.lcm 2 e' = 2 * e' := Nat.Coprime.lcm_eq_mul ((Nat.coprime_two_left).2 hjo.1)
    rw [hl'] at hy
    have hj3 : 3 ≤ j := by
      obtain ⟨i, hi⟩ := hjo.2
      have : j ≠ 1 := by rintro rfl; rw [mul_one] at hj; exact hne hj
      omega
    have := Nat.mul_le_mul_left e' hj3
    omega

theorem natDim_le (d : TauCeti.LieTypeIndex) (n : ℕ) : 2 * n ≤ natDim d n ∧ natDim d n ≤ 2 * n + 1 := by
  cases d <;> simp [natDim]

end TrackE

open TrackE Allowed TauCeti Subgroup Matrix

theorem TrackE.charP_of {F : Type} [Field F] [Finite F] (d : ValidLieTypeIndex)
    (hF : Nat.card F = d.val.fieldOrder) : CharP F d.val.characteristic := by
  haveI := Fintype.ofFinite F
  haveI : Fact d.val.characteristic.Prime := ⟨d.val.characteristic_prime⟩
  refine charP_of_card_eq_prime_pow (f := d.val.fieldExponent) ?_
  rw [← Nat.card_eq_fintype_card, hF]
  exact d.fieldOrder_eq_characteristic_pow

theorem TrackE.IsCl.char_ne {d : LieTypeIndex} {n : ℕ} (h : IsCl d n) : d.characteristic ≠ 2 := by
  obtain ⟨-, q, hq, h⟩ := h
  rcases h with rfl | rfl | rfl | rfl <;> exact hq

theorem cl_p_elements : Cl_p_elements := by
  intro hO hS d n hd
  haveI : Fact d.val.characteristic.Prime := ⟨d.val.characteristic_prime⟩
  have hp : d.val.characteristic.Prime := Fact.out
  have hp2 := IsCl.char_ne hd
  have hD := (natDim_le d.val n).1
  have hn := hd.1
  constructor
  · intro x hx
    haveI : Finite d.Group := d.finite
    obtain ⟨a, ha⟩ := (isPiElt_iff hp x).1 hx
    obtain ⟨F, _, _, ι, _, _, hF, hι, ⟨M⟩⟩ := hasMod hO hS d n hd
    haveI := charP_of d hF
    haveI : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨g, rfl, hg⟩ := M.lift ((hp.odd_of_ne_two hp2).pow) ha
    have h1 : M.ρ g ^ d.val.characteristic ^ a = 1 := by rw [← map_pow, hg, map_one]
    have h2 := nilp_pow (p_elt_nilp h1)
    have h3 := Nat.le_pow_clog hp.one_lt (natDim d.val n)
    have h4 := p_elt_pow h1 (k := Nat.clog d.val.characteristic (natDim d.val n)) (by
      rw [← Nat.add_sub_cancel' h3, pow_add, ← hι, h2, zero_mul])
    refine orderOf_dvd_of_pow_eq_one ?_
    rw [← map_pow]
    have h5 : g ^ d.val.characteristic ^ Nat.clog d.val.characteristic (natDim d.val n) = 1 :=
      M.inj (by rw [map_pow, h4, map_one])
    rw [h5, map_one]
  · exact Nat.pow_pred_clog_lt_self _ (by omega)

theorem cl_J : Cl_J := by
  rintro hO hS d n hd x y hx hy hlx hly hne ⟨s, hs⟩
  have hn := hd.1
  haveI := Fact.mk hx
  haveI := Fact.mk hy
  haveI : Finite d.Group := d.finite
  obtain ⟨F, _, _, ι, _, _, hF, hι, ⟨M⟩⟩ := hasMod hO hS d n hd
  have hD : Fintype.card ι ≤ 2 * n + 1 := hι ▸ (natDim_le d.val n).2
  rw [← hF] at hlx hly hne
  have hqx := q_ne (lcm_pos_order hlx)
  have hqy := q_ne (lcm_pos_order hly)
  have hx2 := ne_two (by omega) hlx
  have hy2 := ne_two (by omega) hly
  have hox := hx.odd_of_ne_two hx2
  have hoy := hy.odd_of_ne_two hy2
  have hx1 : (s ^ y) ^ x = 1 := by rw [← pow_mul, mul_comm, ← hs, pow_orderOf_eq_one]
  have hy1 : (s ^ x) ^ y = 1 := by rw [← pow_mul, ← hs, pow_orderOf_eq_one]
  obtain ⟨g, hg, hg1⟩ := M.lift hox hx1
  obtain ⟨h, hh, hh1⟩ := M.lift hoy hy1
  have hc : h * g = g * h := M.lift_comm hox hg1 (by
    rw [hg, hh]; exact ((Commute.refl s).pow_pow x y).eq)
  have hgne : M.ρ g ≠ 1 := by
    intro h0
    have h1 : g = 1 := M.inj (by rw [h0, map_one])
    rw [h1, map_one] at hg
    have h2 := orderOf_dvd_of_pow_eq_one hg.symm
    rw [hs] at h2
    have h3 := Nat.le_of_dvd hy.pos h2
    have := hx.two_le; have := hy.pos; nlinarith
  have hhne : M.ρ h ≠ 1 := by
    intro h0
    have h1 : h = 1 := M.inj (by rw [h0, map_one])
    rw [h1, map_one] at hh
    have h2 := orderOf_dvd_of_pow_eq_one hh.symm
    rw [hs] at h2
    have h3 := Nat.le_of_dvd hx.pos h2
    have := hy.two_le; have := hx.pos; nlinarith
  have hga : M.ρ g ^ x = 1 := by rw [← map_pow, hg1, map_one]
  have hha : M.ρ h ^ y = 1 := by rw [← map_pow, hh1, map_one]
  let K := AlgebraicClosure F
  have f1 := fixed_le (K := K) M.hJ (u_ne hqx) hga hgne (M.iso g) hx2 hqx
  have f2 := fixed_le (K := K) M.hJ (u_ne hqy) hha hhne (M.iso h) hy2 hqy
  obtain ⟨χ, c1, c2, -, c3, c4⟩ := exists_chi (K := K) M.hJ (u_ne hqx) hga hgne (M.iso g) hx2 hqx
    (by omega)
  have hcen := M.cen hc
  have h1 : χ (M.ρ h) = 1 := by
    by_contra hχ
    have h2 : χ (M.ρ h) ^ y = 1 := by rw [← (chi_pow c1 c2 hcen y).2, hha, c2]
    have h3 := orderOf_eq_prime h2 hχ
    have h4 := orderOf_dvd_of_pow_eq_one (c3 _ hcen)
    rw [h3] at h4
    exact arith_J hy2 Nat.card_pos hlx hly (by omega) hne h4
  have := fixed_add (K := K) (c4 _ hcen h1)
  omega

/-- On a space of dimension at most 3 that `w` keeps, `(w-1)^3 = 0` for `w - 1` nilpotent. -/
theorem TrackE.cube_zero {K V : Type} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]
    {f : Module.End K V} (hf : IsNilpotent f) {U : Submodule K V} (hU : ∀ v ∈ U, f v ∈ U)
    (hd : Module.finrank K U ≤ 3) : ∀ v ∈ U, (f ^ 3) v = 0 := by
  let g : Module.End K U := f.restrict hU
  have hpow : ∀ (n : ℕ) (v : U), ((g ^ n) v : V) = (f ^ n) v := by
    intro n
    induction n with
    | zero => intro v; rfl
    | succ n ih =>
      intro v
      rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]; rfl
  have hg : IsNilpotent g := by
    obtain ⟨n, hn⟩ := hf
    exact ⟨n, LinearMap.ext fun v ↦ Subtype.ext (by rw [hpow, hn]; rfl)⟩
  have h2 := (LinearMap.isNilpotent_iff_charpoly _).1 hg
  have h3 := LinearMap.aeval_self_charpoly g
  rw [h2, map_pow, Polynomial.aeval_X] at h3
  intro v hv
  rw [← hpow 3 ⟨v, hv⟩, ← Nat.add_sub_cancel' hd, pow_add, h3, zero_mul]; rfl

theorem i_13_sq : I_13_sq := by
  rintro hO hS d n hd x hx hxn ⟨s, hs⟩
  have hd' : IsCl d.val n := by
    obtain ⟨h4, q, hq, h⟩ := hd
    exact ⟨by omega, q, hq, h.elim .inl fun h ↦ .inr (.inl h)⟩
  have hn := hd.1
  haveI := Fact.mk hx
  haveI : Finite d.Group := d.finite
  haveI : Fact d.val.characteristic.Prime := ⟨d.val.characteristic_prime⟩
  have hp : d.val.characteristic.Prime := Fact.out
  have hp2 := IsCl.char_ne hd'
  have hop := hp.odd_of_ne_two hp2
  set p := d.val.characteristic
  obtain ⟨F, _, _, ι, _, _, hF, hι, ⟨M⟩⟩ := hasMod hO hS d n hd'
  haveI : CharP F p := charP_of d hF
  have hD : Fintype.card ι ≤ 2 * n + 1 := hι ▸ (natDim_le d.val n).2
  have hD0 : 2 * n ≤ Fintype.card ι := hι ▸ (natDim_le d.val n).1
  haveI : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hl : Nat.lcm 2 (orderOf (d.val.fieldOrder : ZMod x)) = 2 * n - 2 := by
    rw [hxn]; exact Nat.lcm_eq_right ⟨n - 1, by omega⟩
  rw [← hF] at hl
  have hlx : n < Nat.lcm 2 (orderOf ((Nat.card F : ℕ) : ZMod x)) := by omega
  have hqx := q_ne (lcm_pos_order hlx)
  have hx2 := ne_two (by omega) hlx
  have hox := hx.odd_of_ne_two hx2
  have hx1 : (s ^ p ^ 2) ^ x = 1 := by rw [← pow_mul, ← hs, pow_orderOf_eq_one]
  have hy1 : (s ^ x) ^ p ^ 2 = 1 := by rw [← pow_mul, mul_comm, ← hs, pow_orderOf_eq_one]
  obtain ⟨g, hg, hg1⟩ := M.lift hox hx1
  obtain ⟨h, hh, hh1⟩ := M.lift hop.pow hy1
  have hc : h * g = g * h := M.lift_comm hox hg1 (by
    rw [hg, hh]; exact ((Commute.refl s).pow_pow x (p ^ 2)).eq)
  have hgne : M.ρ g ≠ 1 := by
    intro h0
    have h1 : g = 1 := M.inj (by rw [h0, map_one])
    rw [h1, map_one] at hg
    have h2 := orderOf_dvd_of_pow_eq_one hg.symm
    rw [hs] at h2
    have h3 := Nat.le_of_dvd (pow_pos hp.pos 2) h2
    have := hx.two_le; have := pow_pos hp.pos 2; nlinarith
  have hga : M.ρ g ^ x = 1 := by rw [← map_pow, hg1, map_one]
  have hha : M.ρ h ^ p ^ 2 = 1 := by rw [← map_pow, hh1, map_one]
  let K := AlgebraicClosure F
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap F K).injective p
  have hux := u_ne hqx
  have f1 := fixed_le (K := K) M.hJ hux hga hgne (M.iso g) hx2 hqx
  obtain ⟨χ, c1, c2, -, -, c4⟩ := exists_chi (K := K) M.hJ hux hga hgne (M.iso g) hx2 hqx
    (by omega)
  have hcen := M.cen hc
  have h1 : χ (M.ρ h) = 1 := by
    have h2 : χ (M.ρ h) ^ p ^ 2 = 1 := by rw [← (chi_pow c1 c2 hcen _).2, hha, c2]
    have h3 : (χ (M.ρ h) - 1) ^ p ^ 2 = 0 := by rw [sub_pow_char_pow, h2, one_pow, sub_self]
    exact sub_eq_zero.1 (pow_eq_zero_iff (pow_ne_zero _ hp.ne_zero) |>.1 h3)
  have h2 := c4 _ hcen h1
  have hnil : IsNilpotent (toLin' (emb K (M.ρ h) - 1)) := by
    have h3 : IsNilpotent (emb K (M.ρ h) - 1) := by
      have := (p_elt_nilp hha).map (emb K)
      rwa [map_sub, map_one] at this
    exact h3.map (toLinAlgEquiv' : Matrix ι ι K ≃ₐ[K] _)
  have h3 : (emb K (M.ρ h) - 1) ^ 3 = 0 := by
    refine end_ext hux hga fun ν v hv ↦ ?_
    rw [zero_mulVec]
    by_cases hν : ν = 1
    · subst hν
      have := cube_zero hnil (U := ES (M.ρ g) (1 : K)) (fun w hw ↦ by
        rw [toLin'_apply, sub_mulVec, one_mulVec]
        exact Submodule.sub_mem _ (cen_ES hcen hw) hw) (by omega) v hv
      rwa [← Matrix.toLin'_pow, toLin'_apply] at this
    · have h4 : (emb K (M.ρ h) - 1) * (emb K (M.ρ g) - 1) = 0 := by
        have := congrArg (emb K) h2
        rw [map_mul, map_sub, map_one] at this
        rw [sub_mul, this, one_mul, sub_self]
      have h5 : (emb K (M.ρ h) - 1) *ᵥ v = 0 := by
        have h6 := congrArg (fun X ↦ X *ᵥ v) h4
        rw [← mulVec_mulVec, sub_mulVec (emb K (M.ρ g)), one_mulVec, mem_ES.1 hv, zero_mulVec] at h6
        have h7 : ν • v - v = (ν - 1) • v := by rw [sub_smul, one_smul]
        rw [h7, mulVec_smul] at h6
        exact (smul_eq_zero.1 h6).resolve_left (sub_ne_zero.2 hν)
      rw [pow_succ, ← mulVec_mulVec, h5, mulVec_zero]
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have h4 : M.ρ h ^ p ^ 1 = 1 := by
    refine p_elt_pow hha ?_
    apply emb_inj (K := K)
    rw [map_pow, map_sub, map_one, map_zero, pow_one, ← Nat.add_sub_cancel' hp3, pow_add, h3, zero_mul]
  have h5 : (s ^ x) ^ p = 1 := by
    rw [← hh, ← map_pow]
    have : h ^ p = 1 := M.inj (by rw [map_pow, map_one]; rwa [pow_one] at h4)
    rw [this, map_one]
  rw [← pow_mul] at h5
  have h6 := orderOf_dvd_of_pow_eq_one h5
  rw [hs, pow_two, mul_comm x p, mul_assoc] at h6
  have h7 := Nat.le_of_dvd hx.pos (Nat.dvd_of_mul_dvd_mul_left hp.pos h6)
  have := hx.pos; nlinarith

end Kourovka.Blueprint
