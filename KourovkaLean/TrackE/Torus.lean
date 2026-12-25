import KourovkaLean.TrackE.Eigen

/-!
# The centralizer of an isometry of prime order with a long orbit of eigenvalues

`e = ord_u(q)`, `e* = lcm(2,e)`, `2 e* > D`. An isometry `b` that commutes with `a` acts on the
line of an eigenvalue `ζ ≠ 1` by a scalar `χ(b)`, `χ(b)^(q^(e*/2) ± 1) = 1`, and `b` is trivial on
`[V,a]` if `χ(b) = 1`.
-/

namespace Kourovka.Blueprint.TrackE

open Matrix Module

variable {F K : Type} [Field F] [Finite F] [Field K] [Algebra F K] {ι : Type} [Fintype ι]
  [DecidableEq ι]

/-- `b` is an isometry that commutes with `a`. -/
def Cen (J a b : Matrix ι ι F) : Prop := b * a = a * b ∧ Iso J b

omit [Finite F] in
theorem Cen.mul {J a b c : Matrix ι ι F} (hb : Cen J a b) (hc : Cen J a c) : Cen J a (b * c) := by
  refine ⟨by rw [mul_assoc, hc.1, ← mul_assoc, hb.1, mul_assoc], ?_⟩
  have h1 := hb.2
  have h2 := hc.2
  rw [Iso] at *
  calc (b * c)ᵀ * J * (b * c) = cᵀ * (bᵀ * J * b) * c := by
        rw [transpose_mul]; simp only [mul_assoc]
    _ = J := by rw [h1, h2]

omit [Finite F] in
theorem Cen.neg {J a b : Matrix ι ι F} (hb : Cen J a b) : Cen J a (-b) :=
  ⟨by rw [neg_mul, mul_neg, hb.1], by
    have := hb.2
    rw [Iso] at *
    rw [transpose_neg, neg_mul, neg_mul, mul_neg, neg_neg, this]⟩

omit [Finite F] in
theorem Cen.one (J a : Matrix ι ι F) : Cen J a 1 := ⟨by simp, by simp [Iso]⟩

omit [Finite F] in
theorem cen_ES {J a b : Matrix ι ι F} (hb : Cen J a b) {μ : K} {v : ι → K} (hv : v ∈ ES a μ) :
    emb K b *ᵥ v ∈ ES a μ := by
  rw [mem_ES] at hv ⊢
  rw [mulVec_mulVec, ← map_mul, ← hb.1, map_mul, ← mulVec_mulVec, hv, mulVec_smul]

/-- The entrywise Frobenius map moves eigenvectors. -/
theorem frob_vec {c : Matrix ι ι F} {μ : K} {v : ι → K} (h : emb K c *ᵥ v = μ • v) :
    emb K c *ᵥ (fun i ↦ v i ^ Nat.card F) = μ ^ Nat.card F • fun i ↦ v i ^ Nat.card F := by
  obtain ⟨σ, h1, h2⟩ := exists_frob (F := F) (K := K)
  have h3 := RingHom.map_mulVec σ (emb K c) v
  ext i
  have h4 := h3 i
  rw [h] at h4
  have h5 : (emb K c).map σ = emb K c := by ext i j; exact h2 _
  rw [h5] at h4
  have h6 : (σ ∘ v) = fun i ↦ v i ^ Nat.card F := funext fun i ↦ h1 _
  rw [h6] at h4
  rw [← h4, h1, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_pow]

theorem frob_vec_iter {c : Matrix ι ι F} {μ : K} {v : ι → K} (h : emb K c *ᵥ v = μ • v) (n : ℕ) :
    emb K c *ᵥ (fun i ↦ v i ^ Nat.card F ^ n) = μ ^ Nat.card F ^ n • fun i ↦ v i ^ Nat.card F ^ n := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have := frob_vec ih
    simp only [← pow_mul, ← pow_succ] at this
    exact this

theorem frob_ne {v : ι → K} (h : v ≠ 0) (n : ℕ) : (fun i ↦ v i ^ Nat.card F ^ n) ≠ 0 := by
  intro h0
  apply h
  ext i
  have := congrFun h0 i
  exact pow_eq_zero_iff (pow_ne_zero _ Nat.card_pos.ne') |>.1 this

variable [IsAlgClosed K] {J a : Matrix ι ι F} {u : ℕ} [hup : Fact u.Prime]

omit [Finite F] [IsAlgClosed K] in
/-- On a line of eigenvectors every element is a multiple. -/
theorem line {μ : K} (h1 : finrank K (ES a μ) = 1) {v w : ι → K} (hv : v ∈ ES a μ) (hv0 : v ≠ 0)
    (hw : w ∈ ES a μ) : ∃ c : K, w = c • v := by
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨v, hv⟩ : ES a μ)
    (fun h ↦ hv0 (congrArg Subtype.val h))).1 h1 ⟨w, hw⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

omit [Finite F] hup in
/-- The lines of `μ` and `μ⁻¹` are paired by the form. -/
theorem pair_inv (hJ : IsUnit J.det) (hu : (u : F) ≠ 0) (ha : a ^ u = 1) (hI : Iso J a) {μ : K}
    (hμ : μ ≠ 0) {v : ι → K} (hv : v ∈ ES a μ) (hv0 : v ≠ 0) :
    ∃ w ∈ ES a μ⁻¹, v ⬝ᵥ (emb K J *ᵥ w) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  let ℓ : (ι → K) →ₗ[K] K := (dotProductBilin K K v).comp (toLin' (emb K J))
  have h1 : ∀ x, ℓ x = v ⬝ᵥ (emb K J *ᵥ x) := fun x ↦ rfl
  have h2 : ∀ x, ℓ x = 0 := by
    intro x
    have h3 : (⊤ : Submodule K (ι → K)) ≤ LinearMap.ker ℓ := by
      rw [← iSup_ES (K := K) hu ha]
      refine iSup_le fun ν w hw ↦ ?_
      rw [LinearMap.mem_ker, h1]
      by_cases h : ν = μ⁻¹
      · subst h; exact hcon w hw
      · have h4 := iso_pair (K := K) hI v w
        rw [mem_ES.1 hv, mem_ES.1 hw, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_smul] at h4
        have h5 : (ν * μ - 1) * (v ⬝ᵥ (emb K J *ᵥ w)) = 0 := by
          rw [sub_mul, one_mul, ← smul_eq_mul, h4, sub_self]
        refine (mul_eq_zero.1 h5).resolve_left fun h6 ↦ h ?_
        exact eq_inv_of_mul_eq_one_left (sub_eq_zero.1 h6)
    exact h3 (Submodule.mem_top (x := x))
  apply hv0
  have hJ' : IsUnit (emb K J) := (Matrix.isUnit_iff_isUnit_det J).2 hJ |>.map (emb K)
  obtain ⟨J', hJ'⟩ := hJ'
  refine _root_.dotProduct_eq_zero _ fun x ↦ ?_
  have h3 := h2 ((J'⁻¹).val *ᵥ x)
  rw [h1, mulVec_mulVec, ← hJ', ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec] at h3
  exact h3

/-- The character of the centralizer on an eigenline. -/
theorem exists_chi (hJ : IsUnit J.det) (hu : (u : F) ≠ 0) (ha : a ^ u = 1) (ha1 : a ≠ 1)
    (hI : Iso J a) (hu2 : u ≠ 2) (hq : ((Nat.card F : ℕ) : ZMod u) ≠ 0)
    (hD : Fintype.card ι < 2 * Nat.lcm 2 (orderOf ((Nat.card F : ℕ) : ZMod u))) :
    ∃ χ : Matrix ι ι F → K, (∀ b c, Cen J a b → Cen J a c → χ (b * c) = χ b * χ c) ∧ χ 1 = 1 ∧
      (∀ b, χ (-b) = -χ b) ∧
      (∀ b, Cen J a b → χ b ^ cycOrder (Nat.card F) (orderOf ((Nat.card F : ℕ) : ZMod u)) = 1) ∧
      ∀ b, Cen J a b → χ b = 1 → b * (a - 1) = a - 1 := by
  classical
  set q := Nat.card F with hqdef
  set e := orderOf ((q : ℕ) : ZMod u) with hedef
  have hu0 := hup.out.ne_zero
  have hroot : ∀ μ : K, ∀ v ∈ ES a μ, v ≠ 0 → μ ^ u = 1 := by
    intro μ v hv hv0
    have h1 : ∀ n : ℕ, emb K (a ^ n) *ᵥ v = μ ^ n • v := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, map_mul, ← mulVec_mulVec, mem_ES.1 hv, mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
    have h2 := h1 u
    rw [ha, map_one, one_mulVec] at h2
    by_contra hcon
    apply hv0
    have h3 : (μ ^ u - 1) • v = 0 := by rw [sub_smul, one_smul, ← h2, sub_self]
    exact (smul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hcon)
  -- an eigenvalue `≠ 1`
  obtain ⟨ζ, v0, hv0E, hv00, hζ1⟩ : ∃ ζ : K, ∃ v ∈ ES a ζ, v ≠ 0 ∧ ζ ≠ 1 := by
    by_contra hcon
    push Not at hcon
    apply ha1
    apply emb_inj (K := K)
    rw [map_one]
    have h3 : (⊤ : Submodule K (ι → K)) ≤ LinearMap.ker (toLin' (emb K a - 1)) := by
      rw [← iSup_ES (K := K) hu ha]
      refine iSup_le fun ν w hw ↦ ?_
      rw [LinearMap.mem_ker, toLin'_apply, sub_mulVec, one_mulVec, mem_ES.1 hw]
      by_cases hw0 : w = 0
      · rw [hw0, smul_zero, sub_zero]
      · rw [hcon ν w hw hw0, one_smul, sub_self]
    refine sub_eq_zero.1 (toLin'.injective ?_)
    rw [map_zero]
    exact LinearMap.ker_eq_top.1 (top_le_iff.1 h3)
  have hζ := hroot ζ v0 hv0E hv00
  have hζ0 : ζ ≠ 0 := by rintro rfl; rw [zero_pow hu0] at hζ; exact zero_ne_one hζ
  have hpos : ∀ μ : K, ∀ v ∈ ES a μ, v ≠ 0 → mlt a μ ≠ 0 := by
    intro μ v hv hv' h0
    rw [← finrank_ES hu ha, Submodule.finrank_eq_zero] at h0
    rw [h0] at hv
    exact hv' ((Submodule.mem_bot K).1 hv)
  obtain ⟨hs1, hs2⟩ := simple_orbit hJ hu ha hI hu2 hζ hζ1 (hpos ζ v0 hv0E hv00) hq hD
  have hd1 : ∀ h ∈ Hq u q hq, finrank K (ES a (zp ζ (h : ZMod u))) = 1 := fun h hh ↦ by
    rw [finrank_ES hu ha, hs1 h hh]
  have hdζ : finrank K (ES a ζ) = 1 := by
    have := hd1 1 (one_mem _)
    rwa [Units.val_one, zp_one] at this
  obtain ⟨i0, hi0⟩ : ∃ i, v0 i ≠ 0 := by
    by_contra h; push Not at h; exact hv00 (funext h)
  let χ : Matrix ι ι F → K := fun b ↦ (emb K b *ᵥ v0) i0 / v0 i0
  have hχ : ∀ b, Cen J a b → emb K b *ᵥ v0 = χ b • v0 := by
    intro b hb
    obtain ⟨c, hc⟩ := line hdζ hv0E hv00 (cen_ES hb hv0E)
    have : χ b = c := by
      change (emb K b *ᵥ v0) i0 / v0 i0 = c
      rw [hc, Pi.smul_apply, smul_eq_mul, mul_div_assoc, div_self hi0, mul_one]
    rw [this, hc]
  have hχ' : ∀ b, ∀ c : K, emb K b *ᵥ v0 = c • v0 → χ b = c := by
    intro b c hc
    change (emb K b *ᵥ v0) i0 / v0 i0 = c
    rw [hc, Pi.smul_apply, smul_eq_mul, mul_div_assoc, div_self hi0, mul_one]
  -- the dual line
  have hneg : (-1 : (ZMod u)ˣ) ∈ Hq u q hq := Subgroup.subset_closure (by simp)
  -- on paired lines the scalars are inverse
  have hpair : ∀ b, Cen J a b → ∀ μ : K, μ ≠ 0 → finrank K (ES a μ) = 1 → finrank K (ES a μ⁻¹) = 1 →
      ∀ v ∈ ES a μ, v ≠ 0 → ∀ w ∈ ES a μ⁻¹, w ≠ 0 → ∀ c c' : K, emb K b *ᵥ v = c • v →
        emb K b *ᵥ w = c' • w → c' * c = 1 := by
    intro b hb μ hμ h1 h2 v hv hv' w hw hw' c c' hc hc'
    obtain ⟨w', hw1, hw2⟩ := pair_inv hJ hu ha hI hμ hv hv'
    obtain ⟨t, rfl⟩ := line h2 hw hw' hw1
    have h3 : v ⬝ᵥ (emb K J *ᵥ w) ≠ 0 := by
      intro h; apply hw2; rw [mulVec_smul, dotProduct_smul, h, smul_zero]
    have h4 := iso_pair (K := K) hb.2 v w
    rw [hc, hc', mulVec_smul, dotProduct_smul, smul_dotProduct, smul_smul, smul_eq_mul] at h4
    exact mul_right_cancel₀ h3 (h4.trans (one_mul _).symm)
  have hzinv : zp ζ ((-1 : (ZMod u)ˣ) : ZMod u) = ζ⁻¹ := by
    rw [Units.val_neg, Units.val_one, zp_neg hζ, zp_one]
  have hdinv : finrank K (ES a ζ⁻¹) = 1 := by rw [← hzinv]; exact hd1 _ hneg
  have hpow : ∀ n : ℕ, (fun i ↦ v0 i ^ q ^ n) ∈ ES a (ζ ^ q ^ n) := fun n ↦
    mem_ES.2 (frob_vec_iter (mem_ES.1 hv0E) n)
  have hzq : ∀ n m : ℕ, ((q ^ n : ℕ) : ZMod u) = ((q ^ m : ℕ) : ZMod u) → ζ ^ q ^ n = ζ ^ q ^ m := by
    intro n m h
    rw [← pow_mod hζ (q ^ n), ← pow_mod hζ (q ^ m), (ZMod.natCast_eq_natCast_iff' _ _ _).1 h]
  refine ⟨χ, ?_, ?_, ?_, ?_, ?_⟩
  · intro b c hb hc
    refine hχ' _ _ ?_
    rw [map_mul, ← mulVec_mulVec, hχ c hc, mulVec_smul, hχ b hb, smul_smul, mul_comm]
  · refine hχ' _ _ ?_
    rw [map_one, one_mulVec, one_smul]
  · intro b
    change (emb K (-b) *ᵥ v0) i0 / v0 i0 = -((emb K b *ᵥ v0) i0 / v0 i0)
    rw [map_neg, neg_mulVec, Pi.neg_apply, neg_div]
  · intro b hb
    have hbn : ∀ n : ℕ, emb K b *ᵥ (fun i ↦ v0 i ^ q ^ n) = χ b ^ q ^ n • fun i ↦ v0 i ^ q ^ n :=
      frob_vec_iter (hχ b hb)
    rw [cycOrder]
    have he0 : e ≠ 0 := by
      rw [hedef, orderOf_ne_zero_iff]
      exact isOfFinOrder_iff_pow_eq_one.2 ⟨u - 1, by have := hup.out.two_le; omega,
        ZMod.pow_card_sub_one_eq_one hq⟩
    split_ifs with heven
    · have hlcm : Nat.lcm 2 e / 2 = e / 2 := by rw [Nat.lcm_eq_right heven.two_dvd]
      rw [hlcm]
      obtain ⟨k, hk⟩ := heven.two_dvd
      have hk2 : e / 2 = k := by omega
      rw [hk2]
      have h1 : ((q : ℕ) : ZMod u) ^ k = -1 := by
        have h2 : (((q : ℕ) : ZMod u) ^ k) * (((q : ℕ) : ZMod u) ^ k) = 1 := by
          rw [← pow_add, ← two_mul, ← hk]; exact pow_orderOf_eq_one _
        refine (mul_self_eq_one_iff.1 h2).resolve_left fun h3 ↦ ?_
        have := orderOf_dvd_of_pow_eq_one h3
        have := Nat.le_of_dvd (by omega) this
        omega
      have h2 : ζ ^ q ^ k = ζ⁻¹ := by
        rw [← hzinv, zp, ← pow_mod hζ (q ^ k)]
        congr 1
        rw [← ZMod.val_natCast, Nat.cast_pow, h1, Units.val_neg, Units.val_one]
      have h3 := hpow k
      rw [h2] at h3
      have := hpair b hb ζ hζ0 hdζ hdinv v0 hv0E hv00 _ h3 (frob_ne hv00 k) _ _ (hχ b hb) (hbn k)
      rw [pow_succ]; exact this
    · have hodd : Odd e := Nat.not_even_iff_odd.1 heven
      have hlcm : Nat.lcm 2 e / 2 = e := by
        rw [Nat.Coprime.lcm_eq_mul ((Nat.coprime_two_left).2 hodd)]; omega
      rw [hlcm]
      have h2 : ζ ^ q ^ e = ζ := by
        have := hzq e 0 (by rw [Nat.cast_pow, pow_zero, Nat.cast_one]; exact pow_orderOf_eq_one _)
        rwa [pow_zero, pow_one] at this
      have h3 := hpow e
      rw [h2] at h3
      obtain ⟨c, hc⟩ := line hdζ hv0E hv00 h3
      have h4 := hbn e
      rw [hc, mulVec_smul, hχ b hb, smul_smul, smul_smul] at h4
      have hc0 : c ≠ 0 := by
        rintro rfl; rw [zero_smul] at hc; exact frob_ne hv00 e hc
      have h5 : c * χ b = χ b ^ q ^ e * c := by
        have := congrFun h4 i0
        rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at this
        exact mul_right_cancel₀ hi0 this
      have h6 : χ b ^ q ^ e = χ b := mul_right_cancel₀ hc0 (by rw [← h5, mul_comm])
      have hχ0 : χ b ≠ 0 := by
        intro h0
        obtain ⟨w, hw1, hw2⟩ := pair_inv hJ hu ha hI hζ0 hv0E hv00
        have h7 := iso_pair (K := K) hb.2 v0 w
        rw [hχ b hb, h0, zero_smul, zero_dotProduct] at h7
        exact hw2 h7.symm
      have hq1 : 1 ≤ q ^ e := Nat.one_le_pow _ _ Nat.card_pos
      refine mul_right_cancel₀ hχ0 ?_
      rw [← pow_succ, Nat.sub_add_cancel hq1, h6, one_mul]
  · intro b hb hb1
    have key : ∀ h ∈ Hq u q hq, ∀ w ∈ ES a (zp ζ (h : ZMod u)), emb K b *ᵥ w = w := by
      have hline : ∀ μ : K, finrank K (ES a μ) = 1 → (∃ v ∈ ES a μ, v ≠ 0 ∧ emb K b *ᵥ v = v) →
          ∀ w ∈ ES a μ, emb K b *ᵥ w = w := by
        rintro μ h1 ⟨v, hv, hv', hbv⟩ w hw
        obtain ⟨c, rfl⟩ := line h1 hv hv' hw
        rw [mulVec_smul, hbv]
      have key' : ∀ h ∈ Hq u q hq, h ∈ Hq u q hq ∧
          ∃ v ∈ ES a (zp ζ (h : ZMod u)), v ≠ 0 ∧ emb K b *ᵥ v = v := by
        refine Hq_induction hq ⟨one_mem _, v0, ?_, hv00, ?_⟩ ?_ ?_
        · rw [Units.val_one, zp_one]; exact hv0E
        · rw [hχ b hb, hb1, one_smul]
        · rintro x ⟨hx, v, hv, hv', hbv⟩
          refine ⟨mul_mem (Subgroup.subset_closure (by simp)) hx, fun i ↦ v i ^ q, ?_, ?_, ?_⟩
          · rw [Units.val_mul, Units.val_mk0, zp_mul hζ]
            exact mem_ES.2 (frob_vec (mem_ES.1 hv))
          · have := frob_ne (F := F) hv' 1
            rwa [pow_one] at this
          · have := frob_vec (c := b) (μ := 1) (v := v) (by rw [hbv, one_smul])
            rwa [one_pow, one_smul] at this
        · rintro x ⟨hx, v, hv, hv', hbv⟩
          have hx' : -x ∈ Hq u q hq := by rw [← neg_one_mul]; exact mul_mem hneg hx
          have hz : zp ζ ((-x : (ZMod u)ˣ) : ZMod u) = (zp ζ (x : ZMod u))⁻¹ := by
            rw [Units.val_neg, zp_neg hζ]
          have hμ0 : zp ζ (x : ZMod u) ≠ 0 := pow_ne_zero _ hζ0
          have hd2 := hd1 _ hx'
          refine ⟨hx', ?_⟩
          rw [hz] at hd2 ⊢
          obtain ⟨w, hw1, hw2⟩ := pair_inv hJ hu ha hI hμ0 hv hv'
          have hw0 : w ≠ 0 := by rintro rfl; simp at hw2
          refine ⟨w, hw1, hw0, ?_⟩
          obtain ⟨c, hc⟩ := line hd2 hw1 hw0 (cen_ES hb hw1)
          have := hpair b hb _ hμ0 (hd1 x hx) hd2 v hv hv' w hw1 hw0 1 c (by rw [hbv, one_smul]) hc
          rw [mul_one] at this
          rw [hc, this, one_smul]
      exact fun h hh ↦ hline _ (hd1 h hh) (key' h hh).2
    apply emb_inj (K := K)
    rw [map_mul, map_sub, map_one]
    have h3 : (⊤ : Submodule K (ι → K)) ≤
        LinearMap.eqLocus (toLin' (emb K b * (emb K a - 1))) (toLin' (emb K a - 1)) := by
      rw [← iSup_ES (K := K) hu ha]
      refine iSup_le fun ν w hw ↦ ?_
      rw [LinearMap.mem_eqLocus, toLin'_apply, toLin'_apply, ← mulVec_mulVec, sub_mulVec, one_mulVec,
        mem_ES.1 hw]
      by_cases hw0 : w = 0
      · subst hw0; simp
      by_cases hν : ν = 1
      · subst hν; simp
      obtain ⟨h, hh, rfl⟩ := hs2 ν (hroot ν w hw hw0) hν (hpos ν w hw hw0)
      rw [mulVec_sub, mulVec_smul, key h hh w hw]
    refine toLin'.injective (LinearMap.ext fun x ↦ h3 (Submodule.mem_top (x := x)))

end Kourovka.Blueprint.TrackE
