import KourovkaLean.Blueprint.LinksOdd
import TauCeti.LinearAlgebra.QuadraticForm.FiniteField
import TauCeti.LinearAlgebra.QuadraticForm.CharTwo

/-!
# A hyperbolic plane splits off; `Quad_count`, `Quad_type`
-/

namespace Kourovka.Blueprint.TrackE

open Module QuadraticMap

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] {Q : QuadraticForm F V}

/-- The polar form has no radical. -/
def PND (Q : QuadraticForm F V) : Prop := ∀ x, (∀ y, polar Q x y = 0) → x = 0

/-- There is a totally singular subspace of dimension `m`. -/
def Plus (Q : QuadraticForm F V) (m : ℕ) : Prop :=
  ∃ U : Submodule F V, finrank F U = m ∧ ∀ u ∈ U, Q u = 0

theorem pnd_of_nondegenerate [Module.Finite F V] (hQ : Q.Nondegenerate) (h : Even (finrank F V)) :
    PND Q := by
  have h1 := (nondegenerate_polar_iff_of_even_finrank h).2 hQ
  exact fun x hx ↦ h1.1 x hx

theorem Q_add (x y : V) : Q (x + y) = Q x + Q y + polar Q x y := by
  rw [polar]; ring

/-- A hyperbolic pair. -/
structure Pair (Q : QuadraticForm F V) (e f : V) : Prop where
  e0 : Q e = 0
  f0 : Q f = 0
  ef : polar Q e f = 1

theorem exists_pair (hP : PND Q) {e : V} (he : e ≠ 0) (he0 : Q e = 0) : ∃ f, Pair Q e f := by
  obtain ⟨y, hy⟩ : ∃ y, polar Q e y ≠ 0 := by
    by_contra h; push Not at h; exact he (hP e h)
  let f := (polar Q e y)⁻¹ • y
  have h1 : polar Q e f = 1 := by
    rw [polar_smul_right, smul_eq_mul, inv_mul_cancel₀ hy]
  refine ⟨f + (-Q f) • e, he0, ?_, ?_⟩
  · have h2 : polar Q f e = 1 := by rw [polar_comm, h1]
    rw [Q_add (Q := Q) f, QuadraticMap.map_smul Q (-Q f) e, he0, polar_smul_right, h2]
    simp
  · rw [polar_add_right, h1, polar_smul_right, polar_self, he0]; simp

/-- The orthogonal complement of the pair. -/
def cpl (Q : QuadraticForm F V) (e f : V) : Submodule F V :=
  LinearMap.ker (Q.polarBilin e) ⊓ LinearMap.ker (Q.polarBilin f)

theorem mem_cpl {e f v : V} : v ∈ cpl Q e f ↔ polar Q e v = 0 ∧ polar Q f v = 0 := Iff.rfl

variable {e f : V} (h : Pair Q e f)
include h

theorem Pair.fe : polar Q f e = 1 := by rw [polar_comm, h.ef]
theorem Pair.ee : polar Q e e = 0 := by rw [polar_self, h.e0, smul_zero]
theorem Pair.ff : polar Q f f = 0 := by rw [polar_self, h.f0, smul_zero]

/-- `V = <e,f> + W`. -/
noncomputable def split : ((F × F) × cpl Q e f) ≃ₗ[F] V where
  toFun x := x.1.1 • e + x.1.2 • f + x.2
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_smul]; abel
  map_smul' r x := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_smul, Submodule.coe_smul, smul_add,
      RingHom.id_apply]
  invFun v := ((polar Q f v, polar Q e v), ⟨v - (polar Q f v • e + polar Q e v • f), by
    rw [mem_cpl]
    constructor
    · rw [polar_sub_right, polar_add_right, polar_smul_right, polar_smul_right, h.ee, h.ef]; simp
    · rw [polar_sub_right, polar_add_right, polar_smul_right, polar_smul_right, h.ff, h.fe]; simp⟩)
  left_inv := by
    rintro ⟨⟨a, b⟩, w, hw⟩
    obtain ⟨h1, h2⟩ := mem_cpl.1 hw
    have e1 : polar Q f (a • e + b • f + w) = a := by
      rw [polar_add_right, polar_add_right, polar_smul_right, polar_smul_right, h.ff, h.fe, h2]; simp
    have e2 : polar Q e (a • e + b • f + w) = b := by
      rw [polar_add_right, polar_add_right, polar_smul_right, polar_smul_right, h.ee, h.ef, h1]; simp
    refine Prod.ext (Prod.ext e1 e2) (Subtype.ext ?_)
    dsimp only
    rw [e1, e2]; abel
  right_inv v := by dsimp only; abel

theorem split_apply (a b : F) (w : cpl Q e f) : split h ((a, b), w) = a • e + b • f + w := rfl

theorem Q_split (a b : F) (w : cpl Q e f) : Q (split h ((a, b), w)) = a * b + Q w := by
  obtain ⟨h1, h2⟩ := mem_cpl.1 w.2
  rw [split_apply, Q_add, Q_add, QuadraticMap.map_smul, QuadraticMap.map_smul, h.e0, h.f0,
    polar_smul_left, polar_smul_right, h.ef, polar_add_left, polar_smul_left, polar_smul_left, h1, h2]
  simp

theorem polar_split (a b a' b' : F) (w w' : cpl Q e f) :
    polar Q (split h ((a, b), w)) (split h ((a', b'), w')) =
      a * b' + b * a' + polar (Q.restrict (cpl Q e f)) w w' := by
  rw [polar, ← map_add]
  simp only [Prod.mk_add_mk, Q_split]
  change _ = _ + (Q (w + w' : V) - Q w - Q w')
  rw [Submodule.coe_add]; ring

theorem pnd_cpl (hP : PND Q) : PND (Q.restrict (cpl Q e f)) := by
  intro w hw
  refine Subtype.ext (hP w fun y ↦ ?_)
  obtain ⟨⟨⟨a, b⟩, w'⟩, rfl⟩ := (split h).surjective y
  have h1 : (w : V) = split h ((0, 0), w) := by rw [split_apply]; simp
  rw [h1, polar_split, hw w']; simp

theorem finrank_cpl [Module.Finite F V] : finrank F (cpl Q e f) + 2 = finrank F V := by
  rw [← (split h).finrank_eq, finrank_prod, finrank_prod, finrank_self]; ring

/-- The number of singular vectors. -/
theorem card_cpl [Finite F] [Finite V] : Nat.card {v : V // Q v = 0} + Nat.card (cpl Q e f) =
    Nat.card F * Nat.card {w : cpl Q e f // Q.restrict (cpl Q e f) w = 0} +
      Nat.card F * Nat.card (cpl Q e f) := by
  classical
  let W := cpl Q e f
  let g : {v : V // Q v = 0} ≃ ({w : W // Q.restrict W w = 0} × F) ⊕ ({a : F // a ≠ 0} × W) :=
    { toFun := fun v ↦
        let x := (split h).symm v.1
        have hx : x.1.1 * x.1.2 + Q x.2 = 0 := by
          have := Q_split h x.1.1 x.1.2 x.2
          rw [← this]
          change Q (split h ((split h).symm v.1)) = 0
          rw [LinearEquiv.apply_symm_apply]; exact v.2
        if ha : x.1.1 = 0 then .inl (⟨x.2, by rw [ha, zero_mul, zero_add] at hx; exact hx⟩, x.1.2)
        else .inr (⟨x.1.1, ha⟩, x.2)
      invFun := fun
        | .inl (w, b) => ⟨split h ((0, b), w.1), by rw [Q_split, zero_mul, zero_add]; exact w.2⟩
        | .inr (a, w) => ⟨split h ((a, -(a.1⁻¹ * Q w)), w), by
            rw [Q_split, mul_neg, mul_inv_cancel_left₀ a.2, neg_add_cancel]⟩
      left_inv := by
        rintro ⟨v, hv⟩
        obtain ⟨⟨⟨a, b⟩, w⟩, rfl⟩ := (split h).surjective v
        have hv' : a * b + Q w = 0 := by rw [← Q_split h]; exact hv
        refine Subtype.ext ?_
        simp only [LinearEquiv.symm_apply_apply]
        by_cases ha : a = 0
        · subst ha; simp
        · simp only [ha, dite_false]
          congr 3
          rw [← mul_neg, ← eq_neg_of_add_eq_zero_left hv', inv_mul_cancel_left₀ ha]
      right_inv := by
        rintro (⟨w, b⟩ | ⟨a, w⟩)
        · simp
        · have := a.2
          simp [this] }
  have h1 : Nat.card {a : F // a ≠ 0} + 1 = Nat.card F := by
    haveI := Fintype.ofFinite F
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq]
    have := Fintype.card_pos (α := F); omega
  rw [Nat.card_congr g, Nat.card_sum, Nat.card_prod, Nat.card_prod]
  change _ + Nat.card W = _ + _ * Nat.card W
  rw [← h1]; ring

/-- A totally singular subspace of `W` and `e`. -/
theorem plus_of_cpl {k : ℕ} (hk : Plus (Q.restrict (cpl Q e f)) k) [Module.Finite F V] :
    Plus Q (k + 1) := by
  obtain ⟨U, hU, h0⟩ := hk
  let g : F × U →ₗ[F] V := (split h).toLinearMap.comp
    (((LinearMap.inl F F F).prodMap U.subtype))
  have hg : Function.Injective g := by
    refine (split h).injective.comp ?_
    rintro ⟨a, u⟩ ⟨b, v⟩ hab
    exact Prod.ext (congrArg (fun z ↦ z.1.1) hab) (Subtype.ext (congrArg Prod.snd hab))
  refine ⟨LinearMap.range g, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj hg, finrank_prod, finrank_self, hU, add_comm]
  · rintro _ ⟨⟨a, u⟩, rfl⟩
    change Q (split h ((a, 0), u.1)) = 0
    rw [Q_split, mul_zero, zero_add]; exact h0 u u.2

/-- The part in `W` of a totally singular subspace that contains `e`. -/
theorem cpl_of_plus {k : ℕ} {U : Submodule F V} (hU : finrank F U = k + 1) (h0 : ∀ u ∈ U, Q u = 0)
    (he : e ∈ U) [Module.Finite F V] : Plus (Q.restrict (cpl Q e f)) k := by
  let g : U →ₗ[F] F := (Q.polarBilin f).comp U.subtype
  have hg : LinearMap.range g = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro a
    refine ⟨a • ⟨e, he⟩, ?_⟩
    change polar Q f (a • e) = a
    rw [polar_smul_right, h.fe, smul_eq_mul, mul_one]
  have h1 := LinearMap.finrank_range_add_finrank_ker g
  rw [hg, finrank_top, finrank_self, hU] at h1
  have hle : (LinearMap.ker g).map U.subtype ≤ cpl Q e f := by
    rintro _ ⟨u, hu, rfl⟩
    refine mem_cpl.2 ⟨?_, hu⟩
    change Q (e + u) - Q e - Q u = 0
    rw [h0 _ (U.add_mem he u.2), h.e0, h0 _ u.2]; simp
  refine ⟨((LinearMap.ker g).map U.subtype).comap (cpl Q e f).subtype, ?_, ?_⟩
  · rw [(Submodule.comapSubtypeEquivOfLe hle).finrank_eq,
      Submodule.finrank_map_subtype_eq]
    omega
  · rintro w ⟨u, -, hu⟩
    have h2 : (u : V) = w := hu
    change Q w = 0
    rw [← h2]; exact h0 _ u.2

omit h

theorem finrank_le_two [Finite F] [Module.Finite F V] (hQ : Q.Anisotropic) : finrank F V ≤ 2 := by
  by_contra hcon
  exact QuadraticForm.not_anisotropic_of_finite Q (by omega) hQ

theorem exists_isotropic (hQ : ¬ Q.Anisotropic) : ∃ e, e ≠ 0 ∧ Q e = 0 := by
  rw [Anisotropic] at hQ; push Not at hQ
  obtain ⟨e, h1, h2⟩ := hQ
  exact ⟨e, h2, h1⟩

theorem exists_mem_ne_zero [Module.Finite F V] {U : Submodule F V} {k : ℕ} (hU : finrank F U = k + 1) :
    ∃ e ∈ U, e ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have : U = ⊥ := (Submodule.eq_bot_iff _).2 hcon
  rw [this, finrank_bot] at hU; omega

theorem count_plus [Finite F] (m : ℕ) : ∀ (V : Type) [AddCommGroup V] [Module F V]
    [Module.Finite F V] (Q : QuadraticForm F V), PND Q → finrank F V = 2 * m → Plus Q m →
      Nat.card F * Nat.card {v : V // Q v = 0} + Nat.card F ^ m =
        Nat.card F ^ (2 * m) + Nat.card F ^ (m + 1) := by
  induction m with
  | zero =>
    intro V _ _ _ Q _ hd _
    haveI := finrank_zero_iff.1 (by simpa using hd : finrank F V = 0)
    haveI : Unique {v : V // Q v = 0} := ⟨⟨⟨0, Q.map_zero⟩⟩, fun a ↦ Subsingleton.elim _ _⟩
    simp [add_comm]
  | succ m ih =>
    rintro V _ _ _ Q hP hd ⟨U, hU, h0⟩
    haveI : Finite V := Module.finite_of_finite F
    obtain ⟨e, heU, he⟩ := exists_mem_ne_zero hU
    obtain ⟨f, h⟩ := exists_pair hP he (h0 e heU)
    have hdW := finrank_cpl h
    have h1 := ih _ (Q.restrict (cpl Q e f)) (pnd_cpl h hP) (by omega) (cpl_of_plus h hU h0 heU)
    have h2 := card_cpl h
    rw [Module.natCard_eq_pow_finrank (K := F) (V := cpl Q e f),
      show finrank F (cpl Q e f) = 2 * m by omega] at h2
    generalize Nat.card {v : V // Q v = 0} = A at *
    generalize Nat.card {w : cpl Q e f // Q.restrict (cpl Q e f) w = 0} = B at *
    generalize Nat.card F = q at *
    zify at h1 h2 ⊢
    linear_combination (q : ℤ) * h1 + (q : ℤ) * h2

theorem count_minus [Finite F] (m : ℕ) : ∀ (V : Type) [AddCommGroup V] [Module F V]
    [Module.Finite F V] (Q : QuadraticForm F V), PND Q → finrank F V = 2 * m → ¬ Plus Q m →
      Nat.card F * Nat.card {v : V // Q v = 0} + Nat.card F ^ (m + 1) =
        Nat.card F ^ (2 * m) + Nat.card F ^ m := by
  induction m with
  | zero =>
    intro V _ _ _ Q _ hd hn
    exact (hn ⟨⊥, finrank_bot _ _, fun u hu ↦ by rw [(Submodule.mem_bot F).1 hu, Q.map_zero]⟩).elim
  | succ m ih =>
    intro V _ _ _ Q hP hd hn
    haveI : Finite V := Module.finite_of_finite F
    by_cases ha : Q.Anisotropic
    · have := finrank_le_two ha
      obtain rfl : m = 0 := by omega
      haveI : Unique {v : V // Q v = 0} :=
        ⟨⟨⟨0, Q.map_zero⟩⟩, fun a ↦ Subtype.ext (ha _ a.2)⟩
      simp [pow_two, add_comm]
    · obtain ⟨e, he, he0⟩ := exists_isotropic ha
      obtain ⟨f, h⟩ := exists_pair hP he he0
      have hdW := finrank_cpl h
      have h1 := ih _ (Q.restrict (cpl Q e f)) (pnd_cpl h hP) (by omega)
        fun hc ↦ hn (plus_of_cpl h hc)
      have h2 := card_cpl h
      rw [Module.natCard_eq_pow_finrank (K := F) (V := cpl Q e f),
        show finrank F (cpl Q e f) = 2 * m by omega] at h2
      generalize Nat.card {v : V // Q v = 0} = A at *
      generalize Nat.card {w : cpl Q e f // Q.restrict (cpl Q e f) w = 0} = B at *
      generalize Nat.card F = q at *
      zify at h1 h2 ⊢
      linear_combination (q : ℤ) * h1 + (q : ℤ) * h2

/-! ## The discriminant -/

/-- `(-1)^m det(polar form)` is a square, in one basis. -/
def Sq (Q : QuadraticForm F V) (m : ℕ) (b : Basis (Fin (2 * m)) F V) : Prop :=
  IsSquare ((-1 : F) ^ m * (LinearMap.BilinForm.toMatrix b Q.polarBilin).det)

theorem isSquare_mul_iff {a c : F} (hc : c ≠ 0) : IsSquare (a * (c * c)) ↔ IsSquare a := by
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨r / c, by field_simp; rw [← pow_two] at hr; rw [hr]; ring⟩
  · rintro ⟨r, rfl⟩
    exact ⟨r * c, by ring⟩

/-- The basis does not matter. -/
theorem sq_basis {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} (b : Basis (Fin (2 * m)) F V)
    (c : Basis ι F V) :
    IsSquare ((-1 : F) ^ m * (LinearMap.BilinForm.toMatrix c Q.polarBilin).det) ↔ Sq Q m b := by
  let r := c.indexEquiv b
  have h1 : (LinearMap.BilinForm.toMatrix c Q.polarBilin).det =
      (LinearMap.BilinForm.toMatrix (c.reindex r) Q.polarBilin).det := by
    rw [← Matrix.det_submatrix_equiv_self r]
    congr 1; ext i j
    simp [LinearMap.BilinForm.toMatrix_apply]
  have h2 := congrArg Matrix.det
    (LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b (c.reindex r) Q.polarBilin)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h2
  have h3 : (b.toMatrix (c.reindex r)).det ≠ 0 := by
    have := congrArg Matrix.det (b.toMatrix_mul_toMatrix_flip (c.reindex r))
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact left_ne_zero_of_mul (this ▸ one_ne_zero)
  rw [h1, ← h2, Sq]
  exact (iff_of_eq (congrArg _ (by ring))).trans (isSquare_mul_iff h3)

theorem sq_cpl {m : ℕ} (h : Pair Q e f) (b : Basis (Fin (2 * (m + 1))) F V)
    (c : Basis (Fin (2 * m)) F (cpl Q e f)) : Sq Q (m + 1) b ↔ Sq (Q.restrict (cpl Q e f)) m c := by
  let p : Basis (Fin 2) F (F × F) := (Pi.basisFun F (Fin 2)).map (LinearEquiv.finTwoArrow F F)
  let B := (p.prod c).map (split h)
  have hM : LinearMap.BilinForm.toMatrix B Q.polarBilin = Matrix.fromBlocks !![0, 1; 1, 0] 0 0
      (LinearMap.BilinForm.toMatrix c (Q.restrict (cpl Q e f)).polarBilin) := by
    have hl : ∀ i, p.prod c (.inl i) = (((p i).1, (p i).2), 0) := fun i ↦ by
      rw [Basis.prod_apply]; rfl
    have hr : ∀ i, p.prod c (.inr i) = ((0, 0), c i) := fun i ↦ by rw [Basis.prod_apply]; rfl
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    change polar Q (split h (p.prod c i)) (split h (p.prod c j)) = _
    rcases i with i | i <;> rcases j with j | j
    · rw [hl, hl, polar_split]
      fin_cases i <;> fin_cases j <;> simp [p, polar]
    · rw [hl, hr, polar_split]; simp [polar]
    · rw [hl, hr, polar_split]; simp [polar]
    · refine (hr i ▸ hr j ▸ polar_split h 0 0 0 0 (c i) (c j)).trans ?_
      rw [zero_mul, zero_add, zero_add]; exact (LinearMap.BilinForm.toMatrix_apply c (Q.restrict (cpl Q e f)).polarBilin i j).symm
  rw [← sq_basis b B, hM, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fin_two_of, Sq]
  exact iff_of_eq (congrArg _ (by ring))

/-- An anisotropic plane has a nonsquare `-disc`. -/
theorem not_sq_of_anisotropic (h2 : (2 : F) ≠ 0) (hQ : Q.Anisotropic) (b : Basis (Fin (2 * 1)) F V) :
    ¬ Sq Q 1 b := by
  let b' : Basis (Fin 2) F V := b
  rintro ⟨s, hs⟩
  have hd : (LinearMap.BilinForm.toMatrix b Q.polarBilin).det =
      polar Q (b' 0) (b' 0) * polar Q (b' 1) (b' 1) - polar Q (b' 0) (b' 1) * polar Q (b' 1) (b' 0) := by
    have := Matrix.det_fin_two (LinearMap.BilinForm.toMatrix b' Q.polarBilin)
    simp only [LinearMap.BilinForm.toMatrix_apply] at this
    exact this
  rw [hd, polar_self, polar_self, polar_comm Q (b' 1), pow_one, nsmul_eq_mul, nsmul_eq_mul] at hs
  push_cast at hs
  set a := Q (b' 0)
  set c := Q (b' 1)
  set B := polar Q (b' 0) (b' 1)
  have hv : Q ((s - B) • b' 0 + (2 * a) • b' 1) = 0 := by
    rw [Q_add, QuadraticMap.map_smul, QuadraticMap.map_smul, polar_smul_left, polar_smul_right]
    simp only [smul_eq_mul]
    linear_combination (-a) * hs
  have h1 := hQ _ hv
  have h3 := b'.linearIndependent
  rw [Fintype.linearIndependent_iff] at h3
  have h4 := h3 ![s - B, 2 * a] (by simpa [Fin.sum_univ_two] using h1) 1
  have ha : a = 0 := by simpa [h2] using h4
  exact b'.ne_zero 0 (hQ _ ha)

theorem plus_iff_sq [Finite F] (h2 : (2 : F) ≠ 0) (m : ℕ) : ∀ (V : Type) [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V) (b : Basis (Fin (2 * m)) F V), PND Q → (Plus Q m ↔ Sq Q m b) := by
  induction m with
  | zero =>
    intro V _ _ Q b _
    haveI : IsEmpty (Fin (2 * 0)) := ⟨fun i ↦ by have := i.2; omega⟩
    refine iff_of_true
      ⟨⊥, finrank_bot _ _, fun u hu ↦ by rw [(Submodule.mem_bot F).1 hu, Q.map_zero]⟩ ?_
    rw [Sq, Matrix.det_isEmpty, pow_zero, one_mul]
    exact IsSquare.one
  | succ m ih =>
    intro V _ _ Q b hP
    haveI := Module.Finite.of_basis b
    have hd : finrank F V = 2 * (m + 1) := by rw [finrank_eq_card_basis b, Fintype.card_fin]
    have key : ∀ e f, Pair Q e f → (Plus (Q.restrict (cpl Q e f)) m ↔ Sq Q (m + 1) b) := by
      intro e f h
      have hdW := finrank_cpl h
      let c := finBasisOfFinrankEq F (cpl Q e f) (show _ = 2 * m by omega)
      rw [sq_cpl h b c]
      exact ih _ _ c (pnd_cpl h hP)
    by_cases hp : Plus Q (m + 1)
    · refine iff_of_true hp ?_
      obtain ⟨U, hU, h0⟩ := hp
      obtain ⟨e, heU, he⟩ := exists_mem_ne_zero hU
      obtain ⟨f, h⟩ := exists_pair hP he (h0 e heU)
      exact (key e f h).1 (cpl_of_plus h hU h0 heU)
    · refine iff_of_false hp ?_
      by_cases ha : Q.Anisotropic
      · have := finrank_le_two ha
        obtain rfl : m = 0 := by omega
        exact not_sq_of_anisotropic h2 ha b
      · obtain ⟨e, he, he0⟩ := exists_isotropic ha
        obtain ⟨f, h⟩ := exists_pair hP he he0
        exact fun hs ↦ hp (plus_of_cpl h ((key e f h).2 hs))

end Kourovka.Blueprint.TrackE

namespace Kourovka.Blueprint

open Module

theorem quad_count : Quad_count := by
  intro F V _ _ _ _ _ Q m hQ hm hd
  have hP := TrackE.pnd_of_nondegenerate hQ (hd ▸ even_two_mul m)
  have hq : 0 < Nat.card F := Nat.card_pos
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have e1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  rw [e1, Nat.add_sub_cancel]
  constructor
  · intro h
    have := TrackE.count_plus (k + 1) V Q hP hd h
    refine Nat.eq_of_mul_eq_mul_left hq ?_
    linear_combination this
  · intro h
    have := TrackE.count_minus (k + 1) V Q hP hd h
    refine Nat.eq_of_mul_eq_mul_left hq ?_
    linear_combination this

theorem quad_type : Quad_type := by
  intro F V _ _ _ _ Q m b hodd hQ hb
  haveI := Module.Finite.of_basis b
  have h2 : (2 : F) ≠ 0 := by
    intro h
    haveI : CharP F 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h
    haveI := Fintype.ofFinite F
    obtain ⟨n, -, hn⟩ := FiniteField.card F 2
    rw [Nat.card_eq_fintype_card, hn] at hodd
    exact (Nat.not_odd_iff_even.2 ((Nat.even_pow.2 ⟨even_two, n.ne_zero⟩))) hodd
  have hd : finrank F V = 2 * m := by rw [finrank_eq_card_basis b, Fintype.card_fin]
  have hP := TrackE.pnd_of_nondegenerate hQ (hd ▸ even_two_mul m)
  refine (TrackE.plus_iff_sq h2 m V Q b hP).trans ?_
  have hM : LinearMap.BilinForm.toMatrix b Q.polarBilin = Matrix.diagonal fun i ↦ 2 * Q (b i) := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, Matrix.diagonal_apply]
    split_ifs with h
    · subst h
      change QuadraticMap.polar Q (b i) (b i) = _
      rw [QuadraticMap.polar_self]; simp
    · exact hb i j h
  rw [TrackE.Sq, hM, Matrix.det_diagonal, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  exact (iff_of_eq (congrArg _ (by ring))).trans (TrackE.isSquare_mul_iff (pow_ne_zero m h2))

end Kourovka.Blueprint
