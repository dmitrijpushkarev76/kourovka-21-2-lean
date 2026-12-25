import KourovkaLean.TrackB.Spin.Quadratic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The fixed vectors in the types `D` and `²D`: dimension and totally singular subspaces
-/

namespace Kourovka.Spin

open Matrix

variable {K : Type*} [Field K] [CharP K 2] {N m : ℕ}
  {w : Fin N ⊕ Fin N → Matrix (Fin m) (Fin m) K} {F : Subfield K} {q : ℕ}
  {τ : Matrix (Fin m) (Fin m) K →+* Matrix (Fin m) (Fin m) K}

/-- `σ` describes the action of `τ` on the vectors. -/
theorem co_tau (h : Form w F q τ) (hw : Fock w) (e : Fin m) (σ : Equiv.Perm (Fin N ⊕ Fin N))
    (hσ : ∀ k, τ (w k) = w (σ k)) {X : Matrix (Fin m) (Fin m) K} (hX : X ∈ V0 w h)
    (k : Fin N ⊕ Fin N) : co w e (σ k) X = co w e k X ^ q := by
  have h1 := expand_L hw e hX.1
  have h2 : X = ∑ j, co w e j X ^ q • w (σ j) := by
    conv_lhs => rw [← hX.2, h1]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [h.smul, hσ]
  conv_lhs => rw [h2]
  rw [map_sum, Finset.sum_eq_single k]
  · rw [map_smul, co_w hw, if_pos rfl, smul_eq_mul, mul_one]
  · intro j _ hj
    rw [map_smul, co_w hw, if_neg (fun h ↦ hj (σ.injective h).symm), smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem co_sum (hw : Fock w) (e : Fin m) (y : Fin N ⊕ Fin N → K) (k : Fin N ⊕ Fin N) :
    co w e k (∑ j, y j • w j) = y k := by
  rw [map_sum, Finset.sum_eq_single k]
  · rw [map_smul, co_w hw, if_pos rfl, smul_eq_mul, mul_one]
  · intro j _ hj
    rw [map_smul, co_w hw, if_neg (Ne.symm hj), smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem w_mem_V0 {h : Form w F q τ} {k : Fin N ⊕ Fin N} (hk : τ (w k) = w k) : w k ∈ V0 w h :=
  ⟨Submodule.subset_span ⟨k, rfl⟩, hk⟩

/-- The coordinates with respect to fixed vectors. -/
def coF (h : Form w F q τ) (hw : Fock w) (e : Fin m) (σ : Equiv.Perm (Fin N ⊕ Fin N))
    (hσ : ∀ k, τ (w k) = w (σ k)) {ι : Type*} (s : ι → Fin N ⊕ Fin N) (hs : ∀ i, σ (s i) = s i) :
    V0 w h →ₗ[F] (ι → F) where
  toFun X i := ⟨co w e (s i) X.1, by
    have := co_tau h hw e σ hσ X.2 (s i)
    rw [hs] at this
    exact (h.memF _).2 this.symm⟩
  map_add' X Y := by ext i; exact map_add (co w e (s i)) _ _
  map_smul' a X := by ext i; exact map_smul (co w e (s i)) (a : K) _

theorem coF_apply (h : Form w F q τ) (hw : Fock w) (e : Fin m) (σ : Equiv.Perm (Fin N ⊕ Fin N))
    (hσ : ∀ k, τ (w k) = w (σ k)) {ι : Type*} (s : ι → Fin N ⊕ Fin N) (hs : ∀ i, σ (s i) = s i)
    (X : V0 w h) (i : ι) : ((coF h hw e σ hσ s hs X i : F) : K) = co w e (s i) X.1 := rfl

/-- A combination of anticommuting vectors of square 0 has square 0. -/
theorem half_sq (hw : Fock w) (s : Fin N → Fin N ⊕ Fin N) (hs : ∀ i j, s j ≠ (s i).swap)
    (x : Fin N → K) (S : Finset (Fin N)) :
    (∑ i ∈ S, x i • w (s i)) * (∑ i ∈ S, x i • w (s i)) = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    set A := ∑ i ∈ S, x i • w (s i) with hA
    have h4 : w (s i) * A + A * w (s i) = 0 := by
      rw [hA, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [mul_smul_comm, smul_mul_assoc, ← smul_add, hw.rel' (hs i j), smul_zero]
    calc (x i • w (s i) + A) * (x i • w (s i) + A)
        = (x i * x i) • (w (s i) * w (s i)) + x i • (w (s i) * A + A * w (s i)) + A * A := by
          simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_smul, smul_add]; abel
      _ = 0 := by rw [hw.sq, h4, ih]; simp

/-! ## Type `D` -/

section Split

variable (h : Form w F q τ) (hw : Fock w) (e : Fin m) (hσ : ∀ k, τ (w k) = w k)

include hσ in
theorem split_bijective :
    Function.Bijective (coF h hw e (Equiv.refl _) hσ (fun k ↦ k) fun _ ↦ rfl) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro X hX
    refine Subtype.ext ?_
    have h1 : ∀ k, co w e k X.1 = 0 := fun k ↦
      congrArg (Subtype.val : F → K) (congrFun hX k)
    have h2 := expand_L hw e X.2.1
    simp only [h1, zero_smul, Finset.sum_const_zero] at h2
    exact h2
  · intro y
    refine ⟨⟨∑ k, (y k : K) • w k, Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨k, rfl⟩), ?_⟩, ?_⟩
    · rw [map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [h.smul, hσ, (h.memF _).1 (y k).2]
    · ext k
      exact co_sum hw e (fun k ↦ (y k : K)) k

include hw e hσ in
theorem split_finrank : Module.finrank F (V0 w h) = 2 * N ∧ Module.Finite F (V0 w h) := by
  let E := LinearEquiv.ofBijective _ (split_bijective h hw e hσ)
  refine ⟨?_, Module.Finite.equiv E.symm⟩
  rw [E.finrank_eq, Module.finrank_fintype_fun_eq_card]
  simp; ring

include hσ in
theorem split_span : Submodule.span K (V0 w h : Set (Matrix (Fin m) (Fin m) K)) =
    Submodule.span K (Set.range w) := by
  refine le_antisymm (Submodule.span_le.2 fun X hX ↦ hX.1) (Submodule.span_le.2 ?_)
  rintro _ ⟨k, rfl⟩
  exact Submodule.subset_span (w_mem_V0 (hσ k))

include hσ in
/-- The `c_i` span a totally singular subspace of dimension `N`. -/
theorem split_singular : ∃ U : Submodule F (V0 w h), Module.finrank F U = N ∧
    ∀ u ∈ U, qf h hw e u = 0 := by
  let c : Fin N → V0 w h := fun i ↦ ⟨w (.inl i), w_mem_V0 (hσ _)⟩
  have hli : LinearIndependent F c := by
    refine LinearIndependent.of_comp (coF h hw e (Equiv.refl _) hσ
      (fun i : Fin N ↦ (.inl i : Fin N ⊕ Fin N)) fun _ ↦ rfl) ?_
    have : (coF h hw e (Equiv.refl _) hσ (fun i : Fin N ↦ (.inl i : Fin N ⊕ Fin N)) fun _ ↦ rfl) ∘ c =
        fun i ↦ Pi.single i 1 := by
      funext i
      ext j
      change co w e (.inl j) (w (.inl i)) = _
      rw [co_w hw]
      by_cases hij : j = i
      · subst hij; simp
      · simp [hij]
    rw [this]
    exact Pi.linearIndependent_single_one _ _
  refine ⟨Submodule.span F (Set.range c), by rw [finrank_span_eq_card hli, Fintype.card_fin], ?_⟩
  intro u hu
  refine Subtype.ext ?_
  rw [qf_apply]
  -- the coefficients of the `a_i` vanish
  have h1 : ∀ i, co w e (.inr i) u.1 = 0 := by
    intro i
    induction hu using Submodule.span_induction with
    | mem x hx => obtain ⟨j, rfl⟩ := hx; exact (co_w hw e _ _).trans (by simp)
    | zero => simp
    | add x y _ _ hx hy =>
      change co w e (.inr i) (x.1 + y.1) = 0
      rw [map_add, hx, hy, add_zero]
    | smul a x _ hx =>
      change co w e (.inr i) ((a : K) • x.1) = 0
      rw [map_smul, hx, smul_zero]
  have h2 := expand_L hw e u.2.1
  rw [Fintype.sum_sum_type] at h2
  simp only [h1, zero_smul, Finset.sum_const_zero, add_zero] at h2
  have h5 := half_sq hw (fun i ↦ .inl i) (fun i j ↦ by simp)
    (fun i ↦ co w e (.inl i) u.1) Finset.univ
  rw [← h2] at h5
  rw [h5]; rfl

end Split

/-! ## Type `²D` -/

section Twisted

/-- The exchange of `c_o` and `a_o`. -/
def swp (o : Fin N) : Equiv.Perm (Fin N ⊕ Fin N) := Equiv.swap (.inl o) (.inr o)

variable (h : Form w F q τ) (hw : Fock w) (e : Fin m) (o : Fin N)
  (hσ : ∀ k, τ (w k) = w (swp o k))

theorem swp_of_ne {i : Fin N} (hi : i ≠ o) : swp o (.inl i) = .inl i ∧ swp o (.inr i) = .inr i := by
  constructor <;> rw [swp, Equiv.swap_apply_of_ne_of_ne] <;> simp [hi]

/-- `{t | t^{q²} = t}` as a space over `F`. -/
def Lsub (h : Form w F q τ) (hq : ∀ a b : K, (a + b) ^ q = a ^ q + b ^ q) : Submodule F K where
  carrier := {t | (t ^ q) ^ q = t}
  zero_mem' := by
    have h0 : (0 : K) ^ q = 0 := (h.memF 0).1 F.zero_mem
    simp [h0]
  add_mem' := fun {a b} ha hb ↦ by
    change ((a + b) ^ q) ^ q = a + b
    rw [hq, hq, ha, hb]
  smul_mem' := fun a t ht ↦ by
    change (((a : K) * t) ^ q) ^ q = (a : K) * t
    rw [mul_pow, mul_pow, ht, (h.memF _).1 a.2, (h.memF _).1 a.2]

variable (hq : ∀ a b : K, (a + b) ^ q = a ^ q + b ^ q)

/-- The fixed indices. -/
def fixIdx (o : Fin N) (x : {i : Fin N // i ≠ o} ⊕ {i : Fin N // i ≠ o}) : Fin N ⊕ Fin N :=
  Sum.map Subtype.val Subtype.val x

theorem swp_fixIdx (x : {i : Fin N // i ≠ o} ⊕ {i : Fin N // i ≠ o}) :
    swp o (fixIdx o x) = fixIdx o x := by
  rcases x with x | x
  · exact (swp_of_ne o x.2).1
  · exact (swp_of_ne o x.2).2

include hw hσ in
theorem last_co (X : V0 w h) : co w e (.inl o) X.1 =
    co w e (.inr o) X.1 ^ q := by
  have := co_tau h hw e (swp o) hσ X.2 (.inr o)
  rwa [swp, Equiv.swap_apply_right] at this

include hw hσ in
theorem last_co' (X : V0 w h) : co w e (.inr o) X.1 =
    co w e (.inl o) X.1 ^ q := by
  have := co_tau h hw e (swp o) hσ X.2 (.inl o)
  rwa [swp, Equiv.swap_apply_left] at this

/-- The coordinates of a fixed vector. -/
def twMap : V0 w h →ₗ[F] (({i : Fin N // i ≠ o} ⊕ {i : Fin N // i ≠ o}) → F) × Lsub h hq :=
  (coF h hw e (swp o) hσ (fixIdx o) (swp_fixIdx o)).prod
    { toFun := fun X ↦ ⟨co w e (.inr o) X.1, by
        change (co w e (.inr o) X.1 ^ q) ^ q = _
        rw [← last_co h hw e o hσ, ← last_co' h hw e o hσ]⟩
      map_add' := fun X Y ↦ Subtype.ext (map_add (co w e (.inr o)) _ _)
      map_smul' := fun a X ↦ Subtype.ext (map_smul (co w e (.inr o)) (a : K) _) }

include hσ in
/-- A vector from its coordinates. -/
theorem tw_sum_mem (y : Fin N ⊕ Fin N → K) (hy : ∀ k, y (swp o k) = y k ^ q) :
    (∑ k, y k • w k) ∈ V0 w h := by
  refine ⟨Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩), ?_⟩
  rw [map_sum]
  conv_rhs => rw [← Equiv.sum_comp (swp o)]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [h.smul, hσ, hy]

/-- Every index is fixed or one of the last two. -/
theorem idx_cases (k : Fin N ⊕ Fin N) : (∃ x, k = fixIdx o x) ∨ k = .inl o ∨ k = .inr o := by
  rcases k with k | k <;> by_cases hk : k = o
  · subst hk; exact .inr (.inl rfl)
  · exact .inl ⟨.inl ⟨k, hk⟩, rfl⟩
  · subst hk; exact .inr (.inr rfl)
  · exact .inl ⟨.inr ⟨k, hk⟩, rfl⟩

include h in
theorem zero_pow_q : (0 : K) ^ q = 0 := (h.memF 0).1 F.zero_mem

include h in
theorem eq_zero_of_co (X : V0 w h) (h1 : ∀ x, co w e (fixIdx o x) X.1 = 0)
    (h2 : co w e (.inr o) X.1 = 0) (hw : Fock w) (hσ : ∀ k, τ (w k) = w (swp o k)) :
    X = 0 := by
  have h3 : co w e (.inl o) X.1 = 0 := by
    rw [last_co h hw e o hσ, h2, zero_pow_q h]
  refine Subtype.ext ?_
  have h4 := expand_L hw e X.2.1
  have h5 : ∀ k, co w e k X.1 = 0 := by
    intro k
    rcases idx_cases o k with ⟨x, rfl⟩ | rfl | rfl
    exacts [h1 x, h3, h2]
  simp only [h5, zero_smul, Finset.sum_const_zero] at h4
  exact h4

theorem tw_bijective : Function.Bijective (twMap h hw e o hσ hq) := by
  classical
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro X hX
    have h1 := congrArg Prod.fst hX
    have h2 := congrArg Prod.snd hX
    exact eq_zero_of_co h e o X (fun x ↦ congrArg (Subtype.val : F → K) (congrFun h1 x))
      (congrArg (Subtype.val : Lsub h hq → K) h2) hw hσ
  · rintro ⟨y, t, ht⟩
    let Y : Fin N ⊕ Fin N → K := Sum.elim
      (fun i ↦ if hi : i ≠ o then (y (.inl ⟨i, hi⟩) : K) else t ^ q)
      (fun i ↦ if hi : i ≠ o then (y (.inr ⟨i, hi⟩) : K) else t)
    have hY1 : ∀ x, Y (fixIdx o x) = y x := by
      rintro (⟨i, hi⟩ | ⟨i, hi⟩) <;> simp [Y, fixIdx, hi]
    have hY2 : Y (.inl o) = t ^ q := by simp [Y]
    have hY3 : Y (.inr o) = t := by simp [Y]
    have hY : ∀ k, Y (swp o k) = Y k ^ q := by
      intro k
      rcases idx_cases o k with ⟨x, rfl⟩ | rfl | rfl
      · rw [swp_fixIdx, hY1, (h.memF _).1 (y x).2]
      · rw [swp, Equiv.swap_apply_left, hY2, hY3]; exact ht.symm
      · rw [swp, Equiv.swap_apply_right, hY2, hY3]
    have hco : ∀ k, co w e k (∑ k, Y k • w k) = Y k := co_sum hw e Y
    refine ⟨⟨_, tw_sum_mem h o hσ Y hY⟩, Prod.ext ?_ ?_⟩
    · ext x
      exact (hco _).trans (hY1 x)
    · exact Subtype.ext ((hco _).trans hY3)

theorem finrank_Lsub [Finite F] (hF : Nat.card F = q) (h2 : 2 ≤ q)
    (hL : Nat.card (Lsub h hq) = q ^ 2) :
    Module.finrank F (Lsub h hq) = 2 ∧ Module.Finite F (Lsub h hq) := by
  haveI : Finite (Lsub h hq) := Nat.finite_of_card_ne_zero (by rw [hL]; positivity)
  haveI : Module.Finite F (Lsub h hq) := Module.Finite.of_finite
  refine ⟨?_, inferInstance⟩
  have h1 := Module.natCard_eq_pow_finrank (K := F) (V := Lsub h hq)
  rw [hL, hF] at h1
  exact (Nat.pow_right_injective h2 h1).symm

theorem card_ne (o : Fin N) : Fintype.card {i : Fin N // i ≠ o} = N - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]

include hw e hσ in
theorem tw_finrank [Finite F] (hF : Nat.card F = q) (h2 : 2 ≤ q)
    (hL : Nat.card (Lsub h hq) = q ^ 2) :
    Module.finrank F (V0 w h) = 2 * N ∧ Module.Finite F (V0 w h) := by
  obtain ⟨h3, h4⟩ := finrank_Lsub h hq hF h2 hL
  let E := LinearEquiv.ofBijective _ (tw_bijective h hw e o hσ hq)
  refine ⟨?_, Module.Finite.equiv E.symm⟩
  rw [E.finrank_eq, Module.finrank_prod, Module.finrank_fintype_fun_eq_card, h3, Fintype.card_sum,
    card_ne]
  have := o.2
  omega

include hσ in
/-- The fixed vectors in the last plane. -/
theorem plane_mem {t : K} (ht : (t ^ q) ^ q = t) : t • w (.inr o) + t ^ q • w (.inl o) ∈ V0 w h := by
  refine ⟨Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)), ?_⟩
  rw [map_add, h.smul, h.smul, hσ, hσ, ht, swp, Equiv.swap_apply_left, Equiv.swap_apply_right, add_comm]

include hσ in
theorem tw_span {t : K} (ht : (t ^ q) ^ q = t) (ht' : t ^ q ≠ t) :
    Submodule.span K (V0 w h : Set (Matrix (Fin m) (Fin m) K)) = Submodule.span K (Set.range w) := by
  refine le_antisymm (Submodule.span_le.2 fun X hX ↦ hX.1) (Submodule.span_le.2 ?_)
  have h1 : (1 : K) ^ q = 1 := one_pow q
  have p1 := Submodule.subset_span (R := K) (plane_mem h o hσ (t := 1) (by rw [h1, h1]))
  have p2 := Submodule.subset_span (R := K) (plane_mem h o hσ ht)
  rw [h1, one_smul, one_smul] at p1
  have hd : t + t ^ q ≠ 0 := by
    intro h; apply ht'
    have := eq_neg_of_add_eq_zero_right h
    rwa [CharTwo.neg_eq] at this
  have e1 : (t + t ^ q) • w (.inr o) = (t • w (.inr o) + t ^ q • w (.inl o)) +
      t ^ q • (w (.inr o) + w (.inl o)) := by
    calc _ = t • w (.inr o) + t ^ q • w (.inr o) + (t ^ q • w (.inl o) + t ^ q • w (.inl o)) := by
          rw [two_mat, add_zero, add_smul]
      _ = _ := by simp only [smul_add]; abel
  have e2 : (t + t ^ q) • w (.inl o) = (t • w (.inr o) + t ^ q • w (.inl o)) +
      t • (w (.inr o) + w (.inl o)) := by
    calc _ = t • w (.inl o) + t ^ q • w (.inl o) + (t • w (.inr o) + t • w (.inr o)) := by
          rw [two_mat, add_zero, add_smul]
      _ = _ := by simp only [smul_add]; abel
  rintro _ ⟨k, rfl⟩
  rcases idx_cases o k with ⟨x, rfl⟩ | rfl | rfl
  · exact Submodule.subset_span (w_mem_V0 (by rw [hσ, swp_fixIdx]))
  · have := Submodule.add_mem _ p2 (Submodule.smul_mem _ t p1)
    rw [← e2] at this
    exact (Submodule.smul_mem_iff _ hd).1 this
  · have := Submodule.add_mem _ p2 (Submodule.smul_mem _ (t ^ q) p1)
    rw [← e1] at this
    exact (Submodule.smul_mem_iff _ hd).1 this

/-- Orthogonal subspaces for the dot product. -/
theorem dot_le {F' : Type*} [Field F'] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S Z : Submodule F' (ι → F')) (hSZ : ∀ s ∈ S, ∀ z ∈ Z, ∑ i, s i * z i = 0) :
    Module.finrank F' S + Module.finrank F' Z ≤ Fintype.card ι := by
  have h1 : S.map (dotProductEquiv F' ι).toLinearMap ≤ Z.dualAnnihilator := by
    rintro _ ⟨s, hs, rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    exact fun z hz ↦ hSZ s hs z hz
  have h2 := Submodule.finrank_mono h1
  have h3 := Subspace.finrank_add_finrank_dualAnnihilator_eq Z
  have h4 : Module.finrank F' (S.map (dotProductEquiv F' ι).toLinearMap) = Module.finrank F' S :=
    LinearEquiv.finrank_map_eq (dotProductEquiv F' ι) S
  rw [Module.finrank_fintype_fun_eq_card] at h3
  omega

theorem qf_formula (X : V0 w h) : ((qf h hw e X : F) : K) =
    ∑ i, co w e (.inl i) X.1 * co w e (.inr i) X.1 := by
  have h1 := expand_L hw e X.2.1
  rw [Fintype.sum_sum_type] at h1
  set A := ∑ i, co w e (.inl i) X.1 • w (.inl i) with hA
  set B := ∑ i, co w e (.inr i) X.1 • w (.inr i) with hB
  have hAL : A ∈ vsp w := Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (w_mem _)
  have hBL : B ∈ vsp w := Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (w_mem _)
  have hA2 : A * A = 0 := half_sq hw (fun i ↦ .inl i) (fun i j ↦ by simp) _ _
  have hB2 : B * B = 0 := half_sq hw (fun i ↦ .inr i) (fun i j ↦ by simp) _ _
  have h2 := anti hw e hAL hBL
  have h3 : X.1 * X.1 = A * B + B * A := by
    rw [h1]
    calc (A + B) * (A + B) = A * A + B * B + (A * B + B * A) := by noncomm_ring
      _ = _ := by rw [hA2, hB2]; simp
  rw [qf_apply, h3, h2, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    Fintype.sum_sum_type]
  have hc1 : ∀ i, co w e (.inr i) A = 0 := fun i ↦ by simp [hA, co_w hw]
  have hc2 : ∀ i, co w e (.inl i) A = co w e (.inl i) X.1 := fun i ↦ by
    simp [hA, co_w hw]
  have hc3 : ∀ i, co w e (.inr i) B = co w e (.inr i) X.1 := fun i ↦ by
    simp [hB, co_w hw]
  simp only [Sum.swap_inl, Sum.swap_inr, hc1, hc2, hc3, zero_mul, Finset.sum_const_zero, add_zero]

include hσ in
/-- There is no totally singular subspace of dimension `N`. -/
theorem tw_no_singular [Module.Finite F (V0 w h)] (hq0 : q ≠ 0) (U : Submodule F (V0 w h))
    (hU : Module.finrank F U = N) (hs : ∀ u ∈ U, qf h hw e u = 0) : False := by
  classical
  let β0 := coF h hw e (swp o) hσ (fun i : {i : Fin N // i ≠ o} ↦ .inr i.1) fun i ↦ (swp_of_ne o i.2).2
  let α0 := coF h hw e (swp o) hσ (fun i : {i : Fin N // i ≠ o} ↦ .inl i.1) fun i ↦ (swp_of_ne o i.2).1
  let β : U →ₗ[F] _ := β0.comp U.subtype
  let α : LinearMap.ker β →ₗ[F] _ := (α0.comp U.subtype).comp (LinearMap.ker β).subtype
  -- the elements of the kernel
  have hker : ∀ Y : U, β Y = 0 → (∀ i, co w e (.inr i) Y.1.1 = 0) ∧
      co w e (.inl o) Y.1.1 = 0 := by
    intro Y hY
    have h1 : ∀ i, i ≠ o → co w e (.inr i) Y.1.1 = 0 := fun i hi ↦
      congrArg (Subtype.val : F → K) (congrFun hY ⟨i, hi⟩)
    have h2 := qf_formula h hw e (Y : V0 w h)
    rw [hs Y Y.2, Finset.sum_eq_single o (fun i _ hi ↦ by rw [h1 i hi, mul_zero])
      (fun hh ↦ absurd (Finset.mem_univ _) hh), last_co h hw e o hσ] at h2
    have h3 : co w e (.inr o) Y.1.1 = 0 := by
      rcases mul_eq_zero.1 h2.symm with h4 | h4
      · exact pow_eq_zero_iff hq0 |>.1 h4
      · exact h4
    refine ⟨fun i ↦ ?_, by rw [last_co h hw e o hσ, h3, zero_pow_q h]⟩
    by_cases hi : i = o
    · rw [hi, h3]
    · exact h1 i hi
  have hα : Function.Injective α := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro Y hY
    obtain ⟨h1, h2⟩ := hker Y.1 Y.2
    refine Subtype.ext (Subtype.ext (eq_zero_of_co h e o Y.1.1 ?_ (h1 o) hw hσ))
    rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact congrArg (Subtype.val : F → K) (congrFun hY ⟨i, hi⟩)
    · exact h1 i
  have hdot := dot_le (LinearMap.range β) (LinearMap.range α) (by
    rintro _ ⟨X, rfl⟩ _ ⟨Y, rfl⟩
    refine Subtype.ext ?_
    obtain ⟨h1, h2⟩ := hker Y.1 Y.2
    have h3 : QuadraticMap.polar (qf h hw e) (X : V0 w h) (Y.1 : V0 w h) = 0 := by
      rw [QuadraticMap.polar, hs _ (U.add_mem X.2 Y.1.2), hs _ X.2, hs _ Y.1.2]; simp
    have h4 := polar_apply h hw e (X : V0 w h) (Y.1 : V0 w h)
    rw [h3, anti hw e (mem_vsp_of_L (X : V0 w h).2.1) (mem_vsp_of_L (Y.1 : V0 w h).2.1),
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Fintype.sum_sum_type] at h4
    simp only [Sum.swap_inl, Sum.swap_inr, h1, mul_zero, Finset.sum_const_zero, zero_add] at h4
    have h5 : ((∑ i, β X i * α Y i : F) : K) = ∑ i : {i : Fin N // i ≠ o},
        co w e (.inr i.1) X.1.1 *
          co w e (.inl i.1) Y.1.1.1 := by
      exact map_sum F.subtype (fun i ↦ β X i * α Y i) Finset.univ
    rw [h5]
    rw [← Finset.sum_subtype (Finset.univ.filter (· ≠ o)) (by simp)
      (fun i ↦ co w e (.inr i) X.1.1 *
          co w e (.inl i) Y.1.1.1)]
    rw [Finset.sum_filter_of_ne]
    · exact h4.symm
    · rintro i - hi rfl
      exact hi (by rw [h2, mul_zero]))
  have h6 := LinearMap.finrank_range_add_finrank_ker β
  rw [LinearMap.finrank_range_of_inj hα, h6, hU, card_ne] at hdot
  have := o.2
  omega

end Twisted

end Kourovka.Spin
