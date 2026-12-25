import KourovkaLean.TrackA.TitsCore
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Divisible groups of commuting `p'`-elements in a connected reductive group

The tools for `IV_torus_link`: such a group is diagonalizable, lies in a maximal torus, and equals it
if it has enough `n`-torsion. All maximal tori are conjugate.
-/

namespace Kourovka.Blueprint.TB4

open Subgroup Allowed
open scoped Pointwise

variable {p : ℕ} [hp : Fact p.Prime] {N : ℕ}

local notation "k" => AlgebraicClosure (ZMod p)

theorem diagz_comm {S : Subgroup (GL (Fin N) k)} (hc : ∀ s ∈ S, ∀ t ∈ S, s * t = t * s)
    (hs : ∀ s ∈ S, ∃ n, ¬ p ∣ n ∧ s ^ n = 1) : IsDiagonalizable S := by
  classical
  let f : S → Module.End k (Fin N → k) := fun s ↦
    Matrix.toLin' ((s : GL (Fin N) k) : Matrix (Fin N) (Fin N) k)
  have hss : ∀ s, (f s).IsSemisimple := by
    intro s
    obtain ⟨n, hn, hsn⟩ := hs s s.2
    have hf : f s ^ n = 1 := by
      have h1 := congrArg Units.val hsn
      rw [Units.val_pow_eq_pow_val, Units.val_one] at h1
      change (Matrix.toLin' _) ^ n = 1
      rw [← Matrix.toLin'_pow, h1, Matrix.toLin'_one]; rfl
    refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      (p := Polynomial.X ^ n - Polynomial.C 1) ?_ (by simp [hf])
    exact (Polynomial.separable_X_pow_sub_C' p n 1 hn one_ne_zero).squarefree
  have hgen : ∀ s μ, (f s).maxGenEigenspace μ = (f s).eigenspace μ := fun s μ ↦
    (hss s).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace μ
  have htop := Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
    f (fun a b _ ↦ by
      change f a * f b = f b * f a
      change Matrix.toLin' _ ∘ₗ Matrix.toLin' _ = Matrix.toLin' _ ∘ₗ Matrix.toLin' _
      rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, ← Units.val_mul, ← Units.val_mul,
        hc a a.2 b b.2]) (fun s ↦ by
      simp only [hgen]; exact (hss s).iSup_eigenspace_eq_top)
  let E : Set (Fin N → k) := {v | ∃ χ : S → k, ∀ s, f s v = χ s • v}
  have hE : Submodule.span k E = ⊤ := by
    rw [eq_top_iff, ← htop]
    refine iSup_le fun χ v hv ↦ Submodule.subset_span ⟨χ, fun s ↦ ?_⟩
    have h1 := (Submodule.mem_iInf _).1 hv s
    rw [hgen] at h1
    exact Module.End.mem_eigenspace_iff.1 h1
  obtain ⟨b, hbE, hbs, hbl⟩ := exists_linearIndependent k E
  let B : Module.Basis b k (Fin N → k) := Module.Basis.mk hbl (by rw [Subtype.range_coe, hbs, hE])
  haveI : Finite b := Module.Finite.finite_basis B
  haveI := Fintype.ofFinite b
  have hcard : Fintype.card b = Fintype.card (Fin N) := by
    rw [← Module.finrank_eq_card_basis B, Module.finrank_fin_fun, Fintype.card_fin]
  let B' : Module.Basis (Fin N) k (Fin N → k) := B.reindex (Fintype.equivOfCardEq hcard)
  have hB' : ∀ i, ∃ χ : S → k, ∀ s, f s (B' i) = χ s • B' i := fun i ↦ by
    have : B' i ∈ E := by
      rw [Module.Basis.reindex_apply, Module.Basis.mk_apply]; exact hbE (Subtype.property _)
    exact this
  choose χ hχ using hB'
  let std := Pi.basisFun k (Fin N)
  let P : GL (Fin N) k := ⟨B'.toMatrix std, std.toMatrix B',
    Module.Basis.toMatrix_mul_toMatrix_flip _ _, Module.Basis.toMatrix_mul_toMatrix_flip _ _⟩
  refine ⟨P, fun u hu ↦ ?_⟩
  have h1 : ((P * u * P⁻¹ : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) =
      LinearMap.toMatrix B' B' (f ⟨u, hu⟩) := by
    rw [← basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix (b' := std) (c' := std)]
    have h2 : LinearMap.toMatrix std std (f ⟨u, hu⟩) = (u : Matrix (Fin N) (Fin N) k) :=
      LinearMap.toMatrix'_toLin' _
    rw [h2]; rfl
  rw [h1]
  intro i j hij
  rw [LinearMap.toMatrix_apply, hχ, map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
    Finsupp.single_eq_of_ne hij, smul_zero]

/-- As `exists_generic`, with divisibility instead of connectedness. -/
theorem generic_div {S : Subgroup (GL (Fin N) k)} (hS : IsDiagonalizable S)
    (hdiv : ∀ s ∈ S, ∀ n : ℕ, n ≠ 0 → ∃ t ∈ S, t ^ n = s) :
    ∃ s ∈ S, ∀ g, g * s = s * g → ∀ t ∈ S, g * t = t * g := by
  classical
  obtain ⟨P, hP⟩ := hS
  let R : Finset (Fin N × Fin N) :=
    Finset.univ.filter fun ij ↦ eqEntries hP ij.1 ij.2 ≠ S
  have hle : ∀ i j, eqEntries hP i j ≤ S := fun i j t ht ↦ ht.1
  obtain ⟨s, hs, hsS⟩ : ∃ s ∈ S, ∀ ij ∈ R, s ∉ eqEntries hP ij.1 ij.2 := by
    by_contra hne
    push Not at hne
    have hcov : ⋃ ij ∈ R, (fun _ ↦ (1 : S)) ij •
        (((eqEntries hP ij.1 ij.2).subgroupOf S : Subgroup S) : Set S) = Set.univ := by
      rw [Set.eq_univ_iff_forall]
      intro t
      obtain ⟨ij, hij, h1⟩ := hne t t.2
      rw [Set.mem_iUnion₂]
      exact ⟨ij, hij, by rw [one_smul]; exact mem_subgroupOf.2 h1⟩
    obtain ⟨ij, hij, hfi⟩ := Subgroup.exists_finiteIndex_of_leftCoset_cover hcov
    refine (Finset.mem_filter.1 hij).2 (le_antisymm (hle _ _) fun t ht ↦ ?_)
    set K := (eqEntries hP ij.1 ij.2).subgroupOf S with hK
    haveI : K.Normal := ⟨fun n hn g ↦ by
      have : g * n * g⁻¹ = n := by
        rw [mul_inv_eq_iff_eq_mul]
        exact Subtype.ext (Blueprint.diag_comm hP g.2 n.2)
      rwa [this]⟩
    obtain ⟨u, hu, hut⟩ := hdiv t ht K.index hfi.index_ne_zero
    have h1 : (⟨u, hu⟩ : S) ^ K.index ∈ K := K.pow_index_mem _
    have h2 := mem_subgroupOf.1 h1
    have h3 : ((⟨u, hu⟩ : S) ^ K.index : S) = ⟨t, ht⟩ := Subtype.ext (by simpa using hut)
    rw [h3] at h2; exact h2
  refine ⟨s, hs, fun g hg ↦ comm_of_generic hP hs (fun i j hij t ht ↦ ?_) hg⟩
  by_contra h
  refine hsS (i, j) (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h1 ↦ h ?_⟩) ⟨hs, hij⟩
  have : t ∈ eqEntries hP i j := by rw [h1]; exact ht
  exact this.2


/-- `C_H(s)` is stable under a Frobenius map that fixes `s`. -/
theorem cen_frob {H : Subgroup (GL (Fin N) k)}
    (hss : ∀ s ∈ H, IsSemisimpleElt s → IsConnReductive (centralizer {s} ⊓ H) ∧
      ∀ T, IsMaxTorus T (centralizer {s} ⊓ H) → s ∈ T ∧ IsMaxTorus T H)
    (hfr : ∀ g ∈ H, frobGL 1 g ∈ H) {s : GL (Fin N) k} {m : ℕ} (hs : frobGL m s = s) :
    ∀ x ∈ centralizer {s} ⊓ H, frobGL m x ∈ centralizer {s} ⊓ H := by
  intro x hx
  rw [mem_cen] at hx ⊢
  refine ⟨?_, frobGL_mem hfr m x hx.2⟩
  nth_rw 1 [← hs]; nth_rw 2 [← hs]
  rw [← map_mul, hx.1, map_mul]

/-- A divisible diagonalizable subgroup lies in a maximal torus. -/
theorem le_maxTorus {H : Subgroup (GL (Fin N) k)}
    (hss : ∀ s ∈ H, IsSemisimpleElt s → IsConnReductive (centralizer {s} ⊓ H) ∧
      ∀ T, IsMaxTorus T (centralizer {s} ⊓ H) → s ∈ T ∧ IsMaxTorus T H)
    (hfr : ∀ g ∈ H, frobGL 1 g ∈ H) (hU : Ext_UnipotentCount) (hTC : Ext_TorusCount)
    (hTP : Ext_TorusParametrization) {S : Subgroup (GL (Fin N) k)} (hSH : S ≤ H)
    (hS : IsDiagonalizable S) (hdiv : ∀ s ∈ S, ∀ n : ℕ, n ≠ 0 → ∃ t ∈ S, t ^ n = s) :
    ∃ T, IsMaxTorus T H ∧ S ≤ T := by
  obtain ⟨s, hs, hgen⟩ := generic_div hS hdiv
  obtain ⟨hC, hCT⟩ := hss s (hSH hs) (semisimple_of_mem hS hs)
  obtain ⟨m, hm, hfix⟩ := exists_frobGL_fix (p := p) {s}
  have hCm := cen_frob hss hfr (hfix s (by simp))
  obtain ⟨T, hT, -⟩ := (hTP p N _ _ hC (steinberg_frobSub _ hm hCm)).1
  have hTH := (hCT T hT).2
  refine ⟨T, hTH, fun u hu ↦ centralizer_torus hU hTC hTP hss hfr hTH u (hSH hu) fun t ht ↦ ?_⟩
  exact (hgen t (mem_cen.1 (hT.2.1 ht)).1 u hu).symm

/-- A maximal torus is stable under the Frobenius maps that fix a generic element. -/
theorem stable_frob {H : Subgroup (GL (Fin N) k)}
    (hss : ∀ s ∈ H, IsSemisimpleElt s → IsConnReductive (centralizer {s} ⊓ H) ∧
      ∀ T, IsMaxTorus T (centralizer {s} ⊓ H) → s ∈ T ∧ IsMaxTorus T H)
    (hfr : ∀ g ∈ H, frobGL 1 g ∈ H) (hTP : Ext_TorusParametrization) {T₀ : Subgroup (GL (Fin N) k)}
    (h0 : IsMaxTorus T₀ H) {s : GL (Fin N) k} (hs : s ∈ T₀)
    (hgen : ∀ g, g * s = s * g → ∀ t ∈ T₀, g * t = t * g) {m : ℕ} (hm : 1 ≤ m)
    (hfs : frobGL m s = s) : IsStable (frobSub H m (frobGL_mem hfr m)) T₀ := by
  have hsH := h0.2.1 hs
  obtain ⟨hC, hCT⟩ := hss s hsH (semisimple_of_mem h0.1.2 hs)
  have hCH : centralizer {s} ⊓ H ≤ H := inf_le_right
  have uniq : ∀ T, IsMaxTorus T (centralizer {s} ⊓ H) → T = T₀ := by
    intro T hT
    obtain ⟨-, hTH⟩ := hCT T hT
    refine h0.2.2 T hT.1 hTH.2.1 fun t ht ↦ ?_
    refine ((hss t (h0.2.1 ht) (semisimple_of_mem h0.1.2 ht)).2 T
      (IsMaxTorus.mono hTH (fun x hx ↦ ?_) inf_le_right)).1
    have hx' := hT.2.1 hx
    exact mem_cen.2 ⟨hgen x (mem_cen.1 hx').1 t ht, hCH hx'⟩
  have hCm := cen_frob hss hfr hfs
  obtain ⟨T, hT, hTs⟩ := (hTP p N _ _ hC (steinberg_frobSub _ hm hCm)).1
  obtain rfl := uniq T hT
  rw [stable_iff hT.2.1] at hTs
  rw [stable_iff h0.2.1]
  exact hTs

/-- All maximal tori are conjugate. -/
theorem maxTorus_conj {H : Subgroup (GL (Fin N) k)}
    (hss : ∀ s ∈ H, IsSemisimpleElt s → IsConnReductive (centralizer {s} ⊓ H) ∧
      ∀ T, IsMaxTorus T (centralizer {s} ⊓ H) → s ∈ T ∧ IsMaxTorus T H)
    (hfr : ∀ g ∈ H, frobGL 1 g ∈ H) (hTP : Ext_TorusParametrization) (hH : IsConnReductive H)
    {T T₀ : Subgroup (GL (Fin N) k)} (hT : IsMaxTorus T H) (h0 : IsMaxTorus T₀ H) :
    ∃ g : H, T = cj (g : GL (Fin N) k) T₀ := by
  classical
  obtain ⟨s, hs, hgen⟩ := exists_generic hT.1
  obtain ⟨s0, hs0, hgen0⟩ := exists_generic h0.1
  obtain ⟨m, hm, hfix⟩ := exists_frobGL_fix (p := p) {s, s0}
  have h1 := stable_frob hss hfr hTP hT hs hgen hm (hfix s (by simp))
  have h2 := stable_frob hss hfr hTP h0 hs0 hgen0 hm (hfix s0 (by simp))
  obtain ⟨g, hg⟩ := ((hTP p N H _ hH (steinberg_frobSub H hm _)).2 T₀ h0 h2).1 T hT h1
  refine ⟨g, ?_⟩
  ext x
  constructor
  · intro hx
    have h3 : (⟨x, hT.2.1 hx⟩ : H) ∈ cj g (T₀.subgroupOf H) := by
      change _ ∈ (T₀.subgroupOf H).map (MulAut.conj g).toMonoidHom
      rw [← hg]; exact mem_subgroupOf.2 hx
    have h4 : g⁻¹ * ⟨x, hT.2.1 hx⟩ * g ∈ T₀.subgroupOf H := mem_cj.1 h3
    exact mem_cj.2 h4
  · intro hx
    have hxH : x ∈ H := (maxTorus_cj h0 g.2).2.1 hx
    have h3 : (⟨x, hxH⟩ : H) ∈ T.subgroupOf H := by
      have h5 : (g : GL (Fin N) k)⁻¹ * x * g ∈ T₀ := mem_cj.1 hx
      have h4 : g⁻¹ * ⟨x, hxH⟩ * g ∈ T₀.subgroupOf H := h5
      rw [hg]; exact mem_cj.2 h4
    exact h3

/-! ### Torsion -/

/-- The diagonal entries are characters. -/
theorem dg_char {T : Subgroup (GL (Fin N) k)} {P : GL (Fin N) k}
    (hP : ∀ t ∈ T, Matrix.IsDiag ((P * t * P⁻¹ : GL (Fin N) k) : Matrix (Fin N) (Fin N) k))
    (i : Fin N) : ∃ χ ∈ charSub T, ∀ t : T, ((χ t : kˣ) : k) = dg P t i := by
  have hne : ∀ t : T, dg P t i ≠ 0 := by
    intro t h
    have h1 := dg_mul hP t.2 (T.inv_mem t.2) i
    rw [mul_inv_cancel, dg_one, h, zero_mul] at h1
    exact one_ne_zero h1
  refine ⟨{ toFun := fun t ↦ Units.mk0 _ (hne t)
            map_one' := Units.ext (dg_one i)
            map_mul' := fun a b ↦ Units.ext (dg_mul hP a.2 b.2 i) }, ?_, fun t ↦ rfl⟩
  refine isCharacter_iff.2 ⟨MvPolynomial.rename Sum.inl (conjPoly P⁻¹ (i, i)), fun t ↦ ?_⟩
  rw [MvPolynomial.eval_rename]
  refine Eq.trans ?_ (eval_conjPoly P⁻¹ (t : GL (Fin N) k) (i, i)).symm
  rw [inv_inv]; rfl

/-- A torus of rank `r` has at most `n^r` elements with `t^n = 1`. -/
theorem torsion_le {T : Subgroup (GL (Fin N) k)} (hT : IsDiagonalizable T) {r : ℕ} (hr : IsRank T r)
    {n : ℕ} (hn : n ≠ 0) : Finite {t : T // t ^ n = 1} ∧ Nat.card {t : T // t ^ n = 1} ≤ n ^ r := by
  classical
  obtain ⟨P, hP⟩ := hT
  obtain ⟨e⟩ := hr
  haveI : NeZero n := ⟨hn⟩
  let χ : Fin r → charSub T := fun i ↦ e (Multiplicative.ofAdd (Pi.single i 1))
  have hgen : ∀ ψ : charSub T, ∃ c : Fin r → ℤ, ψ = ∏ i, χ i ^ c i := by
    intro ψ
    obtain ⟨c, hc⟩ := e.surjective ψ
    refine ⟨Multiplicative.toAdd c, ?_⟩
    rw [← hc]
    have h1 : c = ∏ i, Multiplicative.ofAdd (Pi.single i 1 : Fin r → ℤ) ^ (Multiplicative.toAdd c) i := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_prod]
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [h1]
    rw [map_prod]
    simp only [map_zpow, χ]
  let g : {t : T // t ^ n = 1} → (Fin r → rootsOfUnity n k) := fun t i ↦
    ⟨(χ i).1 t.1, by rw [mem_rootsOfUnity, ← map_pow, t.2, map_one]⟩
  have hg : Function.Injective g := by
    intro t u htu
    have h1 : ∀ i, (χ i).1 t.1 = (χ i).1 u.1 := fun i ↦ congrArg Subtype.val (congrFun htu i)
    have h2 : ∀ ψ : charSub T, ψ.1 t.1 = ψ.1 u.1 := by
      intro ψ
      obtain ⟨c, rfl⟩ := hgen ψ
      have h3 : ∀ x : T, (∏ i, χ i ^ c i : charSub T).1 x = ∏ i, (χ i).1 x ^ c i := by
        intro x
        have h4 : (∏ i, χ i ^ c i : charSub T).1 = ∏ i, (χ i ^ c i : charSub T).1 :=
          map_prod (charSub T).subtype _ _
        rw [h4]
        exact map_prod (MonoidHom.eval x) _ _
      rw [h3, h3]; simp only [h1]
    refine Subtype.ext (Subtype.ext (ext_dg hP t.1.2 u.1.2 fun i ↦ ?_))
    obtain ⟨ψ, hψ, h3⟩ := dg_char hP i
    rw [← h3, ← h3]
    exact congrArg Units.val (h2 ⟨ψ, hψ⟩)
  haveI : Finite (rootsOfUnity n k) := inferInstance
  refine ⟨Finite.of_injective g hg, (Nat.card_le_card_of_injective g hg).trans ?_⟩
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin r), Fintype.card_fin]
  exact Nat.pow_le_pow_left (card_rootsOfUnity k n) r

/-- The image `S` of an injective `(k^*)^l` is the maximal torus `T ⊇ S`, if `rank T ≤ l`. -/
theorem eq_of_torsion {T S : Subgroup (GL (Fin N) k)} (hT : IsDiagonalizable T) (hST : S ≤ T)
    {r l : ℕ} (hr : IsRank T r) (hrl : r ≤ l) (φ : (Fin l → kˣ) →* GL (Fin N) k)
    (hφ : Function.Injective φ) (hφS : φ.range = S) : S = T := by
  refine le_antisymm hST fun t ht ↦ ?_
  obtain ⟨n, hn⟩ : ∃ n, n = orderOf t := ⟨_, rfl⟩
  have hn0 : n ≠ 0 := hn ▸ (isOfFinOrder_GL t).orderOf_pos.ne'
  have hpn : ¬ p ∣ n := by
    intro h
    have h1 : t ^ (orderOf t / p) = 1 := no_p_element hT (T.pow_mem ht _) (by
      rw [← pow_mul, Nat.div_mul_cancel (hn ▸ h), pow_orderOf_eq_one])
    have h2 := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (hn ▸ hn0)) (hn ▸ h)) hp.out.pos)
      (orderOf_dvd_of_pow_eq_one h1)
    have h3 := Nat.div_lt_self (Nat.pos_of_ne_zero (hn ▸ hn0 : orderOf t ≠ 0)) hp.out.one_lt
    omega
  haveI : NeZero n := ⟨hn0⟩
  haveI : NeZero ((n : ℕ) : k) := ⟨fun h ↦ hpn ((CharP.cast_eq_zero_iff k p n).1 h)⟩
  obtain ⟨hfin, hle⟩ := torsion_le hT hr hn0
  haveI := hfin
  let g : (Fin l → rootsOfUnity n k) → {t : T // t ^ n = 1} := fun s ↦
    ⟨⟨φ fun i ↦ (s i : kˣ), hST (hφS ▸ ⟨_, rfl⟩)⟩, by
      refine Subtype.ext ?_
      rw [SubmonoidClass.coe_pow, ← map_pow]
      refine (congrArg φ (funext fun i ↦ ?_)).trans (map_one φ)
      exact (mem_rootsOfUnity n _).1 (s i).2⟩
  have hg : Function.Injective g := by
    intro s u h
    have h1 := hφ (congrArg (fun z ↦ ((z.1 : T) : GL (Fin N) k)) h)
    exact funext fun i ↦ Subtype.ext (congrFun h1 i)
  have hcard : Nat.card (Fin l → rootsOfUnity n k) = n ^ l := by
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin l), Fintype.card_fin,
      HasEnoughRootsOfUnity.natCard_rootsOfUnity]
  have hs : Function.Surjective g := by
    haveI := Fintype.ofFinite (Fin l → rootsOfUnity n k)
    haveI := Fintype.ofFinite {t : T // t ^ n = 1}
    refine ((Fintype.bijective_iff_injective_and_card g).2 ⟨hg, le_antisymm
      (Fintype.card_le_of_injective g hg) ?_⟩).2
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard]
    exact hle.trans (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hn0) hrl)
  obtain ⟨s, hs⟩ := hs ⟨⟨t, ht⟩, Subtype.ext (by
    rw [SubmonoidClass.coe_pow, OneMemClass.coe_one, hn]; exact pow_orderOf_eq_one t)⟩
  have h1 : φ (fun i ↦ (s i : kˣ)) = t := congrArg (fun z ↦ ((z.1 : T) : GL (Fin N) k)) hs
  rw [← h1, ← hφS]; exact ⟨_, rfl⟩

end Kourovka.Blueprint.TB4
