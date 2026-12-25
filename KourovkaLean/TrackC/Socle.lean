import KourovkaLean.Blueprint.Gap
import KourovkaLean.Item1.SolvableRadical
import KourovkaLean.Item1.Bridge
import KourovkaLean.Item2.Main
import TauCeti.RepresentationTheory.CharacterTable.Solvable

/-!
# Vol. II, Part VII: the socle of `G/K`, and the consequence of Lemma VII.2
-/

namespace Kourovka.Blueprint

open TauCeti Allowed Subgroup

theorem socle_normal (X : Type) [Group X] : (socle X).Normal := by
  have h : ∀ N ∈ {N : Subgroup X | N.Normal ∧ N ≠ ⊥ ∧ ∀ N' : Subgroup X, N'.Normal → N' ≤ N →
      N' = ⊥ ∨ N' = N}, N.Normal := fun N hN ↦ hN.1
  rw [socle, sSup_eq_iSup']
  constructor
  intro x hx g
  have h1 : ∀ N : {N : Subgroup X | N.Normal ∧ N ≠ ⊥ ∧ ∀ N' : Subgroup X, N'.Normal → N' ≤ N →
      N' = ⊥ ∨ N' = N}, (N : Subgroup X).map (MulAut.conj g : X →* X) = N := fun N ↦ by
    haveI := N.2.1
    exact Subgroup.Normal.map_conj_eq (H := N.1) g
  have h2 : (⨆ N : {N : Subgroup X | N.Normal ∧ N ≠ ⊥ ∧ ∀ N' : Subgroup X, N'.Normal → N' ≤ N →
      N' = ⊥ ∨ N' = N}, (N : Subgroup X)).map (MulAut.conj g : X →* X) =
      ⨆ N : {N : Subgroup X | N.Normal ∧ N ≠ ⊥ ∧ ∀ N' : Subgroup X, N'.Normal → N' ≤ N →
      N' = ⊥ ∨ N' = N}, (N : Subgroup X) := by
    rw [Subgroup.map_iSup]; exact iSup_congr h1
  rw [← h2]
  exact ⟨x, hx, rfl⟩

/-- A nontrivial normal subgroup of a finite group contains a member of the set that defines the
socle. -/
theorem exists_min_normal {X : Type} [Group X] [Finite X] (n : ℕ) : ∀ N : Subgroup X, N.Normal →
    N ≠ ⊥ → Nat.card N = n → ∃ M ≤ N, M ≠ ⊥ ∧ M ≤ socle X := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro N hN hne hn
  by_cases h : ∀ N' : Subgroup X, N'.Normal → N' ≤ N → N' = ⊥ ∨ N' = N
  · exact ⟨N, le_rfl, hne, le_sSup ⟨hN, hne, h⟩⟩
  · push Not at h
    obtain ⟨N', h1, h2, h3, h4⟩ := h
    have h5 : Nat.card N' < n := by
      rw [← hn]
      refine lt_of_le_of_ne (Subgroup.card_le_of_le h2) fun e ↦ h4 ?_
      exact Subgroup.eq_of_le_of_card_ge h2 e.ge
    obtain ⟨M, a, b, c⟩ := ih _ h5 N' h1 h3 rfl
    exact ⟨M, a.trans h2, b, c⟩

/-- A group whose socle is isomorphic to the nonabelian simple group `T` embeds in `Aut T`, and
the image contains `Inn T`. -/
theorem embeds_aut {X T : Type} [Group X] [Finite X] [Group T] (hT : NonabSimple T)
    (e : socle X ≃* T) :
    ∃ φ : X →* MulAut T, Function.Injective φ ∧ Inn T ≤ φ.range := by
  haveI := socle_normal X
  let c : MulAut (socle X) →* MulAut T :=
    { toFun := fun a ↦ (e.symm.trans a).trans e
      map_one' := by ext; simp
      map_mul' := fun a b ↦ by ext; simp }
  have hc : Function.Injective c := by
    intro a b h
    ext x
    have := DFunLike.congr_fun h (e x)
    simpa [c] using this
  refine ⟨c.comp MulAut.conjNormal, ?_, ?_⟩
  · rw [MonoidHom.coe_comp]
    refine hc.comp ?_
    rw [← MonoidHom.ker_eq_bot_iff]
    by_contra hne
    obtain ⟨M, h1, h2, h3⟩ := exists_min_normal _ (MulAut.conjNormal (H := socle X)).ker
      inferInstance hne rfl
    obtain ⟨⟨a, ha⟩, ha1⟩ := (M.ne_bot_iff_exists_ne_one).1 h2
    have h4 : ∀ s : socle X, a * s = s * a := fun s ↦ by
      have h5 := congrArg Subtype.val (DFunLike.congr_fun (MonoidHom.mem_ker.1 (h1 ha)) s)
      have h6 : a * s * a⁻¹ = s := h5
      exact mul_inv_eq_iff_eq_mul.1 h6
    obtain ⟨-, hs, x, y, hxy⟩ := hT
    have hz : e ⟨a, h3 ha⟩ ∈ center T := by
      rw [mem_center_iff]
      intro t
      have h5 : (⟨a, h3 ha⟩ : socle X) * e.symm t = e.symm t * ⟨a, h3 ha⟩ :=
        Subtype.ext (h4 _)
      simpa using (congrArg e h5).symm
    rcases (inferInstance : (center T).Normal).eq_bot_or_eq_top with h | h
    · rw [h, mem_bot, map_eq_one_iff e e.injective] at hz
      have h7 : a = 1 := congrArg (Subtype.val : socle X → X) hz
      exact ha1 (Subtype.ext h7)
    · exact hxy (mem_center_iff.1 (by rw [h]; exact mem_top y) x)
  · rintro _ ⟨t, rfl⟩
    refine ⟨(e.symm t : X), ?_⟩
    ext s
    have h : MulAut.conjNormal ((e.symm t : socle X) : X) (e.symm s) =
        e.symm t * e.symm s * (e.symm t)⁻¹ := Subtype.ext rfl
    simp [c, h]

theorem socle_almostSimple : Socle_almostSimple := by
  intro G T _ _ _ hT hS
  obtain ⟨hK, ⟨e⟩⟩ := hS
  refine ⟨hK, embeds_aut hT e, (socle (G ⧸ solvableRadical G)).comap (QuotientGroup.mk' _),
    e.toMonoidHom.comp ((QuotientGroup.mk' (solvableRadical G)).subgroupComap _), ?_, ?_, ?_, ?_⟩
  · haveI := socle_normal (G ⧸ solvableRadical G)
    infer_instance
  · intro x hx
    rw [mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).2 hx]
    exact one_mem _
  · refine e.surjective.comp fun y ↦ ?_
    obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective _ (y : G ⧸ solvableRadical G)
    exact ⟨⟨x, by rw [mem_comap, hx]; exact y.2⟩, Subtype.ext hx⟩
  · ext x
    rw [MonoidHom.mem_ker, mem_subgroupOf, MonoidHom.comp_apply]
    refine (map_eq_one_iff e e.injective).trans ?_
    rw [← QuotientGroup.eq_one_iff (N := solvableRadical G)]
    exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩

theorem cor_VII2 : Cor_VII2 := by
  intro T _ N hT ⟨d, hd, H, φ, hφ⟩
  classical
  haveI := hT.1
  let j : GL (Fin d) (ZMod 2) →* GL (Fin d) F2bar :=
    Matrix.GeneralLinearGroup.map (algebraMap (ZMod 2) F2bar)
  have hj : Function.Injective j := by
    intro a b h
    ext i k
    have := congrArg (fun g : GL (Fin d) F2bar ↦ (g : Matrix (Fin d) (Fin d) F2bar) i k) h
    exact (algebraMap (ZMod 2) F2bar).injective this
  haveI : Finite (GL (Fin d) (ZMod 2)) := Finite.of_injective (fun g ↦ g.val) Units.val_injective
  have hq : IsQuotientOfFiniteLinear T d := by
    let e := H.equivMapOfInjective j hj
    exact ⟨H.map j, Finite.of_equiv H e.toEquiv, φ.comp e.symm.toMonoidHom, hφ.comp e.symm.surjective⟩
  have hl := Nat.find_spec (p := IsQuotientOfFiniteLinear T) ⟨d, hq⟩
  obtain ⟨ψ, hψ⟩ := volII_lemmaVII2 T hT.2.1 hT.2.2 (Nat.find ⟨d, hq⟩)
    ⟨hl, fun k hk ↦ Nat.find_min' _ hk⟩
  exact ⟨_, (Nat.find_min' _ hq).trans hd, ψ, hψ⟩

end Kourovka.Blueprint
