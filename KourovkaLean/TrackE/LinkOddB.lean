import KourovkaLean.TrackB.LinkD
import KourovkaLean.TrackE.Spin.Kinds

/-!
# The groups `B n q`, `q` odd, on the natural module of dimension `2n+1`
-/

namespace Kourovka.Blueprint.TrackE

open Matrix Kourovka.Spin TauCeti

/-- The relations of type `B`. -/
theorem cliffB {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {N m : ℕ} (e : Fin m ≃ Finset (Fin N)) :
    Cliff (fun k ↦ cst K (vec e k)) (Option.map Sum.swap) (fun k ↦ k.elim 2 fun _ ↦ 1) where
  two := h2
  ss := by rintro (_ | k) <;> simp
  c0 := by rintro (_ | k) <;> simp [h2]
  cs := by rintro (_ | k) <;> simp
  rel k l := by
    rw [(vec_vectors e).rel_cst]
    congr 1
    rcases k with _ | k <;> rcases l with _ | l <;> simp [vecB]
  comm X hX := commutant e X (fun i ↦ hX (some (.inl i))) fun i ↦ hX (some (.inr i))

/-- The entrywise `q`-th power. -/
noncomputable def frobM (d : ValidLieTypeIndex) (n : ℕ) :
    Matrix (Fin n) (Fin n) d.Closure →+* Matrix (Fin n) (Fin n) d.Closure :=
  (iterateFrobenius d.Closure d.characteristic d.fieldExponent).mapMatrix

variable (d : ValidLieTypeIndex) {n : ℕ}

theorem frobM_apply (X : Matrix (Fin n) (Fin n) d.Closure) (r s) :
    frobM d n X r s = X r s ^ d.fieldOrder := by
  rw [d.fieldOrder_eq_characteristic_pow]
  exact iterateFrobenius_def _ _ _

theorem frobM_smul (a : d.Closure) (X : Matrix (Fin n) (Fin n) d.Closure) :
    frobM d n (a • X) = a ^ d.fieldOrder • frobM d n X := by
  ext r s
  rw [frobM_apply, Matrix.smul_apply, Matrix.smul_apply, frobM_apply, smul_eq_mul, smul_eq_mul, mul_pow]

theorem frobM_cst (X : Matrix (Fin n) (Fin n) ℤ) : frobM d n (cst d.Closure X) = cst d.Closure X :=
  cst_map (iterateFrobenius d.Closure d.characteristic d.fieldExponent) X

theorem two_ne (h : d.characteristic ≠ 2) : (2 : d.Closure) ≠ 0 := by
  intro h2
  have h3 : ((2 : ℕ) : d.Closure) = 0 := by exact_mod_cast h2
  rw [CharP.cast_eq_zero_iff d.Closure d.characteristic] at h3
  exact h ((Nat.prime_dvd_prime_iff_eq (Fact.out : d.characteristic.Prime) Nat.prime_two).1 h3)

theorem two_ne_fixed (h : d.characteristic ≠ 2) : (2 : d.fixedField) ≠ 0 := by
  intro h2
  exact two_ne d h (congrArg (Subtype.val : d.fixedField → d.Closure) h2)

/-- What has to be proved, for the group `Γ` and the dimension `D`. -/
def Out (Γ : Type) [Group Γ] (q D : ℕ) (typ : ∀ (F : Type) [Field F], QuadraticForm F (Fin D → F) → Prop) :
    Prop :=
  ∃ (F : Type) (_ : Field F) (_ : Finite F) (_ : Invertible (2 : F))
    (Q : QuadraticForm F (Fin D → F)) (hQ : Q.Nondegenerate), Nat.card F = q ∧ typ F Q ∧ Res Γ Q hQ

theorem finite_fixed : Finite d.fixedField := by
  refine Nat.finite_of_card_ne_zero ?_
  rw [d.card_fixedField, d.fieldOrder_eq_characteristic_pow]
  exact pow_ne_zero _ (Fact.out : d.characteristic.Prime).ne_zero

open TauCeti.TypeBSpinCarrier in
theorem out_B (d : TypeBLieIndex) (hp : d.val.characteristic ≠ 2) (h3 : 3 ≤ d.carrierRank + 1) :
    Out d.Group d.val.fieldOrder (2 * (d.carrierRank + 1) + 1) fun _ _ _ ↦ True := by
  set n := d.carrierRank with hn
  letI : Invertible (2 : d.val.fixedField) := invertibleOfNonzero (two_ne_fixed d.val hp)
  let w : Option (Fin (n + 1) ⊕ Fin (n + 1)) →
      Matrix (Fin (dimension n)) (Fin (dimension n)) d.val.Closure :=
    fun k ↦ cst d.val.Closure (vec (signSet n) k)
  have hw : Cliff w (Option.map Sum.swap) (fun k ↦ k.elim 2 fun _ ↦ 1) :=
    cliffB (two_ne d.val hp) (signSet n)
  have hF : Frm d.val.fixedField d.val.fieldOrder (frobM d.val (dimension n)) (1 : d.val.Closure) :=
    ⟨fun _ ↦ ValidLieTypeIndex.mem_fixedField, fun a X ↦ frobM_smul d.val a X, one_mul 1⟩
  have I : Idx (Option.map Sum.swap)
      (fun k : Option (Fin (n + 1) ⊕ Fin (n + 1)) ↦ k.elim (2 : d.val.Closure) fun _ ↦ 1)
      (fun i ↦ some (.inl i)) (fun i ↦ some (.inr i)) :=
    ⟨fun i j h ↦ by simpa using h, fun i j h ↦ by simpa using h, fun i j ↦ by simp, fun i ↦ rfl,
      fun i ↦ rfl⟩
  have hU : ∀ g, KeepsL w (TypeB.inc d g) := fun g k ↦
    ((mem_keeps.1 (TypeB.points_keep n d.val.Closure (TypeB.inc_mem d g))) k).1
  have hτ : ∀ g X, frobM d.val (dimension n) (cj (TypeB.inc d g) X) =
      cj (TypeB.inc d g) (frobM d.val (dimension n) X) := fun g X ↦
    TypeD.tau_cj (frobM d.val (dimension n)) _ (by
      ext r s
      rw [frobM_apply]
      exact ValidLieTypeIndex.mem_fixedField.1 ((d.mem_fixedSubgroup_steinberg_iff g.1).1 g.2 r s)) X
  have e : Fin (dimension n) := (signSet n).symm ∅
  have g1 : ∀ i (hi : i + 1 < n + 1),
      InG (TypeB.inc d) (w (some (.inl ⟨i, by omega⟩)) * w (some (.inr ⟨i + 1, by omega⟩))) := by
    intro i hi
    have := TypeB.root_inG d (.inl ⟨i, by omega⟩)
    rw [TypeB.root_eq, TypeB.fac, dif_pos hi, one_smul, cst_mul] at this
    exact this
  have g2 : ∀ i (hi : i + 1 < n + 1),
      InG (TypeB.inc d) (w (some (.inl ⟨i + 1, by omega⟩)) * w (some (.inr ⟨i, by omega⟩))) := by
    intro i hi
    have := TypeB.root_inG d (.inr ⟨i, by omega⟩)
    rw [TypeB.root_eq, TypeB.fac, dif_pos hi, one_smul, cst_mul] at this
    exact this
  have g3 : InG (TypeB.inc d) (w (some (.inl ⟨n + 1 - 1, by omega⟩)) * w none) := by
    have := TypeB.root_inG d (.inl ⟨n, by omega⟩)
    rw [TypeB.root_eq, TypeB.fac, dif_neg (lt_irrefl (n + 1)), one_smul, cst_mul] at this
    exact this
  have hoo : w none * w none = 1 := by
    change cst d.val.Closure (vec (signSet n) none) * cst d.val.Closure (vec (signSet n) none) = 1
    rw [(vec_vectors (signSet n)).sq_cst]; simp [vecQ]
  obtain ⟨Q, -, hQ, -, hR⟩ := link_main (TypeB.inc_injective d) hF hw e hU hτ
    (fun z _ hz ↦ center_B_odd hw e I h3 (o := none) (fun i ↦ by simp) (fun i ↦ by simp)
      (by
        rintro (_ | i | i)
        exacts [.inl rfl, .inr (.inl ⟨i, rfl⟩), .inr (.inr ⟨i, rfl⟩)]) hoo
      (fun i j hij ↦ chainL hw e I (n + 1) le_rfl g1 g2 i j i.2 j.2 hij) g3 (hU z) hz)
    (fun k ↦ ⟨w k, wL k, by rw [one_smul]; exact frobM_cst d.val _⟩)
    (fun k ↦ Submodule.subset_span ⟨k, rfl⟩) (D := 2 * (n + 1) + 1) (by simp; ring)
  exact ⟨d.val.fixedField, inferInstance, finite_fixed d.val, inferInstance, Q, hQ,
    d.val.card_fixedField, trivial, hR⟩

end Kourovka.Blueprint.TrackE
