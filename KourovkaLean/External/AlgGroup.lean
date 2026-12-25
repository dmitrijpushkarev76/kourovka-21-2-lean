import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Solvable
import Mathlib.Algebra.Group.Subgroup.Pointwise

/-!
# Linear algebraic groups as subgroups of `GL_N(F̄_p)`

Definitions only. A linear algebraic group is a subgroup of `GL_N(k)` cut out by polynomials in the
matrix entries, with `k = F̄_p`; only its `k`-points are considered.
-/

namespace Kourovka.Allowed

variable {k : Type} [Field k] {N : ℕ}

/-- The value of a polynomial in the matrix entries at `g`. -/
noncomputable def evalAt (f : MvPolynomial (Fin N × Fin N) k) (g : GL (Fin N) k) : k :=
  MvPolynomial.eval (fun ij ↦ (g : Matrix (Fin N) (Fin N) k) ij.1 ij.2) f

/-- `H` is Zariski closed in `GL_N(k)`. -/
def IsClosedSub (H : Subgroup (GL (Fin N) k)) : Prop :=
  ∃ I : Set (MvPolynomial (Fin N × Fin N) k), ∀ g, g ∈ H ↔ ∀ f ∈ I, evalAt f g = 0

/-- `H` is closed and connected: it has no proper closed subgroup of finite index. -/
def IsConnectedSub (H : Subgroup (GL (Fin N) k)) : Prop :=
  IsClosedSub H ∧ ∀ H' ≤ H, IsClosedSub H' → H'.relIndex H ≠ 0 → H' = H

/-- A unipotent matrix. -/
def IsUnip (g : GL (Fin N) k) : Prop :=
  IsNilpotent ((g : Matrix (Fin N) (Fin N) k) - 1)

/-- The subgroup `T` is simultaneously diagonalizable. -/
def IsDiagonalizable (T : Subgroup (GL (Fin N) k)) : Prop :=
  ∃ P : GL (Fin N) k, ∀ t ∈ T,
    Matrix.IsDiag ((P * t * P⁻¹ : GL (Fin N) k) : Matrix (Fin N) (Fin N) k)

/-- A semisimple matrix (`k` is algebraically closed below). -/
def IsSemisimpleElt (g : GL (Fin N) k) : Prop := IsDiagonalizable (Subgroup.zpowers g)

/-- `T` is a torus: closed, connected and diagonalizable. -/
def IsTorusSub (T : Subgroup (GL (Fin N) k)) : Prop := IsConnectedSub T ∧ IsDiagonalizable T

/-- `T` is a maximal torus of `H`. -/
def IsMaxTorus (T H : Subgroup (GL (Fin N) k)) : Prop :=
  IsTorusSub T ∧ T ≤ H ∧ ∀ T', IsTorusSub T' → T' ≤ H → T ≤ T' → T' = T

/-- `B` is a Borel subgroup of `H`: a maximal closed connected solvable subgroup. -/
def IsBorelSub (B H : Subgroup (GL (Fin N) k)) : Prop :=
  IsConnectedSub B ∧ Group.IsSolvable B ∧ B ≤ H ∧
    ∀ B', IsConnectedSub B' → Group.IsSolvable B' → B' ≤ H → B ≤ B' → B' = B

/-- `H` is connected reductive: closed, connected, and every closed connected subgroup normalized
by `H` and consisting of unipotent elements is trivial. -/
def IsConnReductive (H : Subgroup (GL (Fin N) k)) : Prop :=
  IsConnectedSub H ∧ ∀ U ≤ H, IsConnectedSub U → (∀ h ∈ H, ∀ u ∈ U, h * u * h⁻¹ ∈ U) →
    (∀ u ∈ U, IsUnip u) → U = ⊥

/-- `F : H → H` is a morphism of varieties: the entries of `F g` are polynomials in the entries of
`g` and of `g⁻¹`. -/
def IsMorphism {H : Subgroup (GL (Fin N) k)} (F : H →* H) : Prop :=
  ∃ f : Fin N → Fin N → MvPolynomial ((Fin N × Fin N) ⊕ (Fin N × Fin N)) k,
    ∀ (g : H) (i j : Fin N), ((F g : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) i j =
      MvPolynomial.eval
        (Sum.elim (fun ij ↦ ((g : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) ij.1 ij.2)
          (fun ij ↦ (((g : GL (Fin N) k)⁻¹ : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) ij.1 ij.2))
        (f i j)

/-- `F` is a Steinberg endomorphism of `H` in characteristic `p`: a morphism of algebraic groups
some positive power of which is the entrywise Frobenius map `x ↦ x^{p^m}`, `m ≥ 1`. -/
def IsSteinberg (p : ℕ) {H : Subgroup (GL (Fin N) k)} (F : H →* H) : Prop :=
  IsMorphism F ∧ ∃ r m : ℕ, 1 ≤ r ∧ 1 ≤ m ∧ ∀ (g : H) (i j : Fin N),
    (((⇑F)^[r] g : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) i j =
      ((g : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) i j ^ p ^ m

/-- `T` is `F`-stable: `F(T) = T`. -/
def IsStable {H : Subgroup (GL (Fin N) k)} (F : H →* H) (T : Subgroup (GL (Fin N) k)) : Prop :=
  (T.subgroupOf H).map F = T.subgroupOf H

/-- The fixed points `H^F`. -/
def fixedPts {H : Subgroup (GL (Fin N) k)} (F : H →* H) : Subgroup H :=
  F.eqLocus (MonoidHom.id H)

/-- A character of `T`: a homomorphism `T → k^*` given by a polynomial in the entries of `g` and of
`g⁻¹`. -/
def IsCharacter {T : Subgroup (GL (Fin N) k)} (χ : T →* kˣ) : Prop :=
  ∃ f : MvPolynomial ((Fin N × Fin N) ⊕ (Fin N × Fin N)) k, ∀ g : T, (χ g : k) =
    MvPolynomial.eval
      (Sum.elim (fun ij ↦ ((g : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) ij.1 ij.2)
        (fun ij ↦ (((g : GL (Fin N) k)⁻¹ : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) ij.1 ij.2)) f

end Kourovka.Allowed
