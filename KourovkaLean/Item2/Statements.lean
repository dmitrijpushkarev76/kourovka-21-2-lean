import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective

/-!
# Item 2: statements only

Source (in `kourovka-21-2/text/`):
* Vol. II, Part VII, VII.2, **Lemma VII.2** (`volume_2_other_groups.md`, line 1257)

As in item 1, each statement is a `Prop`-valued definition, so nothing is proved here. The proof is in
`Main.lean`.
-/

universe u

namespace Kourovka

open scoped MatrixGroups

/-- The field `F` of Part VII.

Source, Vol. II, Part VII, Notation (line 1224): "F = algebraic closure of F_2." -/
abbrev F2bar : Type := AlgebraicClosure (ZMod 2)

/-- `T` is a quotient of a finite subgroup of `GL_d(F)`: some finite `H ≤ GL_d(F)` has a
surjective homomorphism onto `T`.

Source (line 1257): "T is a quotient of a finite subgroup of GL_d(F)".

Difference: "quotient" is written as a surjective homomorphism `H →* T`, not as an isomorphism
`H / N ≅ T`. The two are equivalent by the first isomorphism theorem. -/
def IsQuotientOfFiniteLinear (T : Type u) [Group T] (d : ℕ) : Prop :=
  ∃ H : Subgroup (GL (Fin d) F2bar), Finite H ∧ ∃ φ : H →* T, Function.Surjective φ

/-- Check that Lemma VII.2 is not vacuous; not a sentence of the source, which takes for granted
that "the least integer" exists. Every finite group is a quotient of a finite subgroup of some
`GL_d(F)`. -/
def LeastDegreeExists : Prop :=
  ∀ (T : Type u) [Group T] [Finite T], ∃ d : ℕ, IsLeast {d | IsQuotientOfFiniteLinear T d} d

/-- **Vol. II, Part VII, Lemma VII.2.**

Source: "Let T be nonabelian simple and let d be the least integer such that T is a quotient of a
finite subgroup of GL_d(F). Then T embeds in PGL_d(F)."

Differences:
1. `[Finite T]` is explicit. Vol. II, line 7: "All groups are finite, except algebraic groups."
   It also follows from the hypothesis on `d`, since `T` is a quotient of a finite group.
2. "Nonabelian simple" is `IsSimpleGroup T` and `∃ x y : T, x * y ≠ y * x`.
3. "The least integer" is the least natural number, `IsLeast {d | ...} d`. `d = 0` is allowed as a
   value but cannot occur, because `GL_0(F)` is trivial and
   `T` is not.
4. "Embeds" is the existence of an injective homomorphism.
5. `PGL_d(F)` is Mathlib's `GL_d(F)` modulo its center. The center is the group of scalar
   matrices, so this is the usual definition.
6. In Part VII, "T" is also the socle of `G/K` for a violator `G` of the Gap Lemma. Lemma VII.2
   begins "Let T be nonabelian simple", so `T` is arbitrary here.
The conclusion is unchanged. No external theorem is a hypothesis; the source marks the lemma
"PROVED". -/
def VolII_LemmaVII2 : Prop :=
  ∀ (T : Type u) [Group T] [Finite T], IsSimpleGroup T → (∃ x y : T, x * y ≠ y * x) →
    ∀ d : ℕ, IsLeast {d | IsQuotientOfFiniteLinear T d} d →
      ∃ ψ : T →* Matrix.ProjGenLinGroup (Fin d) F2bar, Function.Injective ψ

end Kourovka
