import KourovkaLean.Blueprint.Families
import KourovkaLean.Item2.Statements

/-!
# Blueprint: Vol. II, Part VII, section VII.3 (the degree bound)

Source: `kourovka-21-2/text/volume_2_other_groups.md`, lines 1283-1307. Statements only.

`F` is `Kourovka.F2bar`, the algebraic closure of `F_2`, and "T embeds in PGL_d(F)" is an injective
homomorphism into `Matrix.ProjGenLinGroup (Fin d) F2bar`, as in `Kourovka.VolII_LemmaVII2`.

The proof of Lemma VII.3 is cut into the general bound (O) (`Lemma_VII3_O`), a statement about one
finite group `X` alone (`OrbitBound`), and the check of `OrbitBound` family by family. The numbers
`Q`, `h` are `d.val.fieldOrder`, `gapH d.val`.
-/

namespace Kourovka.Blueprint

open TauCeti Allowed Subgroup

/-- "T embeds in PGL_d(F)". -/
def EmbedsPGL (T : Type) [Group T] (d : ℕ) : Prop :=
  ∃ ψ : T →* Matrix.ProjGenLinGroup (Fin d) F2bar, Function.Injective ψ

/-- The conjugates of the character `lam` of `Z` "under N_T(E) cap N_T(Z)" (line 1291). -/
def charOrbit {X : Type} [Group X] (Z E : Subgroup X) (lam : Z →* F2barˣ) : Set (Z →* F2barˣ) :=
  {mu | ∃ t ∈ normalizer (E : Set X) ⊓ normalizer (Z : Set X),
    ∀ z z' : Z, (z' : X) = t⁻¹ * z * t → mu z = lam z'}

/-- The input of (O) for a group `X`, a prime `s` and a bound `c` (line 1291): there are
`s`-subgroups "Z <= E …, Z <= Z(E), Z != 1", such that "every irreducible representation of E lying
over a nontrivial character of Z has degree >= g", and "g * (size of the orbit of lambda)" is at
least `c` for every nontrivial character `lam` of `Z`.

Difference: the degree condition is stated for all representations of `E` of degree `e ≥ 1` on which
`Z` acts by the scalars `lam ≠ 1`, not only for irreducible ones. The two are equivalent, since such
a representation has an irreducible subrepresentation with the same `lam`. -/
def OrbitBound (X : Type) [Group X] (s c : ℕ) : Prop :=
  ∃ (Z E : Subgroup X) (g : ℕ), IsPGroup s E ∧ Z ≤ E ∧ Z ≠ ⊥ ∧
    (∀ z ∈ Z, ∀ x ∈ E, z * x = x * z) ∧
    (∀ (e : ℕ) (ρ : E →* GL (Fin e) F2bar) (lam : Z →* F2barˣ), 1 ≤ e → lam ≠ 1 →
      (∀ (z : Z) (x : E), (x : X) = z →
        (ρ x : Matrix (Fin e) (Fin e) F2bar) = Matrix.scalar (Fin e) (lam z : F2bar)) → g ≤ e) ∧
    ∀ lam : Z →* F2barˣ, lam ≠ 1 → c ≤ g * (charOrbit Z E lam).ncard

/-- **(O)** (lines 1289-1291): "If Z <= E are s-subgroups of T, Z <= Z(E), Z != 1, then some
nontrivial character lambda of Z occurs in F^d. All conjugates of lambda under N_T(E) cap N_T(Z)
occur. If every irreducible representation of E lying over a nontrivial character of Z has degree
>= g, then d >= g * (size of the orbit of lambda)."

Differences: `T` is any finite perfect group, and the hypothesis on perfect central extensions is
(SM) for `T`, in the form of `Ext_Multiplier`: "s does not divide |Z0|". The bound holds for the
`lam` that occurs, hence for every `c` that is a bound for all `lam ≠ 1`. -/
def Lemma_VII3_O : Prop :=
  ∀ (T : Type) [Group T] [Finite T] (s c d : ℕ), s.Prime → s ≠ 2 → commutator T = ⊤ →
    (∀ (X : Type) [Group X] [Finite X] (π : X →* T), commutator X = ⊤ → Function.Surjective π →
      π.ker ≤ center X → ¬ s ∣ Nat.card π.ker) →
    OrbitBound T s c → EmbedsPGL T d → c ≤ d

/-- `OrbitBound` passes to overgroups. Used in the source for `G₂(Q) ≥ SL₃(Q)` and
`²G₂(Q) ≥ PSL₂(Q)` (lines 1295, 1297). -/
def OrbitBound_mono : Prop :=
  ∀ (X Y : Type) [Group X] [Group Y] [Finite Y] (j : X →* Y) (s c : ℕ), Function.Injective j →
    OrbitBound X s c → OrbitBound Y s c

/-- "It suffices to show d >= (Q^h-1)/2 in each case" (line 1293), for the group with index `d`. -/
def DegreeInput (d : ValidLieTypeIndex) : Prop :=
  OrbitBound d.Group d.val.characteristic ((d.val.fieldOrder ^ gapH d.val - 1) / 2)

/-- Line 1295, *PSL_2(Q)*: "The torus acts by the nonzero squares, so orbits have length (Q-1)/2",
and line 1297, *PSL_{l+1}(Q), l >= 2*: "the transvections with a common axis; SL_l(Q) acts
transitively on the Q^l-1 nontrivial characters". -/
def VII3_A : Prop :=
  ∀ (d : ValidLieTypeIndex) (l : ℕ) (q : PrimePower), d.val = .A l q → q.p ≠ 2 → DegreeInput d

/-- Line 1299, *PSp_{2l}(Q)*, `l ≥ 3`: "the unipotent radical of the stabilizer of a maximal
isotropic subspace, i.e. the symmetric l x l matrices B". -/
def VII3_C : Prop :=
  ∀ (d : ValidLieTypeIndex) (l : ℕ) (q : PrimePower), d.val = .C l q → DegreeInput d

/-- `PSp₄(Q)` has the name `B 2 q` on the list. The source treats it with *PSp_{2l}(Q)* (line 1299).
-/
def VII3_B2 : Prop :=
  ∀ (d : ValidLieTypeIndex) (q : PrimePower), d.val = .B 2 q → q.p ≠ 2 → DegreeInput d

/-- Line 1301, *Omega_{2l+1}(Q), l >= 3*: "Z = E = the unipotent radical of the stabilizer of a
singular point". -/
def VII3_B : Prop :=
  Ext_Quasisimple → ∀ (d : ValidLieTypeIndex) (l : ℕ) (q : PrimePower), d.val = .B l q → 3 ≤ l →
    q.p ≠ 2 → DegreeInput d

/-- Line 1301, *POmega^{eps}_{2l}(Q), l >= 4*. -/
def VII3_D : Prop :=
  Ext_Quasisimple → ∀ (d : ValidLieTypeIndex) (l : ℕ) (q : PrimePower),
    d.val = .D l q ∨ d.val = .twistedD l q → q.p ≠ 2 → DegreeInput d

/-- Line 1303, *PSU_{l+1}(Q), l >= 2*: "the unipotent radical of the stabilizer of an isotropic
point, |E| = Q^{1+2(l-1)}, Z = Z(E) of order Q". -/
def VII3_twistedA : Prop :=
  Ext_Quasisimple → ∀ (d : ValidLieTypeIndex) (l : ℕ) (q : PrimePower), d.val = .twistedA l q →
    q.p ≠ 2 → DegreeInput d

/-- Line 1297: "G2(Q) contains SL_3(Q), generated by the long root groups; so d >= Q^2-1." -/
def VII3_G2 : Prop :=
  Ext_Containments → ∀ (d : ValidLieTypeIndex) (q : PrimePower), d.val = .G2 q → q.p ≠ 2 →
    DegreeInput d

/-- Line 1305, *F4, E6, 2E6, E7, E8*: "let theta be the highest root and E the unipotent radical of
the parabolic subgroup attached to theta". -/
def VII3_exceptional : Prop :=
  Ext_Quasisimple → ∀ (d : ValidLieTypeIndex) (q : PrimePower),
    (d.val = .F4 q ∨ d.val = .E6 q ∨ d.val = .twistedE6 q ∨ d.val = .E7 q ∨ d.val = .E8 q) →
    q.p ≠ 2 → DegreeInput d

/-- `³D₄(Q)` and `²G₂(Q)`: the bound of Lemma VII.3 itself.

Difference: the source uses the highest root for ³D₄ (line 1305) and the subgroup `2 x PSL_2(Q)` for
²G₂ (line 1295). Here the entry of the list for Landazuri-Seitz-Zalesskii is used; it is stronger
than what is needed. -/
def VII3_LandazuriSeitz : Prop :=
  Ext_LandazuriSeitz → ∀ d : ValidLieTypeIndex,
    ((∃ q, d.val = .trialityD4 q ∧ q.p ≠ 2) ∨ ∃ m, d.val = .reeG2 m) →
    ∀ e : ℕ, EmbedsPGL d.Group e → d.val.fieldOrder ^ gapH d.val ≤ 2 * e + 1

/-- **Lemma VII.3** (line 1287): "If T embeds in PGL_d(F) and T is not one of PSL_2(9), PSU_4(3),
Omega_7(3), G_2(3), then Q^h <= 2d+1."

Differences: `T` runs over the groups of odd characteristic on the list. `PSL₂(5)` and `PSL₂(9)` are
not there (they are `A₅`, `A₆`), so `PSL₂(9)` needs no exclusion, and `PSp₄(3)` has the name
`PSU₄(2)` in characteristic 2; for these the source's inequality is not stated. (SM) is
`Ext_Multiplier`. -/
def Lemma_VII3 : Prop :=
  Ext_Quasisimple → Ext_Multiplier → Ext_Containments → Ext_LandazuriSeitz →
    ∀ d : ValidLieTypeIndex, d.val.characteristic ≠ 2 →
      (∀ q, d.val = .twistedA 3 q → q.card ≠ 3) → (∀ q, d.val = .B 3 q → q.card ≠ 3) →
      (∀ q, d.val = .G2 q → q.card ≠ 3) →
      ∀ e : ℕ, EmbedsPGL d.Group e → d.val.fieldOrder ^ gapH d.val ≤ 2 * e + 1

end Kourovka.Blueprint
