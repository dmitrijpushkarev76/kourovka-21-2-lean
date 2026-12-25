import KourovkaLean.Blueprint.Families

/-!
# Blueprint: Vol. II, Part I, section I.1, I.2 (`PSL(2,q)`)

Source: `kourovka-21-2/text/volume_2_other_groups.md`, lines 179-245. Statements only.

Common differences: groups are in `Type`; `[Finite G]` follows from `InCl` and finiteness of `S`.
`cl(S)` is `Item4.InCl G S`. External theorems used in a proof are explicit arguments.
-/

namespace Kourovka.Blueprint

open Allowed Subgroup

/-- "Let S be a nonabelian finite simple group, G in cl(S)" (line 181). -/
def NonabSimple (S : Type) [Group S] : Prop :=
  Finite S ∧ IsSimpleGroup S ∧ ∃ a b : S, a * b ≠ b * a

/-- `x` is an `s`-element: all prime divisors of its order lie in `s`. -/
def IsPiElt {X : Type} [Group X] (s : Set ℕ) (x : X) : Prop :=
  ∀ r : ℕ, r.Prime → r ∣ orderOf x → r ∈ s

/-- **Lemma I.1** (lines 183-187). (a) "Every element order of G divides an element order of S."
(b) "For every set s of primes, G has at least as many s-elements as S." (c) "G has no nontrivial
normal Sylow subgroup." (d) "If M is normal in G of prime index r, then S has at most |S|/r elements
of order prime to r." -/
def Lemma_I1 : Prop :=
  ∀ (S G : Type) [Group S] [Group G], NonabSimple S → Item4.InCl G S →
    (∀ x : G, ∃ y : S, orderOf x ∣ orderOf y) ∧
    (∀ s : Set ℕ, Nat.card {y : S // IsPiElt s y} ≤ Nat.card {x : G // IsPiElt s x}) ∧
    (∀ (r : ℕ) (R : Sylow r G), r.Prime → (R : Subgroup G).Normal → (R : Subgroup G) = ⊥) ∧
    ∀ (r : ℕ) (M : Subgroup G), r.Prime → M.Normal → M.index = r →
      Nat.card {y : S // (orderOf y).Coprime r} ≤ Nat.card S / r

/-- **Lemma I.2** (line 193). "Let E = C_p x C_p act on an elementary abelian r-group V != 1, r != p.
Then some nonidentity e in E fixes a nonzero vector of V." `V` is written multiplicatively. -/
def Lemma_I2 : Prop :=
  ∀ (E V : Type) [Group E] [CommGroup V] [Finite V] [Nontrivial V] (p r : ℕ) (a : E →* MulAut V),
    p.Prime → r.Prime → r ≠ p → Nat.card E = p ^ 2 → (∀ e : E, e ^ p = 1) →
    (∀ v : V, v ^ r = 1) → ∃ e : E, e ≠ 1 ∧ ∃ v : V, v ≠ 1 ∧ a e v = v

/-- "d = gcd(2,q-1)", "n_- = (q-1)/d" (line 200), `q = |F|`. -/
noncomputable def nMinus (F : Type) : ℕ := (Nat.card F - 1) / Nat.gcd 2 (Nat.card F - 1)

/-- "n_+ = (q+1)/d" (line 200). -/
noncomputable def nPlus (F : Type) : ℕ := (Nat.card F + 1) / Nat.gcd 2 (Nat.card F - 1)

/-- `r` and `s` lie in the same of the three components `{p}`, `π(n_-)`, `π(n_+)` (line 211). -/
def SameComp (F : Type) (p r s : ℕ) : Prop :=
  (r = p ∧ s = p) ∨ (r ∣ nMinus F ∧ s ∣ nMinus F) ∨ (r ∣ nPlus F ∧ s ∣ nPlus F)

/-- The group `PSL(2,q)`, `q = |F|`. -/
abbrev PSL2 (F : Type) [Field F] : Type := Matrix.ProjectiveSpecialLinearGroup (Fin 2) F

/-- **Lemma I.3** (line 211), with the numerical remarks of line 200. "Every nonidentity element of
G has order p, or order dividing n_-, or order dividing n_+. … The three nonempty, pairwise disjoint
sets {p}, pi_-, pi_+ partition pi(G). Elements x, y != 1 of G whose orders have primes in different
components do not commute. A Sylow p-subgroup of G has order q and exponent p." -/
def Lemma_I3 : Prop :=
  Ext_Dickson → ∀ (F : Type) [Field F] [Finite F] (p : ℕ) [Fact p.Prime] [CharP F p],
    4 ≤ Nat.card F → ∀ (G : Type) [Group G], Item4.InCl G (PSL2 F) →
      (∀ x : G, x ≠ 1 → orderOf x = p ∨ orderOf x ∣ nMinus F ∨ orderOf x ∣ nPlus F) ∧
      (1 < nMinus F ∧ 1 < nPlus F ∧ p.Coprime (nMinus F) ∧ p.Coprime (nPlus F) ∧
        (nMinus F).Coprime (nPlus F)) ∧
      (∀ r : ℕ, r.Prime → (r ∣ Nat.card G ↔ r = p ∨ r ∣ nMinus F ∨ r ∣ nPlus F)) ∧
      (∀ (x y : G) (r s : ℕ), r.Prime → s.Prime → r ∣ orderOf x → s ∣ orderOf y →
        ¬ SameComp F p r s → x * y ≠ y * x) ∧
      ∀ P : Sylow p G, Nat.card P = Nat.card F ∧ ∀ x ∈ P, x ^ p = 1

/-- **Lemma I.4** (line 215). "The solvable radical K of G is trivial." Zsigmondy is used. -/
def Lemma_I4 : Prop :=
  Ext_Dickson → Ext_Zsigmondy → ∀ (F : Type) [Field F] [Finite F], 4 ≤ Nat.card F →
    ∀ (G : Type) [Group G], Item4.InCl G (PSL2 F) → solvableRadical G = ⊥

/-- **Lemma I.5** (line 229). "G is perfect." -/
def Lemma_I5 : Prop :=
  Ext_Dickson → ∀ (F : Type) [Field F] [Finite F], 4 ≤ Nat.card F →
    ∀ (G : Type) [Group G], Item4.InCl G (PSL2 F) → commutator G = ⊤

/-- **Lemma I.6** (line 235). "G has a nonabelian simple normal subgroup T with C_G(T) = 1."
Thompson and Feit-Thompson are used; Zsigmondy enters through Lemma I.4. -/
def Lemma_I6 : Prop :=
  Ext_Dickson → Ext_Zsigmondy → Ext_Thompson → Ext_FeitThompson →
    ∀ (F : Type) [Field F] [Finite F], 4 ≤ Nat.card F →
      ∀ (G : Type) [Group G], Item4.InCl G (PSL2 F) →
        ∃ T : Subgroup G, T.Normal ∧ IsSimpleGroup T ∧ (∃ a b : T, a * b ≠ b * a) ∧
          centralizer (T : Set G) = ⊥

/-- Schreier's conjecture (line 177: "Out(T) is solvable for T nonabelian simple"), as a consequence
of the classification and the Out part of the list. -/
def Schreier : Prop :=
  Ext_CFSG → Ext_Out → ∀ (T : Type) [Group T], NonabSimple T →
    ∃ _ : (Inn T).Normal, Group.IsSolvable (MulAut T ⧸ Inn T)

/-- **Theorem R1** (line 241). "For every prime power q >= 4, every G in cl(PSL(2,q)) is simple." -/
def Theorem_R1 : Prop :=
  Ext_CFSG → Ext_Out → Ext_Dickson → Ext_Zsigmondy → Ext_Thompson → Ext_FeitThompson →
    ∀ (F : Type) [Field F] [Finite F], 4 ≤ Nat.card F → Good (PSL2 F)

/-- The link between the models: the group with the index `A 1 q` of the list is `PSL(2,q)`. -/
def Link_A1 : Prop :=
  ∀ (d : TauCeti.ValidLieTypeIndex) (q : TauCeti.PrimePower), d.val = .A 1 q →
    ∃ (F : Type) (_ : Field F) (_ : Finite F), Nat.card F = q.card ∧ Nonempty (d.Group ≃* PSL2 F)

end Kourovka.Blueprint
