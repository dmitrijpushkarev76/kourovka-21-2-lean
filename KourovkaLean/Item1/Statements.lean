import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.OrderOfElement

/-!
# Item 1: statements only

Sources (in `kourovka-21-2/text/`):
* Vol. II, Part III, III.1, **L2** (`volume_2_other_groups.md`, line 536)
* Vol. I, TEXT I, section 2, **Lemma 1** (`volume_1_odd_characteristic.md`, line 2202)
* Vol. I, TEXT I, section 2, **Lemma 2** (`volume_1_odd_characteristic.md`, line 2205)

Each statement is a `Prop`-valued definition, so this file proves nothing. The proofs are in
`Lemma1.lean`, `Lemma2.lean` and `SolvableRadical.lean`.
-/

universe u

namespace Kourovka

/-- `a` and `b` are nonadjacent in `H`: `H` has no element of order `a * b`.

Source, Vol. I, TEXT I, section 0: "'a ~/ b' (a, b distinct primes) means S has no element of
order ab"; Vol. II, III.0: "'a !~ b' : S has no element of order ab."

Differences:
* The group is a parameter. Both texts fix it to be `S`, but the three lemmas below say
  "in H" or "in G" explicitly.
* That `a` and `b` are distinct primes is not part of this definition. It is a separate
  hypothesis in each statement. -/
def Nonadjacent (H : Type u) [Group H] (a b : ℕ) : Prop :=
  ¬ ∃ x : H, orderOf x = a * b

/-- The solvable radical: the join of all solvable normal subgroups.

Source, Vol. I, TEXT I, section 0: "K = solvable radical of G". The source does not define the
term; the usual meaning is the largest solvable normal subgroup. Mathlib has no such definition.
That the join is itself solvable and normal when `G` is finite is `SolvableRadicalSpec`, proved in
`SolvableRadical.lean`. -/
def solvableRadical (G : Type u) [Group G] : Subgroup G :=
  sSup {N : Subgroup G | N.Normal ∧ Group.IsSolvable N}

/-- Check on the definition of `solvableRadical`; not a sentence of the source. For finite `G`,
the radical is normal and solvable, and contains every solvable normal subgroup. -/
def SolvableRadicalSpec : Prop :=
  ∀ (G : Type u) [Group G] [Finite G],
    (solvableRadical G).Normal ∧ Group.IsSolvable (solvableRadical G) ∧
      ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N ≤ solvableRadical G

/-- **Vol. II, Part III, L2.**

Source: "A solvable group H has no three pairwise nonadjacent (in H) prime divisors p1,p2,p3."

Differences:
1. `[Finite H]` is explicit. Vol. II, line 7: "All groups are finite, except algebraic groups."
2. "Three" is read as pairwise distinct: `p₁ ≠ p₂`, `p₁ ≠ p₃`, `p₂ ≠ p₃`.
3. "Prime divisors" is read as prime divisors of `|H|`, written `Nat.card H`. The sentence does
   not say of what they are divisors.
4. Section III.1 is headed "all PROVED, modulo the external theorems named", and the proof of L2
   uses (FC). The statement here is unconditional: (FC) is not a hypothesis.
The conclusion is unchanged. -/
def VolII_PartIII_L2 : Prop :=
  ∀ (H : Type u) [Group H] [Finite H], Group.IsSolvable H →
    ¬ ∃ p₁ p₂ p₃ : ℕ,
      (p₁.Prime ∧ p₂.Prime ∧ p₃.Prime) ∧
      (p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃) ∧
      (p₁ ∣ Nat.card H ∧ p₂ ∣ Nat.card H ∧ p₃ ∣ Nat.card H) ∧
      (Nonadjacent H p₁ p₂ ∧ Nonadjacent H p₁ p₃ ∧ Nonadjacent H p₂ p₃)

/-- **Vol. I, TEXT I, Lemma 1.**

Source: "A solvable group H has no three primes dividing |H| that are pairwise nonadjacent in H."

Differences:
1. `[Finite H]` is explicit. Vol. I opens with "All groups are finite."
2. "Three" is read as pairwise distinct. TEXT I, section 0 defines "~/" for distinct primes only.
3. The proof uses standard facts listed in (E4), including Hall's theorem. The statement here is
   unconditional: none of them is a hypothesis.
The conclusion is unchanged. Mathematically this is the same statement as `VolII_PartIII_L2`;
both are kept because the source proves them differently. -/
def VolI_TextI_Lemma1 : Prop :=
  ∀ (H : Type u) [Group H] [Finite H], Group.IsSolvable H →
    ¬ ∃ a b c : ℕ,
      (a.Prime ∧ b.Prime ∧ c.Prime) ∧
      (a ≠ b ∧ a ≠ c ∧ b ≠ c) ∧
      (a ∣ Nat.card H ∧ b ∣ Nat.card H ∧ c ∣ Nat.card H) ∧
      (Nonadjacent H a b ∧ Nonadjacent H a c ∧ Nonadjacent H b c)

/-- **Vol. I, TEXT I, Lemma 2.**

Source: "If a, b, c divide |G| and are pairwise nonadjacent in G, at most one divides |K|."
Context (section 0): "G in cl(S) with bijection phi, K = solvable radical of G".

Differences:
1. `G` is an arbitrary finite group. In TEXT I it is a group in `cl(S)`. The statement here is
   therefore more general and implies the source's.
2. `a`, `b`, `c` are assumed prime and pairwise distinct. The source's sentence does not say so;
   it follows from section 0, which defines "~/" for distinct primes only.
3. `K` is `solvableRadical G`, defined above as a join.
4. "At most one divides |K|" is written as: no two of the three divide `|K|`.
5. As in Lemma 1, the standard facts from (E4) that the proof uses are not hypotheses. -/
def VolI_TextI_Lemma2 : Prop :=
  ∀ (G : Type u) [Group G] [Finite G] (a b c : ℕ),
    a.Prime → b.Prime → c.Prime →
    a ≠ b → a ≠ c → b ≠ c →
    a ∣ Nat.card G → b ∣ Nat.card G → c ∣ Nat.card G →
    Nonadjacent G a b → Nonadjacent G a c → Nonadjacent G b c →
      ¬ (a ∣ Nat.card (solvableRadical G) ∧ b ∣ Nat.card (solvableRadical G)) ∧
      ¬ (a ∣ Nat.card (solvableRadical G) ∧ c ∣ Nat.card (solvableRadical G)) ∧
      ¬ (b ∣ Nat.card (solvableRadical G) ∧ c ∣ Nat.card (solvableRadical G))

end Kourovka
