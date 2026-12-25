import KourovkaLean.External.MainTheorem

/-!
# Blueprint: the families of simple groups

Vol. II, section 2, "Derivation from Parts I-VIII" (lines 48-59) and the results table (lines
13-21); Vol. I, section 3.2 (line 159). Each family statement is a `Prop`; nothing is proved here.

The names of the list are used, so a group with two names occurs once: `PSL₂(4) = PSL₂(5) = A₅`,
`PSL₂(9) = Sp₄(2)′ = A₆`, `PSL₃(2) = PSL₂(7)`, `PSL₄(2) = A₈`, `PSp₄(3) = PSU₄(2)`,
`²G₂(3)′ = PSL₂(8)`, `G₂(2)′ = PSU₃(3)` (here in the odd family `T1`).
-/

universe u v

namespace Kourovka.Blueprint

open TauCeti Allowed

/-- "every G in cl(S) is simple", for groups in `Type`. -/
def Good (S : Type) [Group S] : Prop :=
  ∀ (G : Type) [Group G], Item4.InCl G S → IsSimpleGroup G

/-- The parts of the proof, by the groups of Lie type they treat. -/
inductive Part
  /-- Vol. II, Part I, Theorem R1: `PSL₂(q)`. -/
  | R1
  /-- Vol. II, Part I, Theorem R2: the Tits group. -/
  | R2
  /-- Vol. II, Part III, Theorems A and A′. -/
  | III
  /-- Vol. II, Part IV: small rank, characteristic 2. -/
  | IV
  /-- Vol. II, Part V: `F₄, E₆, ²E₆, E₇, E₈` in characteristic 2. -/
  | V
  /-- Vol. II, Theorem B of Part III with Parts VI and VII: `Sp_{2n}`, `Ω⁺_{2n}` (`n` even),
  characteristic 2. -/
  | Gap
  /-- Vol. II, Part VIII: `PSU₄(2)`. -/
  | VIII
  /-- Vol. I, Part T1: `PSL₃(q)`, `PSU₃(q)`, `q` odd. -/
  | T1
  /-- Vol. I, TEXT A: `PSp₄(q)`, `q` odd. -/
  | A
  /-- Vol. I, TEXT B: `PSL₄(q)`, `PSU₄(q)`, `q` odd. -/
  | B
  /-- Vol. I, TEXT C: `PSL_n(q)`, `PSU_n(q)`, `n ≥ 5`, `q` odd. -/
  | C
  /-- Vol. I, TEXT D: `PSp₆(q)`, `Ω₇(q)`, `PΩ₈⁺(q)`, `q` odd. -/
  | D
  /-- Vol. I, TEXT E: `G₂(q)`, `³D₄(q)`, `²G₂(q)`, `q` odd. -/
  | E
  /-- Vol. I, TEXT F, (A) and (B): `PΩ⁻_{2n}(q)`; `PΩ⁺_{2n}(q)`, `n ≥ 5` odd; `q` odd. -/
  | F
  /-- Vol. I, TEXT G: `F₄, E₆, ²E₆, E₇, E₈`, `q` odd. -/
  | G
  /-- Vol. I, TEXTS F (C), H with Supplement H′, I, J, L, M, section 3.2 and the computation of
  section 4: `PSp_{2n}(q)`, `Ω_{2n+1}(q)`, `n ≥ 4`, and `PΩ⁺_{2n}(q)`, `n ≥ 6` even; `q` odd. -/
  | M
  deriving DecidableEq

/-- The part of the proof that treats the group with index `d`. Only valid indices matter. -/
def part : LieTypeIndex → Part
  | .A n q => if n = 1 then .R1 else if q.p = 2 then (if n = 2 then .IV else .III)
      else if n = 2 then .T1 else if n = 3 then .B else .C
  | .twistedA n q => if q.p = 2 then (if n = 2 then .IV else if n = 3 ∧ q.card = 2 then .VIII
        else .III)
      else if n = 2 then .T1 else if n = 3 then .B else .C
  | .B n q => if q.p = 2 then (if n = 2 then .IV else if n = 3 ∧ q.card = 2 then .III else .Gap)
      else if n = 2 then .A else if n = 3 then .D else .M
  | .C n _ => if n = 3 then .D else .M
  | .D n q => if q.p = 2 then (if Odd n ∨ (n = 4 ∧ q.card = 2) then .III else .Gap)
      else if n = 4 then .D else if Odd n then .F else .M
  | .twistedD _ q => if q.p = 2 then .III else .F
  | .G2 q | .trialityD4 q => if q.p = 2 then .IV else .E
  | .suzuki _ | .reeF4 _ => .IV
  | .reeG2 _ => .E
  | .tits => .R2
  | .E6 q | .twistedE6 q | .E7 q | .E8 q | .F4 q => if q.p = 2 then .V else .G

/-- The statement proved by one part: every `G ∈ cl(S)` is simple for its groups `S`. -/
def Fam (P : Part) : Prop := ∀ d : ValidLieTypeIndex, part d.val = P → Good d.Group

/-- Vol. II, Part II: `A_n`, `n ≥ 5`. -/
def Fam_Alt : Prop := ∀ n : ℕ, 5 ≤ n → Good (alternatingGroup (Fin n))

/-- The derivation: the classification and the statements of all parts give the Main Theorem, in
every universe (Vol. II, lines 48-59). The cyclic and the sporadic case need no part. -/
def Assembly : Prop :=
  Ext_CFSG → Fam_Alt → (∀ P, Fam P) →
    ∀ (S : Type u) (G : Type v) [Group S] [Group G] [Finite S] [IsSimpleGroup S],
      Item4.InCl G S → IsSimpleGroup G

end Kourovka.Blueprint
