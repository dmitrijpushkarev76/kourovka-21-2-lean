# ALLOWED.md: the theorems and computations that the paper quotes

In Lean each of them is a proposition: `Ext_…` for a published theorem, `Computation_…` for a finite
computation of the paper. There are 41. They are the hypotheses of `Kourovka.MainTheorem`. All of them are
written out in `KourovkaLean/External/Allowed.lean` and `Tables.lean`.

- **24 are assumed.** They are the fields of `ExternalFacts`, the only hypothesis of `kourovka_21_2`
  (`KourovkaLean/Main.lean`) besides those of the question.
- **9 are proved** in `KourovkaLean/Proved/`, among them the finite computations of the paper. These are
  three statements in Lean; the paper counts `region2.py` and `surv2.py` as one computation.
- **8 are not needed as assumptions.** The paper quotes them. The Lean proof takes another way or, for
  entry 15, uses the proof in TauCeti.

How to read the entries:

- "I 40" is line 40 of `text/volume_1_odd_characteristic.md`, "II 40" is line 40 of
  `text/volume_2_other_groups.md`, "full.tex" is `latex/full.tex`, all in the
  [repository of the paper](https://github.com/dmitrijpushkarev76/kourovka-21-2), version v1.0.
- Keys such as [GM] are those of the paper, in the volume whose lines are cited.
- The groups have the names of TauCeti. `A n q` is PSL_{n+1}(q), `twistedA n q` is PSU_{n+1}(q), `B n q` is
  Omega_{2n+1}(q) for odd q and Sp_{2n}(q) for even q, `C n q` is PSp_{2n}(q), `D n q` and `twistedD n q` are
  `POmega^+_{2n}(q)` and `POmega^-_{2n}(q)`. `suzuki m`, `reeG2 m`, `reeF4 m` are 2B2, 2G2, 2F4 over the field of order
  p^(2m+1). For the other twisted groups q is the order of the small field.
- `Valid` (in `ValidLieTypeIndex`) means: A: n >= 1, and q >= 4 if n = 1; 2A: n >= 2, and q >= 3 if n = 2; B: n >= 2,
  not B_2(2); C: n >= 3 and q odd; D, 2D: n >= 4; G2: q >= 3; Suzuki and Ree groups: m >= 1. Left out are also
  A_1(4), A_1(5), A_1(9), A_2(2), A_3(2) and B_2(3), which have another name on the list.
- No statement mentions the group G of the problem.
- `scripts/gen_allowed.py` writes this file. It copies the Lean text and checks that the list agrees with
  `MainTheorem` and `ExternalFacts`.

| | Name | Content | Status |
|---|---|---|---|
| 1 | `Ext_CFSG` | The classification, with the facts on sporadic groups | assumed |
| 2 | `Ext_Orders` | Orders | assumed |
| 3 | `Ext_Simple` | The groups of Lie type on the list are simple | assumed |
| 4 | `Ext_Quasisimple` | Centres and quasisimplicity | assumed |
| 5 | `Ext_Out` | Out(T) | assumed |
| 6 | `Ext_Multiplier` | Schur multipliers, (E2) and (SM) | assumed |
| 7 | `Ext_CA` | (CA): coprime automorphisms | assumed |
| 8 | `Ext_Thompson` | Thompson | assumed |
| 9 | `Ext_GruenbergKegel` | Gruenberg-Kegel | assumed |
| 10 | `Ext_GorensteinWalter` | Gorenstein-Walter | not needed |
| 11 | `Ext_BrauerSuzuki` | Brauer-Suzuki | not needed |
| 12 | `Ext_FrobeniusComplementTwo` | Frobenius complements, p = 2 | **proved** |
| 13 | `Ext_FeitThompson` | Feit-Thompson | **proved** |
| 14 | `Ext_FrobeniusCount` | Frobenius, x^k = 1 | **proved** |
| 15 | `Ext_BurnsidePQ` | Burnside's p^a q^b theorem | not needed |
| 16 | `Ext_BurnsideFrattini` | Burnside, Aut(R) to Aut(R/Phi(R)) | **proved** |
| 17 | `Ext_HallHigman` | Hall-Higman, Lemma 1.2.3 | not needed |
| 18 | `Ext_BrauerCharacter` | Brauer characters of p'-groups, fixed-point formula | not needed |
| 19 | `Ext_Witt` | Witt's theorem | not needed |
| 20 | `Ext_ReflectionStabilizer` | Stabilizers in reflection groups | not needed |
| 21 | `Ext_Zsigmondy` | Zsigmondy | **proved** |
| 22 | `Ext_Nagura` | Nagura | assumed |
| 23 | `Ext_RosserSchoenfeld` | Rosser-Schoenfeld | assumed |
| 24 | `Ext_LangSteinberg` | Lang-Steinberg | assumed |
| 25 | `Ext_StableBorel` | F-stable Borel subgroup | not needed |
| 26 | `Ext_UnipotentCount` | Steinberg, number of unipotent elements | assumed |
| 27 | `Ext_TorusCount` | Steinberg, number of F-stable maximal tori | assumed |
| 28 | `Ext_TorusParametrization` | Classes of F-stable maximal tori | assumed |
| 29 | `Ext_TorusOrder` | Order of a torus | assumed |
| 30 | `Ext_ConnectedCentralizers` | Steinberg, centralizers of semisimple elements | assumed |
| 31 | `Ext_TorusTables` | Tori of G2, 3D4, 2G2 | assumed |
| 32 | `Ext_BroueMalle` | Broué-Malle | assumed |
| 33 | `Ext_Containments` | Subgroup containments | assumed |
| 34 | `Ext_LandazuriSeitz` | Landazuri-Seitz-Zalesskii | assumed for 3D4(q), **proved** for 2G2(q) |
| 35 | `Ext_SuzukiCentre` | Centre of a Sylow 2-subgroup of Sz(w) | **proved** |
| 36 | `Ext_SuzukiCentralizers` | Centralizers in Sz(q) | assumed |
| 37 | `Ext_CyclicTori` | Cyclic tori of 2B2, 2G2, 2F4; 2 x PSL(2,q) in 2G2(q) | assumed |
| 38 | `Ext_Dickson` | Dickson | assumed |
| 39 | `Computation_region` | Outcome of region2.py | **proved** |
| 40 | `Computation_survivors` | Outcome of surv2.py | **proved** |
| 41 | `Computation_C1` | Statement C1 | **proved** |

## What the list also says about TauCeti's groups

The paper speaks about the groups themselves, Lean about the models in the library
[TauCeti](https://github.com/TauCetiProject/TauCeti) (tag `v4.38.0-rc2`). So the assumptions also say
that the models are right.

- **Groups of Lie type** (entries 1-7 and 30-37). `d.Group` is made from the fixed points of a Steinberg map
  on a matrix group over the algebraic closure. TauCeti proves that it is finite and how the Steinberg map acts on
  the simple root subgroups. For the types A, 2A, B2, C, 2B2 and 2G2 it proves that the group is simple, for 2G2
  also its order. For A, 2A, B2, C and 2B2 it also proves that the matrix group with its Steinberg map is the
  standard one, SL_n or Sp_2n. For the other types it does not prove that the matrix groups are the simply
  connected algebraic groups.
- **Sporadic groups.** TauCeti's presentations are not used. Entry 1 says that a finite simple group
  outside the other families has the listed properties of a sporadic group.

## A. The classification list

### 1. The classification, with the facts on sporadic groups: `Ext_CFSG`

- **Status:** assumed
- **Paper:** I 40-43; II 48, 69, 110, 111, 113, 134, 1908, 1912; full.tex 25 (H1), 27 (H3)
- **Reference:** Aschbacher-Lyons-Smith-Solomon 2011, Thm 0.1.1, through [EGKR, Lemma 4.5]. Sporadic groups: [Za, Table 1], [At], [LP, section 2]; Wang-Lv-Yan-Chen, arXiv:2009.07490, Main Theorem (journal version: Ital. J. Pure Appl. Math. 47 (2022), 1070-1084)
- **Notes:** No model of a sporadic group is used. A sporadic group is described by its order, |Out|, the disconnected prime graph, an element of order 10 in J2, and the theorem of Wang, Lv, Yan and Chen: a group with its order and a disconnected prime graph is isomorphic to it. This theorem settles the case of sporadic S (`good_type` in `KourovkaLean/Top/Assembly.lean`).

```lean
def Inn (T : Type) [Group T] : Subgroup (MulAut T) := (MulAut.conj : T →* MulAut T).range

def primeGraph (X : Type*) [Group X] : SimpleGraph {p : ℕ // p.Prime ∧ p ∣ Nat.card X} where
  Adj a b := a ≠ b ∧ ∃ x : X, orderOf x = a.1 * b.1
  symm := ⟨fun a b h ↦ ⟨h.1.symm, by simpa [mul_comm] using h.2⟩⟩
  loopless := ⟨fun a h ↦ h.1 rfl⟩

def IsSporadicLike (s : SporadicName) (T : Type) [Group T] : Prop :=
  Nat.card T = sporadicOrder s ∧ (Inn T).index = sporadicOut s ∧ ¬ (primeGraph T).Preconnected ∧
    (∀ (X : Type) [Group X] [Finite X], Nat.card X = Nat.card T →
      ¬ (primeGraph X).Preconnected → Nonempty (X ≃* T)) ∧
    (s = .J2 → ∃ x : T, orderOf x = 10)

def sporadicOrder : SporadicName → ℕ
  | .M11 => 7920
  | .M12 => 95040
  | .M22 => 443520
  | .M23 => 10200960
  | .M24 => 244823040
  | .J1 => 175560
  | .J2 => 604800
  | .J3 => 50232960
  | .J4 => 86775571046077562880
  | .HS => 44352000
  | .McL => 898128000
  | .He => 4030387200
  | .Ru => 145926144000
  | .Suz => 448345497600
  | .ONan => 460815505920
  | .Co1 => 4157776806543360000
  | .Co2 => 42305421312000
  | .Co3 => 495766656000
  | .Fi22 => 64561751654400
  | .Fi23 => 4089470473293004800
  | .Fi24Prime => 1255205709190661721292800
  | .HN => 273030912000000
  | .Ly => 51765179004000000
  | .Th => 90745943887872000
  | .B => 4154781481226426191177580544000000
  | .M => 808017424794512875886459904961710757005754368000000000

def sporadicOut : SporadicName → ℕ
  | .M12 | .M22 | .J2 | .J3 | .HS | .McL | .He | .Suz | .ONan | .Fi22 | .Fi24Prime | .HN => 2
  | .M11 | .M23 | .M24 | .J1 | .J4 | .Ru | .Co1 | .Co2 | .Co3 | .Fi23 | .Ly | .Th | .B | .M => 1

def Ext_CFSG : Prop :=
  ∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T],
    (IsCyclic T ∧ (Nat.card T).Prime) ∨
      (∃ n : ℕ, 5 ≤ n ∧ Nonempty (T ≃* alternatingGroup (Fin n))) ∨
      (∃ d : ValidLieTypeIndex, Nonempty (T ≃* d.Group)) ∨
      ∃ s : SporadicName, IsSporadicLike s T
```

### 2. Orders: `Ext_Orders`

- **Status:** assumed
- **Paper:** I 42-43, 3687; II 111, 113
- **Reference:** [GM, Table 1.3]; [Za, Table 1]
- **Notes:** Order formulas for the groups of Lie type and the Tits group. The orders of A_n and C_p are in Mathlib. The orders of the sporadic groups are in entry 1.

```lean
def twistedFactor (Q i : ℕ) : ℕ := if Even i then Q ^ i - 1 else Q ^ i + 1

def inndiagOrder : LieTypeIndex → ℕ
  | .A n q => q.card ^ (n * (n + 1) / 2) * ∏ i ∈ Icc 2 (n + 1), (q.card ^ i - 1)
  | .twistedA n q => q.card ^ (n * (n + 1) / 2) * ∏ i ∈ Icc 2 (n + 1), twistedFactor q.card i
  | .B n q | .C n q => q.card ^ n ^ 2 * ∏ i ∈ Icc 1 n, (q.card ^ (2 * i) - 1)
  | .D n q => q.card ^ (n * (n - 1)) * (q.card ^ n - 1) *
      ∏ i ∈ Icc 1 (n - 1), (q.card ^ (2 * i) - 1)
  | .twistedD n q => q.card ^ (n * (n - 1)) * (q.card ^ n + 1) *
      ∏ i ∈ Icc 1 (n - 1), (q.card ^ (2 * i) - 1)
  | .E6 q => q.card ^ 36 * ((q.card ^ 2 - 1) * (q.card ^ 5 - 1) * (q.card ^ 6 - 1) *
      (q.card ^ 8 - 1) * (q.card ^ 9 - 1) * (q.card ^ 12 - 1))
  | .twistedE6 q => q.card ^ 36 * ((q.card ^ 2 - 1) * (q.card ^ 5 + 1) * (q.card ^ 6 - 1) *
      (q.card ^ 8 - 1) * (q.card ^ 9 + 1) * (q.card ^ 12 - 1))
  | .E7 q => q.card ^ 63 * ((q.card ^ 2 - 1) * (q.card ^ 6 - 1) * (q.card ^ 8 - 1) *
      (q.card ^ 10 - 1) * (q.card ^ 12 - 1) * (q.card ^ 14 - 1) * (q.card ^ 18 - 1))
  | .E8 q => q.card ^ 120 * ((q.card ^ 2 - 1) * (q.card ^ 8 - 1) * (q.card ^ 12 - 1) *
      (q.card ^ 14 - 1) * (q.card ^ 18 - 1) * (q.card ^ 20 - 1) * (q.card ^ 24 - 1) *
      (q.card ^ 30 - 1))
  | .F4 q => q.card ^ 24 * ((q.card ^ 2 - 1) * (q.card ^ 6 - 1) * (q.card ^ 8 - 1) *
      (q.card ^ 12 - 1))
  | .G2 q => q.card ^ 6 * ((q.card ^ 2 - 1) * (q.card ^ 6 - 1))
  | .trialityD4 q => q.card ^ 12 * ((q.card ^ 8 + q.card ^ 4 + 1) * (q.card ^ 6 - 1) *
      (q.card ^ 2 - 1))
  | .suzuki m => (2 ^ (2 * m + 1)) ^ 2 * (((2 ^ (2 * m + 1)) ^ 2 + 1) * (2 ^ (2 * m + 1) - 1))
  | .reeG2 m => (3 ^ (2 * m + 1)) ^ 3 * (((3 ^ (2 * m + 1)) ^ 3 + 1) * (3 ^ (2 * m + 1) - 1))
  | .reeF4 m => (2 ^ (2 * m + 1)) ^ 12 * (((2 ^ (2 * m + 1)) ^ 6 + 1) *
      ((2 ^ (2 * m + 1)) ^ 4 - 1) * ((2 ^ (2 * m + 1)) ^ 3 + 1) * (2 ^ (2 * m + 1) - 1))
  | .tits => 17971200

def diagNumber : LieTypeIndex → ℕ
  | .A n q => Nat.gcd (n + 1) (q.card - 1)
  | .twistedA n q => Nat.gcd (n + 1) (q.card + 1)
  | .B _ q | .C _ q | .E7 q => Nat.gcd 2 (q.card - 1)
  | .D n q => Nat.gcd 4 (q.card ^ n - 1)
  | .twistedD n q => Nat.gcd 4 (q.card ^ n + 1)
  | .E6 q => Nat.gcd 3 (q.card - 1)
  | .twistedE6 q => Nat.gcd 3 (q.card + 1)
  | .E8 _ | .F4 _ | .G2 _ | .trialityD4 _ | .suzuki _ | .reeG2 _ | .reeF4 _ | .tits => 1

def lieOrder (d : LieTypeIndex) : ℕ := inndiagOrder d / diagNumber d

def Ext_Orders : Prop := ∀ d : ValidLieTypeIndex, Nat.card d.Group = lieOrder d.val
```

### 3. The groups of Lie type on the list are simple: `Ext_Simple`

- **Status:** assumed
- **Paper:** II 114
- **Reference:** [GLS3, Thm 2.2.7]
- **Notes:** The small cases that are not simple are outside the index range `Valid`.

```lean
def Ext_Simple : Prop := ∀ d : ValidLieTypeIndex, IsSimpleGroup d.Group
```

### 4. Centres and quasisimplicity: `Ext_Quasisimple`

- **Status:** assumed
- **Paper:** II 111, 114
- **Reference:** [GLS3, Thm 2.5.12(c), Thm 2.2.7]
- **Notes:** For the fixed point group X^F of the simply connected group. With the orders it gives |X^F|. The Tits index is excluded, because its X^F is 2F4(2).

```lean
def Ext_Quasisimple : Prop :=
  ∀ d : ValidLieTypeIndex, d.val ≠ .tits →
    commutator d.FixedPoints = ⊤ ∧ Nat.card (center d.FixedPoints) = diagNumber d.val
```

### 5. Out(T): `Ext_Out`

- **Status:** assumed
- **Paper:** I 44, 2169, 3273-3289, 3687; II 112, 113
- **Reference:** [GLS3, Thm 2.5.12]; Steinberg, Canad. J. Math. 12 (1960), 606-615; for the Suzuki, Ree and Tits groups Burness-Guralnick-Harper, arXiv:2006.01421, section 3.2
- **Notes:** The structure, not only the order: diagonal part abelian, field part generated by Frobenius, graph part. Schreier's conjecture (II 70, 112) follows from it and entry 1.

```lean
def IsFieldAut (d : ValidLieTypeIndex) (m : ℕ) (φ : MulAut d.Group) : Prop :=
  ∀ g g' : ↥(commutator ↥(fixedSubgroup d.steinberg)),
    ((g' : ↥(fixedSubgroup d.steinberg)) : d.AmbientGroup) =
      (⇑d.primeFrobenius)^[m] ((g : ↥(fixedSubgroup d.steinberg)) : d.AmbientGroup) →
    φ (QuotientGroup.mk g) = QuotientGroup.mk g'

def fieldNumber : LieTypeIndex → ℕ
  | .A _ q | .B _ q | .C _ q | .D _ q | .E6 q | .E7 q | .E8 q | .F4 q | .G2 q => q.exponent
  | .twistedA _ q | .twistedD _ q | .twistedE6 q => 2 * q.exponent
  | .trialityD4 q => 3 * q.exponent
  | .suzuki m | .reeG2 m | .reeF4 m => 2 * m + 1
  | .tits => 1

def graphNumber : LieTypeIndex → ℕ
  | .A n _ => if n = 1 then 1 else 2
  | .B n q => if n = 2 ∧ q.p = 2 then 2 else 1
  | .D n _ => if n = 4 then 6 else 2
  | .E6 _ => 2
  | .F4 q => if q.p = 2 then 2 else 1
  | .G2 q => if q.p = 3 then 2 else 1
  | .tits => 2
  | .twistedA _ _ | .C _ _ | .twistedD _ _ | .E7 _ | .E8 _ | .twistedE6 _ | .trialityD4 _
  | .suzuki _ | .reeG2 _ | .reeF4 _ => 1

def Ext_Out : Prop :=
  (∀ d : ValidLieTypeIndex, ∃ D E : Subgroup (MulAut d.Group), D.Normal ∧ E.Normal ∧
    Inn d.Group ≤ D ∧ D ≤ E ∧ ⁅D, D⁆ ≤ Inn d.Group ∧ (Inn d.Group).relIndex D = diagNumber d.val ∧
    (∃ φ, IsFieldAut d 1 φ ∧ E = D ⊔ zpowers φ) ∧ D.relIndex E = fieldNumber d.val ∧
    E.index = graphNumber d.val) ∧
  ∀ n : ℕ, 5 ≤ n → (Inn (alternatingGroup (Fin n))).index = if n = 6 then 4 else 2
```

### 6. Schur multipliers, (E2) and (SM): `Ext_Multiplier`

- **Status:** assumed
- **Paper:** I 45-46, 2904-2908, 3682; II 72, 104, 1910
- **Reference:** [GLS3, Thm 6.1.4, Tables 6.1.2, 6.1.3]; [HHM, Ch. 5, Table 1]
- **Notes:** Written with perfect central extensions, the form that the proofs use. (TauCeti defines `schurMultiplier` as a second cohomology group; it is not used here.) One statement covers both volumes: 12 of the 16 exceptions remain, the other 4 have another name on the list. The Tits group is excluded too.

```lean
def IsExceptionalMultiplier : LieTypeIndex → Prop
  | .A n q => n = 2 ∧ q.card = 4
  | .twistedA n q => (n = 3 ∧ (q.card = 2 ∨ q.card = 3)) ∨ (n = 5 ∧ q.card = 2)
  | .B n q => n = 3 ∧ (q.card = 2 ∨ q.card = 3)
  | .D n q => n = 4 ∧ q.card = 2
  | .G2 q => q.card = 3 ∨ q.card = 4
  | .F4 q | .twistedE6 q => q.card = 2
  | .suzuki m => m = 1
  | .tits => True
  | _ => False

def Ext_Multiplier : Prop :=
  ∀ d : ValidLieTypeIndex, ¬ IsExceptionalMultiplier d.val →
    ∀ (X : Type) [Group X] [Finite X] (π : X →* d.Group), commutator X = ⊤ →
      Function.Surjective π → π.ker ≤ center X → ¬ d.val.characteristic ∣ Nat.card π.ker
```

### 7. (CA): coprime automorphisms: `Ext_CA`

- **Status:** assumed
- **Paper:** II 71, 92-102, 1909
- **Reference:** [GLS3, Thm 7.1.2]; [Fl, Thm 4.4(a)]
- **Notes:** Three conclusions: Lie type, conjugate to a field automorphism, centralizer of even order. It is probably a consequence of entries 1, 2 and 5; this is not proved here.

```lean
def Ext_CA : Prop :=
  ∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T], (∃ a b : T, a * b ≠ b * a) →
    ∀ x : MulAut T, (orderOf x).Prime → 5 ≤ orderOf x → ¬ orderOf x ∣ Nat.card T →
      (∃ (d : ValidLieTypeIndex) (e : T ≃* d.Group) (φ : MulAut d.Group) (m : ℕ),
        IsFieldAut d m φ ∧ IsConj φ ((e.symm.trans x).trans e)) ∧
      Even (Nat.card {t : T // x t = t})
```

## B. Finite groups

### 8. Thompson: `Ext_Thompson`

- **Status:** assumed
- **Paper:** I 49-50; II 73, 117
- **Reference:** [LP, proof of Thm 2.1]; [AGS, section 1]
- **Notes:** The form with a fixed-point-free automorphism of prime order.

```lean
def Ext_Thompson : Prop :=
  ∀ (X : Type) [Group X] [Finite X] (φ : MulAut X), (orderOf φ).Prime →
    (∀ x, φ x = x → x = 1) → Group.IsNilpotent X
```

### 9. Gruenberg-Kegel: `Ext_GruenbergKegel`

- **Status:** assumed
- **Paper:** I 51-52, 250, 3685; II 74, 118, 778-782
- **Reference:** Williams 1981, Theorem A, through [LP]
- **Notes:** Weaker than the source: that N is nilpotent, and what the components of a 2-Frobenius group are, is proved in the paper (II 783) and not assumed.

```lean
def IsPiOneNumber (X : Type*) [Group X] (m : ℕ) : Prop :=
  ∀ r : ℕ, r.Prime → r ∣ m → ∃ (hr : r.Prime ∧ r ∣ Nat.card X)
    (h2 : Nat.Prime 2 ∧ 2 ∣ Nat.card X), (primeGraph X).Reachable ⟨r, hr⟩ ⟨2, h2⟩

def IsFrobeniusKernel {X : Type*} [Group X] (K : Subgroup X) : Prop :=
  K.Normal ∧ K ≠ ⊥ ∧ ∃ H : Subgroup X, H ≠ ⊥ ∧ IsComplement' K H ∧
    ∀ h ∈ H, h ≠ 1 → ∀ x ∈ K, h * x = x * h → x = 1

def IsTwoFrobenius (X : Type*) [Group X] : Prop :=
  ∃ (A B : Subgroup X) (_ : A.Normal), B.Normal ∧ A ≤ B ∧ IsFrobeniusKernel (A.subgroupOf B) ∧
    IsFrobeniusKernel (B.map (QuotientGroup.mk' A))

def Ext_GruenbergKegel : Prop :=
  ∀ (X : Type) [Group X] [Finite X], Even (Nat.card X) → ¬ (primeGraph X).Preconnected →
    (∃ K : Subgroup X, IsFrobeniusKernel K) ∨ IsTwoFrobenius X ∨
      ∃ (N M : Subgroup X) (_ : N.Normal), M.Normal ∧ N ≤ M ∧
        IsSimpleGroup (↥M ⧸ N.subgroupOf M) ∧
        (∃ a b : ↥M ⧸ N.subgroupOf M, a * b ≠ b * a) ∧
        IsPiOneNumber X (Nat.card N) ∧ IsPiOneNumber X M.index
```

### 10. Gorenstein-Walter: `Ext_GorensteinWalter`

- **Status:** not needed
- **Paper:** I 53-54, 3688
- **Reference:** [W2], [W4]
- **Notes:** For simple groups. The four-group is included.

```lean
def Ext_GorensteinWalter : Prop :=
  ∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T], (∃ a b : T, a * b ≠ b * a) →
    ∀ (P : Sylow 2 T) (n : ℕ), 2 ≤ n → Nonempty (P ≃* DihedralGroup n) →
      Nonempty (T ≃* alternatingGroup (Fin 7)) ∨
        ∃ (F : Type) (_ : Field F) (_ : Finite F), Odd (Nat.card F) ∧ 3 < Nat.card F ∧
          Nonempty (T ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2) F)
```

### 11. Brauer-Suzuki: `Ext_BrauerSuzuki`

- **Status:** not needed
- **Paper:** I 53-54, 3688
- **Reference:** [W3]
- **Notes:** For simple groups.

```lean
def Ext_BrauerSuzuki : Prop :=
  ∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T] (P : Sylow 2 T) (n : ℕ), 2 ≤ n →
    ¬ Nonempty (P ≃* QuaternionGroup n)
```

### 12. Frobenius complements, p = 2: `Ext_FrobeniusComplementTwo`

- **Status:** **proved**, `ext_FrobeniusComplementTwo` in `KourovkaLean/Proved/ComplementTwo.lean`, without hypotheses
- **Paper:** I 55-56; II 73, 120, 522
- **Reference:** [W5]
- **Notes:** Only p = 2. The case of odd p is proved in `KourovkaLean/Lib/Cyclic.lean`.

```lean
def Ext_FrobeniusComplementTwo : Prop :=
  ∀ (P R : Type) [Group P] [Finite P] [Group R] [Finite R] [Nontrivial R] (a : P →* MulAut R),
    IsPGroup 2 P → Odd (Nat.card R) → (∀ g : P, g ≠ 1 → ∀ r : R, a g r = r → r = 1) →
      IsCyclic P ∨ ∃ n : ℕ, 2 ≤ n ∧ Nonempty (P ≃* QuaternionGroup n)
```

### 13. Feit-Thompson: `Ext_FeitThompson`

- **Status:** **proved**, `ext_FeitThompson` in `KourovkaLean/Proved/FeitThompson.lean`, from entries 1 and 2: every nonabelian group on the list has even order
- **Paper:** II 73, 120
- **Reference:** Wikipedia article, as cited

```lean
def Ext_FeitThompson : Prop :=
  ∀ (X : Type) [Group X] [Finite X], Odd (Nat.card X) → Group.IsSolvable X
```

### 14. Frobenius, x^k = 1: `Ext_FrobeniusCount`

- **Status:** **proved**, `ext_FrobeniusCount` in `KourovkaLean/Proved/Library.lean`, without hypotheses, from `frobenius_count` in `KourovkaLean/Proved/FrobeniusCount.lean`, by the proof of Isaacs and Robinson
- **Paper:** II 73, 120, 325
- **Reference:** Wikipedia article, as cited

```lean
def Ext_FrobeniusCount : Prop :=
  ∀ (X : Type) [Group X] [Finite X] (k : ℕ), k ∣ Nat.card X → k ∣ Nat.card {x : X // x ^ k = 1}
```

### 15. Burnside's p^a q^b theorem: `Ext_BurnsidePQ`

- **Status:** not needed
- **Paper:** II 81, 120
- **Reference:** Wikipedia article, as cited
- **Notes:** TauCeti proves the theorem, and the Lean proof uses it from there.

```lean
def Ext_BurnsidePQ : Prop :=
  ∀ (X : Type) [Group X] [Finite X] (p q a b : ℕ), p.Prime → q.Prime →
    Nat.card X = p ^ a * q ^ b → Group.IsSolvable X
```

### 16. Burnside, Aut(R) to Aut(R/Phi(R)): `Ext_BurnsideFrattini`

- **Status:** **proved**, `ext_BurnsideFrattini` in `KourovkaLean/Proved/Library.lean`, from a theorem of TauCeti
- **Paper:** I 69, 71
- **Reference:** [Ku, Prop. 6.4], quoting Gorenstein, Thm 5.1.4

```lean
def Ext_BurnsideFrattini : Prop :=
  ∀ (R : Type) [Group R] [Finite R] (r : ℕ), r.Prime → IsPGroup r R →
    ∀ σ : MulAut R, (∀ x : R, x⁻¹ * σ x ∈ frattini R) → ∃ n : ℕ, orderOf σ = r ^ n
```

### 17. Hall-Higman, Lemma 1.2.3: `Ext_HallHigman`

- **Status:** not needed
- **Paper:** I 69-70, 3688
- **Reference:** [W6]

```lean
def IsPSolvable (p : ℕ) (X : Type) [Group X] : Prop :=
  ∃ (n : ℕ) (c : ℕ → Subgroup X), c 0 = ⊥ ∧ c n = ⊤ ∧ (∀ i, (c i).Normal) ∧
    ∀ i < n, c i ≤ c (i + 1) ∧
      ((∃ a, (c i).relIndex (c (i + 1)) = p ^ a) ∨ ¬ p ∣ (c i).relIndex (c (i + 1)))

def Ext_HallHigman : Prop :=
  ∀ (X : Type) [Group X] [Finite X] (p : ℕ), p.Prime → IsPSolvable p X →
    (∀ N : Subgroup X, N.Normal → ¬ p ∣ Nat.card N → N = ⊥) →
    ∀ P : Subgroup X, P.Normal → IsPGroup p P →
      (∀ Q : Subgroup X, Q.Normal → IsPGroup p Q → Q ≤ P) →
      centralizer (P : Set X) ≤ P
```

### 18. Brauer characters of p'-groups, fixed-point formula: `Ext_BrauerCharacter`

- **Status:** not needed
- **Paper:** I 73-74, 2281
- **Reference:** [Zr, pp. 12-13], quoting Serre 15.5, Prop. 43
- **Notes:** Says that a complex representation with the same fixed-point dimensions exists.

```lean
def Ext_BrauerCharacter : Prop :=
  ∀ (X : Type) [Group X] [Finite X] (p : ℕ) [Fact p.Prime], ¬ p ∣ Nat.card X →
    ∀ (V : Type) [AddCommGroup V] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
      (ρ : Representation (ZMod p) X V),
      ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : Module.Finite ℂ W)
        (ρ' : Representation ℂ X W), ∀ Y : Subgroup X,
        Module.finrank (ZMod p) (Representation.invariants (ρ.comp Y.subtype)) =
          Module.finrank ℂ (Representation.invariants (ρ'.comp Y.subtype))
```

## C. Forms, reflection groups, numbers

### 19. Witt's theorem: `Ext_Witt`

- **Status:** not needed
- **Paper:** I 76-77; II 80, 133
- **Reference:** [SW, Thm 3.4]
- **Notes:** Only finite fields. Quadratic, alternating and Hermitian forms.

```lean
def WittQuadratic : Prop :=
  ∀ (F V : Type) [Field F] [Finite F] [AddCommGroup V] [Module F V] [Module.Finite F V]
    (Q : QuadraticForm F V), (∀ x, (∀ y, QuadraticMap.polar Q x y = 0) → x = 0) →
    ∀ (U : Submodule F V) (f : U →ₗ[F] V), Function.Injective f → (∀ u : U, Q (f u) = Q u) →
      ∃ g : V ≃ₗ[F] V, (∀ v, Q (g v) = Q v) ∧ ∀ u : U, g u = f u

def WittSesquilinear : Prop :=
  ∀ (F V : Type) [Field F] [Finite F] [AddCommGroup V] [Module F V] [Module.Finite F V]
    (σ : F →+* F) (B : V → V → F),
    ((σ = RingHom.id F ∧ ∀ x, B x x = 0) ∨
      (σ ≠ RingHom.id F ∧ (∀ a, σ (σ a) = a) ∧ ∀ x y, B y x = σ (B x y))) →
    (∀ x y z, B x (y + z) = B x y + B x z) → (∀ x y z, B (x + y) z = B x z + B y z) →
    (∀ a x y, B x (a • y) = a * B x y) → (∀ a x y, B (a • x) y = σ a * B x y) →
    (∀ x, (∀ y, B x y = 0) → x = 0) →
    ∀ (U : Submodule F V) (f : U →ₗ[F] V), Function.Injective f →
      (∀ u u' : U, B (f u) (f u') = B u u') →
      ∃ g : V ≃ₗ[F] V, (∀ v w, B (g v) (g w) = B v w) ∧ ∀ u : U, g u = f u

def Ext_Witt : Prop := WittQuadratic ∧ WittSesquilinear
```

### 20. Stabilizers in reflection groups: `Ext_ReflectionStabilizer`

- **Status:** not needed
- **Paper:** I 65, 67; II 77, 125
- **Reference:** Steinberg 1964, Thm 1.5, through [Ko, Thm 2.7, Cor. 2.8]

```lean
def Ext_ReflectionStabilizer : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (R : Set V), (∀ r ∈ R, r ≠ 0) → Finite (closure ((fun r ↦ (ℝ ∙ r)ᗮ.reflection) '' R)) →
    ∀ (A : Set V), ∀ w ∈ closure ((fun r ↦ (ℝ ∙ r)ᗮ.reflection) '' R), (∀ a ∈ A, w a = a) →
      w ∈ closure {s : V ≃ₗᵢ[ℝ] V |
        s ∈ closure ((fun r ↦ (ℝ ∙ r)ᗮ.reflection) '' R) ∧
          (∃ r : V, r ≠ 0 ∧ s = (ℝ ∙ r)ᗮ.reflection) ∧ ∀ a ∈ A, s a = a}
```

### 21. Zsigmondy: `Ext_Zsigmondy`

- **Status:** **proved**, `ext_Zsigmondy` in `KourovkaLean/Proved/Library.lean`, from a theorem of TauCeti
- **Paper:** I 47-48; II 73, 116
- **Reference:** [LP, Lemma 2.6]
- **Notes:** The form of II 116.

```lean
def Ext_Zsigmondy : Prop :=
  ∀ a m : ℕ, 2 ≤ a → 1 ≤ m → (a, m) ≠ (2, 1) → (a, m) ≠ (2, 6) →
    (∀ k, ¬ (m = 2 ∧ a + 1 = 2 ^ k)) → ∃ u : ℕ, u.Prime ∧ orderOf (a : ZMod u) = m
```

### 22. Nagura: `Ext_Nagura`

- **Status:** assumed
- **Paper:** II 79, 131, 330
- **Reference:** [JT, Thm 2.1]

```lean
def Ext_Nagura : Prop :=
  ∀ x : ℝ, 25 ≤ x → ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) < 6 * x / 5
```

### 23. Rosser-Schoenfeld: `Ext_RosserSchoenfeld`

- **Status:** assumed
- **Paper:** II 79, 132, 331
- **Reference:** J. B. Rosser, L. Schoenfeld, *Approximate formulas for some functions of prime numbers*, Illinois J. Math. 6 (1962), 64-94, Corollary 3, (3.8)

```lean
def Ext_RosserSchoenfeld : Prop :=
  ∀ x : ℝ, 20.5 ≤ x →
    3 * x / (5 * Real.log x) <
      (Nat.primeCounting ⌊2 * x⌋₊ : ℝ) - Nat.primeCounting ⌊x⌋₊
```

## D. Algebraic groups

### 24. Lang-Steinberg: `Ext_LangSteinberg`

- **Status:** assumed
- **Paper:** I 63-64; II 75, 123
- **Reference:** [GM, Thm 1.4.8, Prop. 1.4.12], quoting Steinberg 1968
- **Notes:** For closed connected subgroups of GL_N. The definitions are in `KourovkaLean/External/AlgGroup.lean`.

```lean
def Ext_LangSteinberg : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (N : ℕ) (H : Subgroup (GL (Fin N) (AlgebraicClosure (ZMod p))))
    (F : H →* H), IsConnectedSub H → IsSteinberg p F → ∀ y : H, ∃ x : H, x⁻¹ * F x = y
```

### 25. F-stable Borel subgroup: `Ext_StableBorel`

- **Status:** not needed
- **Paper:** II 75, 123, 175
- **Reference:** [GM, Thm 1.4.8, Example 1.4.10], as cited at II 123
- **Notes:** The form in which Vol. II quotes Lang-Steinberg.

```lean
def IsBorelSub (B H : Subgroup (GL (Fin N) k)) : Prop :=
  IsConnectedSub B ∧ Group.IsSolvable B ∧ B ≤ H ∧
    ∀ B', IsConnectedSub B' → Group.IsSolvable B' → B' ≤ H → B ≤ B' → B' = B

def Ext_StableBorel : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (N : ℕ) (H : Subgroup (GL (Fin N) (AlgebraicClosure (ZMod p))))
    (F : H →* H), IsConnReductive H → IsSteinberg p F →
      ∃ B T, IsBorelSub B H ∧ IsStable F B ∧ IsMaxTorus T H ∧ IsStable F T ∧ T ≤ B
```

### 26. Steinberg, number of unipotent elements: `Ext_UnipotentCount`

- **Status:** assumed
- **Paper:** I 57-58, 3686; II 75, 122
- **Reference:** [F, Thm 16]; [DM, Prop. 4.1]

```lean
def Ext_UnipotentCount : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (N : ℕ) (H : Subgroup (GL (Fin N) (AlgebraicClosure (ZMod p))))
    (F : H →* H), IsConnReductive H → IsSteinberg p F →
      Nat.card {g : fixedPts F // IsUnip ((g : H) : GL (Fin N) (AlgebraicClosure (ZMod p)))} =
        (p ^ (Nat.card (fixedPts F)).factorization p) ^ 2
```

### 27. Steinberg, number of F-stable maximal tori: `Ext_TorusCount`

- **Status:** assumed
- **Paper:** I 60, 3686
- **Reference:** [GM, Remark 1.6.6(b)], quoting Steinberg 1968, 14.14

```lean
def Ext_TorusCount : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (N : ℕ) (H : Subgroup (GL (Fin N) (AlgebraicClosure (ZMod p))))
    (F : H →* H), IsConnReductive H → IsSteinberg p F →
      Nat.card {T : Subgroup (GL (Fin N) (AlgebraicClosure (ZMod p))) //
        IsMaxTorus T H ∧ IsStable F T} = (p ^ (Nat.card (fixedPts F)).factorization p) ^ 2
```

### 28. Classes of F-stable maximal tori: `Ext_TorusParametrization`

- **Status:** assumed
- **Paper:** I 61
- **Reference:** [GM, 1.6.19]; [GSt, Prop. 2.1, 2.3]; Carter 3.3.1-3.3.6

```lean
def Ext_TorusParametrization : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (N : ℕ) (H : Subgroup (GL (Fin N) (AlgebraicClosure (ZMod p))))
    (F : H →* H), IsConnReductive H → IsSteinberg p F →
    (∃ T₀, IsMaxTorus T₀ H ∧ IsStable F T₀) ∧
    ∀ T₀, IsMaxTorus T₀ H → IsStable F T₀ →
      (∀ T, IsMaxTorus T H → IsStable F T →
        ∃ g : H, T.subgroupOf H = (T₀.subgroupOf H).map (MulAut.conj g).toMonoidHom) ∧
      (∀ g₁ g₂ : H, g₁⁻¹ * F g₁ ∈ normalizer (T₀.subgroupOf H : Set H) →
        g₂⁻¹ * F g₂ ∈ normalizer (T₀.subgroupOf H : Set H) →
        ((∃ h ∈ fixedPts F, (T₀.subgroupOf H).map (MulAut.conj g₂).toMonoidHom =
            ((T₀.subgroupOf H).map (MulAut.conj g₁).toMonoidHom).map (MulAut.conj h).toMonoidHom) ↔
          ∃ x ∈ normalizer (T₀.subgroupOf H : Set H),
            x⁻¹ * (g₁⁻¹ * F g₁) * F x * (g₂⁻¹ * F g₂)⁻¹ ∈ T₀.subgroupOf H)) ∧
      ∀ g : H, g⁻¹ * F g ∈ normalizer (T₀.subgroupOf H : Set H) →
        Nat.card ↥(fixedPts F ⊓
            normalizer (((T₀.subgroupOf H).map (MulAut.conj g).toMonoidHom : Subgroup H) : Set H)) =
          Nat.card ↥(fixedPts F ⊓ (T₀.subgroupOf H).map (MulAut.conj g).toMonoidHom) *
            Set.ncard {v : H ⧸ T₀.subgroupOf H | ∃ x ∈ normalizer (T₀.subgroupOf H : Set H),
              v = QuotientGroup.mk x ∧ x⁻¹ * (g⁻¹ * F g) * F x * (g⁻¹ * F g)⁻¹ ∈ T₀.subgroupOf H}
```

### 29. Order of a torus: `Ext_TorusOrder`

- **Status:** assumed
- **Paper:** I 61; II 123
- **Reference:** [GM, 1.4.18, 1.6.4]

```lean
def Ext_TorusOrder : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (N : ℕ) (T : Subgroup (GL (Fin N) (AlgebraicClosure (ZMod p))))
    (F : T →* T), IsTorusSub T → IsSteinberg p F →
    ∃ (r : ℕ) (χ : Fin r → (T →* (AlgebraicClosure (ZMod p))ˣ)),
      (∀ i, IsCharacter (χ i)) ∧
      (∀ ψ : T →* (AlgebraicClosure (ZMod p))ˣ, IsCharacter ψ →
        ∃! c : Fin r → ℤ, ∀ t, ψ t = ∏ i, χ i t ^ c i) ∧
      ∃ A : Matrix (Fin r) (Fin r) ℤ, (∀ i t, χ i (F t) = ∏ j, χ j t ^ A i j) ∧
        Nat.card (fixedPts F) = (A - 1).det.natAbs
```

### 30. Steinberg, centralizers of semisimple elements: `Ext_ConnectedCentralizers`

- **Status:** assumed
- **Paper:** I 59, 3686; II 75, 121
- **Reference:** connected: [F, p. 24], quoting Carter, Thm 3.5.6; reductive: [GM, section 1.1], quoting Carter 3.5.4; maximal rank: the paper gives no reference
- **Notes:** **Contains a statement about the models**: the paper speaks about simply connected groups, Lean about the ambient groups of TauCeti. TauCeti proves that they are the same for A, 2A, B2, C and 2B2, not for the other types. "Of maximal rank" is quoted at I 1432 and II 791.

```lean
def Ext_ConnectedCentralizers : Prop :=
  ∀ d : ValidLieTypeIndex, ∃ (N : ℕ) (ι : d.AmbientGroup →* GL (Fin N) d.Closure),
    Function.Injective ι ∧
    (∀ g i j, (ι (d.primeFrobenius g) : Matrix (Fin N) (Fin N) d.Closure) i j =
      (ι g : Matrix (Fin N) (Fin N) d.Closure) i j ^ d.val.characteristic) ∧
    (∃ F : ι.range →* ι.range, IsSteinberg d.val.characteristic F ∧
      ∀ g, ((F ⟨ι g, g, rfl⟩ : ι.range) : GL (Fin N) d.Closure) = ι (d.steinberg g)) ∧
    ∀ s ∈ ι.range, IsSemisimpleElt s →
      IsConnReductive (centralizer {s} ⊓ ι.range) ∧
        ∀ T, IsMaxTorus T (centralizer {s} ⊓ ι.range) → s ∈ T ∧ IsMaxTorus T ι.range
```

### 31. Tori of G2, 3D4, 2G2: `Ext_TorusTables`

- **Status:** assumed
- **Paper:** I 62, 1420-1425, 3686
- **Reference:** [GSt, Tables 1, 2, 3]; Lübeck, arXiv:2308.10971, for the structure of the tori
- **Notes:** The cited tables for G2 and 3D4 are stated for odd q, Lean states them for every q. The proofs use only odd q; for even q see Schulte, arXiv:1603.05065, Tables 1 and 4. Uses the split torus of TauCeti's model.

```lean
def torusTable : LieTypeIndex → List (ℕ × ℕ)
  | .G2 q => [((q.card - 1) ^ 2, 12), ((q.card + 1) ^ 2, 12), (q.card ^ 2 - 1, 4),
      (q.card ^ 2 - 1, 4), (q.card ^ 2 + q.card + 1, 6), (q.card ^ 2 - q.card + 1, 6)]
  | .trialityD4 q => [((q.card ^ 3 - 1) * (q.card - 1), 12), ((q.card ^ 3 + 1) * (q.card + 1), 12),
      ((q.card ^ 3 - 1) * (q.card + 1), 4), ((q.card ^ 3 + 1) * (q.card - 1), 4),
      ((q.card ^ 2 + q.card + 1) ^ 2, 24), ((q.card ^ 2 - q.card + 1) ^ 2, 24),
      (q.card ^ 4 - q.card ^ 2 + 1, 4)]
  | .reeG2 m => [(3 ^ (2 * m + 1) - 1, 2), (3 ^ (2 * m + 1) + 1, 6),
      (3 ^ (2 * m + 1) + 3 ^ (m + 1) + 1, 6), (3 ^ (2 * m + 1) + 1 - 3 ^ (m + 1), 6)]
  | _ => []

def IsAmbientTorus (d : ValidLieTypeIndex) (T : Subgroup d.AmbientGroup) : Prop :=
  ∃ g : d.AmbientGroup, T = d.weightTorus.range.map (MulAut.conj g).toMonoidHom

noncomputable def ambientFixed (d : ValidLieTypeIndex) (T : Subgroup d.AmbientGroup) :
    Subgroup d.AmbientGroup := T ⊓ fixedSubgroup d.steinberg

def Ext_TorusTables : Prop :=
  ∀ d : ValidLieTypeIndex, torusTable d.val ≠ [] →
    ∃ T : Fin (torusTable d.val).length → Subgroup d.AmbientGroup,
      (∀ i, IsAmbientTorus d (T i) ∧ (T i).map d.steinberg = T i ∧
        Nat.card (ambientFixed d (T i)) = ((torusTable d.val).get i).1 ∧
        (ambientFixed d (T i)).relIndex
          (fixedSubgroup d.steinberg ⊓ normalizer (T i : Set d.AmbientGroup)) =
            ((torusTable d.val).get i).2) ∧
      ∀ T', IsAmbientTorus d T' → T'.map d.steinberg = T' →
        ∃! i, ∃ g ∈ fixedSubgroup d.steinberg, T' = (T i).map (MulAut.conj g).toMonoidHom
```

### 32. Broué-Malle: `Ext_BroueMalle`

- **Status:** assumed
- **Paper:** II 79, 130, 328
- **Reference:** [EM, Prop. 2.11]
- **Notes:** Weaker than the source: the torus S is replaced by a subgroup of the right order in T^F. Uses the split torus of TauCeti's model.

```lean
noncomputable def genericOrder : LieTypeIndex → ℤ[X]
  | .A n _ => X ^ (n * (n + 1) / 2) * ∏ i ∈ Finset.Icc 2 (n + 1), (X ^ i - 1)
  | .twistedA n _ => X ^ (n * (n + 1) / 2) * ∏ i ∈ Finset.Icc 2 (n + 1), (X ^ i - (-1) ^ i)
  | .B n _ | .C n _ => X ^ n ^ 2 * ∏ i ∈ Finset.Icc 1 n, (X ^ (2 * i) - 1)
  | .D n _ => X ^ (n * (n - 1)) * (X ^ n - 1) * ∏ i ∈ Finset.Icc 1 (n - 1), (X ^ (2 * i) - 1)
  | .twistedD n _ =>
      X ^ (n * (n - 1)) * (X ^ n + 1) * ∏ i ∈ Finset.Icc 1 (n - 1), (X ^ (2 * i) - 1)
  | .E6 _ => X ^ 36 * ((X ^ 2 - 1) * (X ^ 5 - 1) * (X ^ 6 - 1) * (X ^ 8 - 1) * (X ^ 9 - 1) *
      (X ^ 12 - 1))
  | .twistedE6 _ => X ^ 36 * ((X ^ 2 - 1) * (X ^ 5 + 1) * (X ^ 6 - 1) * (X ^ 8 - 1) *
      (X ^ 9 + 1) * (X ^ 12 - 1))
  | .E7 _ => X ^ 63 * ((X ^ 2 - 1) * (X ^ 6 - 1) * (X ^ 8 - 1) * (X ^ 10 - 1) * (X ^ 12 - 1) *
      (X ^ 14 - 1) * (X ^ 18 - 1))
  | .E8 _ => X ^ 120 * ((X ^ 2 - 1) * (X ^ 8 - 1) * (X ^ 12 - 1) * (X ^ 14 - 1) * (X ^ 18 - 1) *
      (X ^ 20 - 1) * (X ^ 24 - 1) * (X ^ 30 - 1))
  | .F4 _ => X ^ 24 * ((X ^ 2 - 1) * (X ^ 6 - 1) * (X ^ 8 - 1) * (X ^ 12 - 1))
  | .G2 _ => X ^ 6 * ((X ^ 2 - 1) * (X ^ 6 - 1))
  | .trialityD4 _ => X ^ 12 * ((X ^ 8 + X ^ 4 + 1) * (X ^ 6 - 1) * (X ^ 2 - 1))
  | .suzuki _ | .reeG2 _ | .reeF4 _ | .tits => 0

def Ext_BroueMalle : Prop :=
  ∀ (d : ValidLieTypeIndex) (e a : ℕ), ¬ d.val.UsesHalfFrobenius → 1 ≤ e → 1 ≤ a →
    Polynomial.cyclotomic e ℤ ^ a ∣ genericOrder d.val →
    ¬ Polynomial.cyclotomic e ℤ ^ (a + 1) ∣ genericOrder d.val →
    ∃ T A : Subgroup d.AmbientGroup, IsAmbientTorus d T ∧ T.map d.steinberg = T ∧
      A ≤ ambientFixed d T ∧
      (Nat.card A : ℤ) = (Polynomial.cyclotomic e ℤ).eval (d.val.fieldOrder : ℤ) ^ a
```

## E. Particular groups

### 33. Subgroup containments: `Ext_Containments`

- **Status:** assumed
- **Paper:** I 79-85, 2910-2911, 3683; II 129
- **Reference:** [LSp], [Cr1], [Cr2], [CY], [RZ], [At]; Alavi-Burness, arXiv:1311.6733, Tables 2 and 3

```lean
def IsContainment : LieTypeIndex → LieTypeIndex → Prop
  | .G2 q, .A n q' | .G2 q, .twistedA n q' => n = 2 ∧ q' = q
  | .F4 q, .B n q' => n = 4 ∧ q' = q ∧ (q.p ≠ 2 ∨ q.card = 2)
  | .F4 q, .D n q' => n = 4 ∧ q' = q ∧ q.p = 2
  | .E6 q, .D n q' => n = 5 ∧ q' = q
  | .twistedE6 q, .twistedD n q' => n = 5 ∧ q' = q
  | .E7 q, .D n q' => n = 6 ∧ q' = q
  | .E8 q, .D n q' => n = 8 ∧ q' = q
  | .reeF4 m, .B n q' => n = 2 ∧ q'.card = 2 ^ (2 * m + 1)
  | .tits, .A n q' => (n = 2 ∧ q'.card = 3) ∨ (n = 1 ∧ q'.card = 25)
  | _, _ => False

def Ext_Containments : Prop :=
  (∀ d d' : ValidLieTypeIndex, IsContainment d.val d'.val →
    ∃ H : Subgroup d.Group, commutator H = ⊤ ∧ Nonempty (H ⧸ center H ≃* d'.Group)) ∧
  ∀ (d : ValidLieTypeIndex) (q : PrimePower), d.val = .G2 q →
    ∀ (F : Type) [Field F] [Finite F], Nat.card F = q.card →
      ∃ j : Matrix.SpecialLinearGroup (Fin 3) F →* d.Group, Function.Injective j
```

### 34. Landazuri-Seitz-Zalesskii: `Ext_LandazuriSeitz`

- **Status:** assumed for 3D4(q), **proved** for 2G2(q)
- **Paper:** I 86-87, 3684
- **Reference:** [TV, Table 2], quoting Kleidman-Liebeck, Table 5.3.A; for 3D4 also Magaard-Malle-Tiep, Pacific J. Math. 202 (2002), Thm 4.1
- **Notes:** Only the bound for 3D4(q) is assumed: `Ext_DegreeTrialityD4`. The bound for 2G2(q) is proved from entry 6 (`ext_LandazuriSeitz` in `KourovkaLean/Proved/ReeDegree.lean`). `HasIrredProjRep l T n` (in `KourovkaLean/Item4/Statements.lean`) says that T has a nontrivial irreducible projective representation of degree n over the algebraic closure of F_l. The key [TV] is that of Volume I.

```lean
def Ext_LandazuriSeitz : Prop :=
  ∀ (d : ValidLieTypeIndex) (l : ℕ) [Fact l.Prime] (n : ℕ), l ≠ d.val.characteristic →
    Item4.HasIrredProjRep l d.Group n →
    (∀ q, d.val = .trialityD4 q → q.card ^ 3 * (q.card ^ 2 - 1) ≤ n) ∧
    ∀ m, d.val = .reeG2 m → 3 ^ (2 * m + 1) * (3 ^ (2 * m + 1) - 1) ≤ n

def Ext_DegreeTrialityD4 : Prop :=
  ∀ (d : ValidLieTypeIndex) (l : ℕ) [Fact l.Prime] (n : ℕ), l ≠ d.val.characteristic →
    Item4.HasIrredProjRep l d.Group n →
      ∀ q, d.val = .trialityD4 q → q.card ^ 3 * (q.card ^ 2 - 1) ≤ n
```

### 35. Centre of a Sylow 2-subgroup of Sz(w): `Ext_SuzukiCentre`

- **Status:** **proved**, `ext_SuzukiCentre` in `KourovkaLean/Proved/SuzukiCentre.lean`, from entry 2
- **Paper:** I 92-93
- **Reference:** [A, section 3]

```lean
def Ext_SuzukiCentre : Prop :=
  ∀ (d : ValidLieTypeIndex) (m : ℕ), d.val = .suzuki m →
    ∃ (U : Sylow 2 d.Group)
      (ι : Multiplicative (GaloisField 2 (2 * m + 1)) ≃* center (U : Subgroup d.Group))
      (h : (GaloisField 2 (2 * m + 1))ˣ →* d.Group), Function.Injective h ∧
      (∀ c, h c ∈ normalizer (U : Set d.Group)) ∧
      ∀ c b, h c * (ι (.ofAdd b) : ↥(U : Subgroup d.Group)) * (h c)⁻¹ =
        ((ι (.ofAdd ((c : GaloisField 2 (2 * m + 1)) ^ (1 + 2 ^ (m + 1)) * b)) :
          ↥(U : Subgroup d.Group)) : d.Group)
```

### 36. Centralizers in Sz(q): `Ext_SuzukiCentralizers`

- **Status:** assumed
- **Paper:** II 78, 127
- **Reference:** [Ma, Facts S]; Bäärnhielm, arXiv:0805.3742, Thm 2.1, quoting Huppert-Blackburn, *Finite Groups III*, ch. XI

```lean
def Ext_SuzukiCentralizers : Prop :=
  ∀ (d : ValidLieTypeIndex) (m : ℕ), d.val = .suzuki m → ∀ x : d.Group, x ≠ 1 →
    IsPGroup 2 (centralizer {x}) ∨ (IsCyclic (centralizer {x}) ∧
      Nat.card (centralizer {x}) ∈ ({2 ^ (2 * m + 1) - 1, 2 ^ (2 * m + 1) + 2 ^ (m + 1) + 1,
        2 ^ (2 * m + 1) + 1 - 2 ^ (m + 1)} : Set ℕ))
```

### 37. Cyclic tori of 2B2, 2G2, 2F4; 2 x PSL(2,q) in 2G2(q): `Ext_CyclicTori`

- **Status:** assumed
- **Paper:** II 78, 128, 129, 329
- **Reference:** [VV, Lemma 1.3(7)], [Ma], [GS, Table 2], [RZ, Table 1]. The corrections to [VV] in Vasil'ev-Vdovin, arXiv:0905.1164, do not concern item (7)

```lean
def Ext_CyclicTori : Prop :=
  ∀ (d : ValidLieTypeIndex) (m : ℕ),
    (d.val = .suzuki m → ∀ c ∈ ({2 ^ (2 * m + 1) - 1, 2 ^ (2 * m + 1) + 2 ^ (m + 1) + 1,
      2 ^ (2 * m + 1) + 1 - 2 ^ (m + 1)} : Set ℕ), ∃ x : d.Group, orderOf x = c) ∧
    (d.val = .reeG2 m →
      (∀ c ∈ ({3 ^ (2 * m + 1) + 3 ^ (m + 1) + 1, 3 ^ (2 * m + 1) + 1 - 3 ^ (m + 1)} : Set ℕ),
        ∃ x : d.Group, orderOf x = c) ∧
      ∀ (F : Type) [Field F] [Finite F], Nat.card F = 3 ^ (2 * m + 1) →
        ∃ j : Multiplicative (ZMod 2) × Matrix.ProjectiveSpecialLinearGroup (Fin 2) F →* d.Group,
          Function.Injective j) ∧
    (d.val = .reeF4 m → ∀ c ∈ ({(2 ^ (2 * m + 1)) ^ 2 - 2 ^ (2 * m + 1) + 1,
      (2 ^ (2 * m + 1)) ^ 2 + 2 ^ (2 * m + 1) + 1 + 2 ^ (m + 1) * (2 ^ (2 * m + 1) + 1),
      (2 ^ (2 * m + 1)) ^ 2 + 2 ^ (2 * m + 1) + 1 - 2 ^ (m + 1) * (2 ^ (2 * m + 1) + 1)} : Set ℕ),
      ∃ x : d.Group, orderOf x = c)
```

### 38. Dickson: `Ext_Dickson`

- **Status:** assumed
- **Paper:** II 78, 126
- **Reference:** [TGG, Thms 6.4, 6.5], quoting Huppert II, 8.2-8.5

```lean
def Ext_Dickson : Prop :=
  ∀ (F : Type) [Field F] [Finite F] (p : ℕ) [Fact p.Prime] [CharP F p], 4 ≤ Nat.card F →
    ∃ A B : Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F),
      IsCyclic A ∧ IsCyclic B ∧
      Nat.card A * Nat.gcd 2 (Nat.card F - 1) = Nat.card F - 1 ∧
      Nat.card B * Nat.gcd 2 (Nat.card F - 1) = Nat.card F + 1 ∧
      Nat.card ↥(normalizer (A : Set (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F))) =
        2 * Nat.card A ∧
      Nat.card ↥(normalizer (B : Set (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F))) =
        2 * Nat.card B ∧
      Nat.card (Sylow p (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F)) = Nat.card F + 1 ∧
      (∀ P : Sylow p (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F),
        Nat.card P = Nat.card F ∧ (∀ x ∈ P, x ^ p = 1) ∧ ∀ x ∈ P, ∀ y ∈ P, x * y = y * x) ∧
      ∀ x : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F, x ≠ 1 →
        ∃! H : Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F), x ∈ H ∧
          ((∃ P : Sylow p (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F),
              H = (P : Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F))) ∨
            (∃ g, H = A.map (MulAut.conj g).toMonoidHom) ∨
            ∃ g, H = B.map (MulAut.conj g).toMonoidHom)
```

## F. Finite computations of the paper

### 39. Outcome of region2.py: `Computation_region`

- **Status:** **proved**, `computation_region` in `KourovkaLean/Proved/Region.lean`, without hypotheses
- **Paper:** I 198-203, 3689
- **Reference:** Vol. I, section 4
- **Notes:** A statement about numbers. The case f > 400 is section 4.3 of Volume I, proved as `m_43` in `KourovkaLean/TrackF/LRegion.lean`.

```lean
def Region (F : Family) (p f n : ℕ) : Prop :=
  Item4.Range F p f n ∧ n < 220 ∧ f ≤ 400 ∧
    An F n * f * Real.log p - Cn F n - 2 * n / 3 ≤ 3.8 * Real.log (2 * n ^ 2 * f + 3) ^ 2

def FilterF1 (F : Family) (p f n : ℕ) : Prop :=
  ∀ x : ℕ, x.Prime → index p f x = uStar F p f n → x ≤ X0 F f n

def FilterF2 (F : Family) (p f n : ℕ) : Prop :=
  ¬ BigClass F p f n (2 * L F n) ∧ (Odd (L F n) → ¬ BigClass F p f n (L F n)) ∧
    ∀ k k', BigClass F p f n k → BigClass F p f n k' → k = k'

def BigClass (F : Family) (p f n k : ℕ) : Prop :=
  k ∈ J F n ∧ ∃ x : ℕ, x.Prime ∧ index p f x = k ∧ Xs F f n < x

def Computation_region : Prop :=
  ∀ (F : Family) (p f n : ℕ), Region F p f n → FilterF1 F p f n → FilterF2 F p f n →
    (F = .BC ∧ n = 5 ∧ p = 3 ∧ f = 1) ∨ (F = .BC ∧ n = 6 ∧ p = 3 ∧ f = 1) ∨
      (F = .Dplus ∧ n = 6 ∧ p = 3 ∧ f = 1)
```

### 40. Outcome of surv2.py: `Computation_survivors`

- **Status:** **proved**, `computation_survivors` in `KourovkaLean/Proved/Survivors2.lean`, without hypotheses
- **Paper:** I 204-206, 3689
- **Reference:** Vol. I, section 4
- **Notes:** A statement about numbers.

```lean
def surviveOrder : Family → ℕ → ℕ
  | .BC, n => 3 ^ n ^ 2 * (∏ i ∈ Icc 1 n, (3 ^ (2 * i) - 1)) / 2
  | .Dplus, n => 3 ^ (n * (n - 1)) * (3 ^ n - 1) * (∏ i ∈ Icc 1 (n - 1), (3 ^ (2 * i) - 1)) / 4

def Computation_survivors : Prop :=
  ∀ (F : Family) (n u s : ℕ),
    ((F = .BC ∧ n = 5 ∧ u = 11 ∧ s = 61) ∨ (F = .BC ∧ n = 6 ∧ u = 73 ∧ s = 73) ∨
      (F = .Dplus ∧ n = 6 ∧ u = 11 ∧ s = 61)) →
    ∀ i : CFSGIndex, (∀ p hp, i ≠ .cyclic p hp) →
      (∀ d : ValidLieTypeIndex, i = .lie d → d.val.characteristic ≠ 3) →
      groupOrder i ∣ surviveOrder F n → u ∣ groupOrder i →
      ¬ s ∣ groupOrder i ∨
        ∀ j k : ℕ, j ≤ padicValNat 3 (groupOut i) → 1 ≤ k → 2 * k ≤ n →
          padicValNat 3 (groupOrder i) + j ≠ L F n * (n - 2 * k)
```

### 41. Statement C1: `Computation_C1`

- **Status:** **proved**, `computation_C1` in `KourovkaLean/Proved/StatementC1.lean`, without hypotheses
- **Paper:** II 1432, 1911
- **Reference:** Vol. II, VII.6 and section 4
- **Notes:** A statement about numbers.

```lean
def gapH : LieTypeIndex → ℕ
  | .A n _ | .twistedA n _ | .B n _ | .C n _ | .D n _ | .twistedD n _ => n
  | .G2 _ => 2
  | .trialityD4 _ => 4
  | .reeG2 _ => 1
  | .F4 _ => 7
  | .E6 _ | .twistedE6 _ => 10
  | .E7 _ => 16
  | .E8 _ => 28
  | .suzuki _ | .reeF4 _ | .tits => 0

def gapG : LieTypeIndex → ℕ
  | .D _ _ | .twistedD _ _ => 6
  | .trialityD4 _ => 3
  | .A _ _ | .twistedA _ _ | .G2 _ | .E6 _ | .twistedE6 _ => 2
  | _ => 1

noncomputable def EvenFamily.P (E : EvenFamily) (n f : ℕ) : ℕ :=
  ∏ u ∈ (E.order n f).primeFactors.filter (fun u ↦ orderOf ((2 ^ f : ℕ) : ZMod u) = E.m n),
    u ^ (E.order n f).factorization u

def Computation_C1 : Prop :=
  ∀ (E : EvenFamily) (n f : ℕ),
    (match E with
      | .Sp => 3 ≤ n ∧ (n, f) ≠ (3, 1)
      | .OmegaPlus => 4 ≤ n ∧ Even n ∧ (n, f) ≠ (4, 1)) →
    n ≤ 20000 → 1 ≤ f → f ≤ 400 → 26 ≤ E.m n * f →
    (f * (E.m n).totient + Real.logb 2 (0.288 / n) <
      Real.logb 2 (6 * Real.logb 3 (2 * E.N n f + 1)) +
        max 9 (2 * Real.logb 3 (2 * E.N n f + 1) + 1) * Real.logb 2 (2 * E.N n f + 1)) →
    ∀ d : LieTypeIndex, d.InStandardRange → d.characteristic ≠ 2 →
      (∀ q, d = .A 1 q → q.card ≠ 5 ∧ q.card ≠ 9) →
      d.fieldOrder ^ gapH d ≤ 2 * E.N n f + 1 → lieOrder d ∣ E.order n f →
      padicValNat 2 (lieOrder d) + E.m n * f ≤ padicValNat 2 (E.order n f) →
      ¬ E.P n f ∣ lieOrder d * diagNumber d * d.fieldExponent * gapG d
```

## Quoted in the paper, but not on the list

Everything else that the paper quotes is in Mathlib or TauCeti, is proved in this project, or was replaced
by another argument (`DECISIONS.md`). Otherwise it would appear as a hypothesis. Examples: the theorems of
Sylow, Schur-Zassenhaus, Maschke and Clifford, Burnside's transfer and fusion theorems, the existence of
Hall subgroups, Schreier's conjecture (it follows from entries 1 and 5), Springer's theorems on regular
elements, facts on spinor norms.

## A formal proof of the classification

The repository [AxiomMath/CFSG](https://github.com/AxiomMath/CFSG) (December 2026) says that it proves
`TauCeti.ClassificationStatement`: every finite simple group is isomorphic to a group on TauCeti's list. It
also contains the theorems `lie_finite_simple` and `lieOrderBridge_holds`, which correspond to entries 3 and
2 for the same models. It is not used here. It needs another version of Lean, and it was not built for this
project. Entry 1 would not follow at once: TauCeti describes the sporadic groups by presentations, and the
facts on them in entry 1 would remain to be proved.

## Checks of the assumed entries

AI agents compared each statement with the paper. Where the second column names a source, they compared it with
that source too; for the other entries no source was opened in these checks. The last column says what was tested
by separately written programs. **These checks are not proofs.** The programs are not part of this repository. No
false statement was found.

| Entry | Compared with | Computed |
|---|---|---|
| 1 | orders and Out of the sporadic groups: ATLAS tables of the GAP library, arXiv:0810.0568, arXiv:1106.3760; prime graphs: arXiv:2310.10113, arXiv:math/0506294 | the nonabelian groups that the statement allows have, up to 5.2·10^14, exactly the orders in OEIS A001034; the 26 prime graphs from the character tables; the theorem of Wang, Lv, Yan and Chen, see below |
| 2 | König, arXiv:0901.3441, Table 4 | the formulas from root systems; the orders of 44 groups generated by TauCeti's matrices |
| 3, 4 | König, Table 4 | the centres for rank ≤ 12 and q ≤ 1000; perfectness, reduced to a few small groups |
| 5 | Steinberg 1960; Burness-Guralnick-Harper, arXiv:2006.01421, section 3.2; ATLAS tables of the GAP library | Out of 38 groups of Lie type, directly |
| 6 | ATLAS, p. xvi, Table 5; Lübeck, arXiv:1609.02392 | second cohomology for all types of rank ≤ 7 and E8, q ≤ 5000 |
| 7 | - | PSL(2,2^5), PSL(2,2^7), PSL(2,3^5); an argument on paper from entries 1, 2 and 5 |
| 8, 9 | - | groups of small order, in an earlier check whose programs were not kept |
| 22, 23 | - | all x up to 10^7 |
| 26, 27, 29 | - | small groups, Weyl groups and random matrices, in an earlier check whose programs were not kept |
| 24, 28 | - | nothing: by argument only |
| 30 | S. Cotner, *Steinberg's theorem* (expository note), Thm 2.1, for connectedness | the component groups of centralizers in 26 types; an argument on paper that TauCeti's groups are simply connected |
| 31 | Lübeck, arXiv:2308.10971; Schulte, arXiv:1603.05065 | the tables, from the Weyl groups |
| 32 | Malle, Represent. Theory 11 (2007), Thm 3.2 | all exceptional types; classical types of rank ≤ 220 |
| 33 | Alavi-Burness, arXiv:1311.6733, Tables 2 and 3 | G2(3), G2(4), F4(2), 2F4(2)' |
| 34 | Magaard-Malle-Tiep 2002, Thm 4.1, a stronger bound | - |
| 36 | Bäärnhielm, arXiv:0805.3742, Thm 2.1 | Sz(8) and Sz(32) completely |
| 37 | Lübeck, arXiv:2308.10971; arXiv:0905.1164; arXiv:0805.3742 | cyclic for every m; elements and subgroups in 2G2(27), 2F4(8) |
| 38 | - | all q ≤ 43 |

The weakest points:

1. **The models.** Except for A, 2A, B2, C and 2B2, no formal proof is known to us that TauCeti's matrix groups are
   the simply connected algebraic groups. Entries 4, 30, 31 and 32 depend on it.
2. **The theorem of Wang, Lv, Yan and Chen** in entry 1. It is almost the whole case of sporadic S, and it rests on
   one paper (arXiv:2009.07490 and its journal version). It was not taken on trust: two programs computed the lists
   of possible groups again, and with a short argument they give the theorem from the classification,
   Gruenberg-Kegel and Thompson. This derivation is not formalized.
3. **Entry 5 for E6, 2E6, E7, E8, F4, 2G2, 2F4** and the general case of 33, 34, 36 and 37 rest on the literature.
4. **Originals that were not opened in these checks:** Gorenstein-Lyons-Solomon 3 (the pages cited in Volume II were
   read for the paper), Carter, Steinberg 1968, Kleidman 1988, Kleidman-Liebeck, Huppert-Blackburn,
   Landazuri-Seitz, Broué-Malle, and the printed ATLAS except pp. x-xvi. For them the checks rely on papers that
   quote them.
