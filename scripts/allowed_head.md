# ALLOWED.md: the theorems and computations that the paper quotes

In Lean each of them is a proposition: `Ext_…` for a published theorem, `Computation_…` for a finite
computation of the paper. There are @N@. They are the hypotheses of `Kourovka.MainTheorem`. All of them are
written out in `KourovkaLean/External/Allowed.lean` and `Tables.lean`.

- **@ASSUMED@ are assumed.** They are the fields of `ExternalFacts`, the only hypothesis of `kourovka_21_2`
  (`KourovkaLean/Main.lean`) besides those of the question.
- **@PROVED@ are proved** in `KourovkaLean/Proved/`, among them the finite computations of the paper. These are
  three statements in Lean; the paper counts `region2.py` and `surv2.py` as one computation.
- **@UNUSED@ are not needed as assumptions.** The paper quotes them. The Lean proof takes another way or, for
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

@TABLE@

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
