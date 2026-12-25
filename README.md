# Problem 21.2 of the Kourovka Notebook in Lean

Dmitry Pushkarev, dmitrijpushkarev76@gmail.com

A formalization in Lean 4 of the paper
[On Problem 21.2 of the Kourovka Notebook](https://github.com/dmitrijpushkarev76/kourovka-21-2).

**Question (M. Amiri).** Let S be a finite simple group and G a finite group with a bijection f : G → S such that
|x| divides |f(x)| for all x in G. Must G be simple?

**Result.** Yes, if 24 statements from the literature hold. They are assumed here, not proved. The first of them is
the classification of finite simple groups, together with the theorem of Wang, Lv, Yan and Chen on the sporadic
groups (arXiv:2009.07490). Lean checks the rest of the proof, including the finite computations of the paper.

```lean
theorem kourovka_21_2 (h : ExternalFacts) {S : Type u} {G : Type v} [Group S] [Group G] [Finite S]
    [IsSimpleGroup S] (f : G ≃ S) (hf : ∀ x, orderOf x ∣ orderOf (f x)) : IsSimpleGroup G
```

The theorem and the structure `ExternalFacts`, which has the 24 assumptions as its fields, are in
[`KourovkaLean/Main.lean`](KourovkaLean/Main.lean).

## What is assumed

| | |
|---|---|
| Simple groups | the classification; facts on the sporadic groups, among them the theorem of Wang, Lv, Yan and Chen: a group with the order of a sporadic group and a disconnected prime graph is isomorphic to it; orders, simplicity, outer automorphisms and Schur multipliers of the groups of Lie type; their covering groups X^F are perfect, with centres of the known orders; outer automorphisms of the alternating groups; coprime automorphisms |
| Finite groups | Thompson (fixed-point-free automorphisms), Gruenberg-Kegel |
| Prime numbers | Nagura, Rosser-Schoenfeld |
| Algebraic groups | Lang-Steinberg; Steinberg's counts of unipotent elements and of maximal tori; the classes and orders of maximal tori; connected centralizers; tables for G2, 3D4, 2G2; Broué-Malle |
| Particular groups | some subgroups of exceptional groups; a lower bound for the degrees of the nontrivial projective representations of 3D4(q) in another characteristic; centralizers in the Suzuki groups; cyclic subgroups of the Suzuki and Ree groups, and 2 × PSL(2,q) in 2G2(q); Dickson's partition of PSL(2,q) |

[`ALLOWED.md`](ALLOWED.md) gives for each of them the Lean text, the source, and how the statement was checked.

## What the theorem does not say

- It is **conditional**. If one of the 24 assumptions were false as it is stated in Lean, the theorem would say
  nothing. AI agents compared the assumptions with the paper, about half of them also with other literature, and
  tested most of them by computer. They are not proved.
- The assumptions on groups of Lie type are about the matrix groups in the library
  [TauCeti](https://github.com/TauCetiProject/TauCeti). So they also say that these are the groups of the literature.
- For the 26 sporadic groups S almost nothing is proved here. The theorem of Wang, Lv, Yan and Chen gives at once
  that G is isomorphic to S. The paper does the same.
- The proof does not follow the paper everywhere. [`DECISIONS.md`](DECISIONS.md) lists the arguments of the paper
  that were replaced. Lean says nothing about them.
- The theorem says that G is simple. Where the paper also says that G is isomorphic to S, separate theorems prove
  it (stated in `KourovkaLean/Blueprint/`, for example `Theorem_C` and `III_TheoremA`). The few exceptions are at the
  end of `DECISIONS.md`.
- Neither the paper nor this formalization has been peer reviewed.

## How to check it

With [Lean](https://lean-lang.org/install/) installed and about 20 GB of free disk space:

    lake exe cache get
    lake cache get --package=TauCeti
    lake build
    lake env lean scripts/axioms.lean

The first two commands download Mathlib and TauCeti in compiled form. `lake build` then compiles the 421 files of
this project. This took two hours on a laptop with 8 GB of memory. It prints many warnings (old names of lemmas,
unused arguments, Lean's module system). They do not concern the proofs.

The last command prints the axioms behind the theorem: `propext`, `Classical.choice` and `Quot.sound`, the three
standard axioms of Lean. The project contains no `sorry`, no axiom of its own and no `native_decide`.

The theorem was also checked by [con-leche](https://github.com/leanprover/con-leche), an independent checker that
comes with Lean. It accepted the theorem and everything behind it, 138,227 definitions and lemmas, among them the
parts of Mathlib and TauCeti that are used:

    lake env sh -c 'con-leche --olean --jobs=1 --search-path="$LEAN_PATH" --constant=Kourovka.kourovka_21_2 KourovkaLean.Main'

This took half an hour and up to 7.5 GB of memory.

## Files

| | |
|---|---|
| `KourovkaLean/Main.lean` | the final theorem. Start here |
| `KourovkaLean/External/` | the statements of the results that the paper quotes, among them the 24 assumptions |
| `KourovkaLean/Proved/` | proofs of nine of these results, among them the finite computations |
| `KourovkaLean/Blueprint/` | the statements of the lemmas, with the lines of the paper |
| `KourovkaLean/Top/`, `TrackA/` to `TrackG/`, `Item1/` to `Item4/`, `Lib/` | the proofs |
| `BLUEPRINT.md` | where each part of the paper is in Lean |
| `ALLOWED.md` | the quoted results: 24 assumed, 9 proved, 8 not needed |
| `DECISIONS.md` | where the Lean proofs differ from the paper |
| `ERRORS.md` | slips found in the paper, corrected in its version v1.0 |

## Use of AI

The Lean code and the documents were written by Claude (Anthropic). Lean checks the proofs. It does not check
whether the statements mean what they should. This has to be read: the theorem, the definitions it uses, and the 24
assumptions. The author is responsible for the content.
