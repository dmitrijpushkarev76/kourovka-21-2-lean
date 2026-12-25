# Slips found in the paper

The formalization found no error that affects a conclusion of the paper. It found three wrong numbers or
remarks without consequences. They are corrected in the published version (v1.0).

1. Vol. I, Supplement H', last row of the table (2F4): the right-hand side is 11.18, not 11.19.
2. Vol. I, TEXT C, 5.3 (iv): 2.4 ln log_2 3 = 1.105, not 1.106.
3. Vol. I, Supplement H', row D_4(2): "tightest w=2 line" was not literally true. The line for A_4 is tighter
   (16.64 against 16.48), but it is not needed.

**What this covers.** Many proofs in Lean take another way than the paper. Lean says nothing about the
arguments that were replaced. `DECISIONS.md` lists them.
