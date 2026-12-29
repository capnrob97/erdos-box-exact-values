# The box problem on small, thin and tall blocks: exact values, with Lean proofs

Take a block of cells, `a` long, `b` wide and `c` tall. Fill as many cells as you can, but never all
8 corners of a box. (A box is any two lengths, two widths and two heights. They need not be next to
each other.) How many cells can you fill? Call the answer `F(a,b,c)`.

This repository gives the exact answer for every block with sides up to 6, except the 6 × 6 × 6 cube,
and for some families of thin and tall blocks.

- **[Box_blocks_proof.pdf](Box_blocks_proof.pdf)**: the proofs in ordinary mathematics. Start here.
- **[Box_blocks_Lean_proof.pdf](Box_blocks_Lean_proof.pdf)**: the same text with the Lean lemma and line numbers for each step, and all the Lean files.
- **The paper** is published as [hexagon:2612.10782](https://hexagonmath.org/2612.10782). The first PDF here has the same text.
- **The Lean proofs on prove2.me**: [PROVE2ME.md](PROVE2ME.md) has a link for each of the 29 results.

**New in version 1.1 (28 December 2026):** the links to the paper and to prove2.me, and PDFs with the text of the published
paper. The results, the Lean files, the examples and the search programs are the same as in version 1.0.

## Results

**Small blocks.** "Lean" means that the value is proved in Lean 4, a program that checks each step of
a proof. "Computer" means that the example is checked directly, and that two separately written search
programs found that one cell more is impossible.

| Block | Answer | Checked by | | Block | Answer | Checked by |
|---|---|---|---|---|---|---|
| 3 × 4 × 4 | 37 | Lean | | 4 × 4 × 7 | 80 | Lean |
| 3 × 4 × 5 | 45 | Lean | | 4 × 5 × 5 | 72 | Lean |
| 3 × 4 × 6 | 53 | Lean | | 4 × 5 × 6 | 85 | Lean |
| 3 × 5 × 5 | 55 | Lean | | 4 × 5 × 7 | 97 | Lean |
| 3 × 5 × 6 | 65 | Lean | | 4 × 6 × 6 | 100 | Computer |
| 3 × 6 × 6 | 78 | Lean | | 5 × 5 × 5 | 88 | Computer |
| 4 × 4 × 4 | 49 | Lean | | 5 × 5 × 6 | 104 | Computer |
| 4 × 4 × 5 | 60 | Lean | | 5 × 5 × 7 | 119 | Computer |
| 4 × 4 × 6 | 70 | Lean | | 5 × 6 × 6 | 122 | Computer |

For 3 × 3 × `c` the answer is `6c + 4` when `c ≥ 3` (Lean). For the 6 × 6 × 6 cube the answer is between
144 and 146; the upper limit 146 uses the computer searches, and Lean proves 151.

**Thin blocks (Lean).** Write `C(a,2) = a(a-1)/2`, and let `z` be the most cells of a flat `b × c` grid without
a filled rectangle. The simple limit `bc + C(a,2)·z` is reached exactly when the grid has `C(a,2)` such
fillings with `z` cells each, no two sharing a cell. So for every prime power `q ≥ C(a,2)`:

> `F(a, q², q²+q) = q²(q²+q) + C(a,2)·q²(q+1)`

**Tall blocks (Lean).** A rule for when the simple limit is reached, in any number of dimensions, and exact
formulas for seven small bases where it is not. These were already in
[erdos-box-tall-blocks](https://github.com/capnrob97/erdos-box-tall-blocks) and are included here so that everything is in one place.

`Check.lean` states all 29 Lean results in plain form.

## What is new, and what is known

- The simple limit for thin blocks, the formula for tall blocks, and the idea of building a block from separate layers are due to E. Mulrenin and B. Nagle, *Some imbalanced hypergraph Zarankiewicz numbers*, Bulletin of the ICA 102 (2024), 116–128.
- The flat problem is Zarankiewicz's problem. The limit used for the thin formula is due to Kővári, Sós and Turán (1954).
- 4 × 4 × 4 = 49 and 5 × 5 × 5 = 88 are from our earlier repository [erdos-box-5x5x5](https://github.com/capnrob97/erdos-box-5x5x5).
- We have not found the other small values, the "exactly when" rule for thin blocks or the thin formula in the literature (last search: 28 December 2026). The arguments for thin and tall blocks are short, so they may be known. If you know an earlier source, please open an issue.

## How it was checked

- The definitions in `TallBox/Defs.lean` are the same file as in our release of 24 December 2026. If a theorem said anything weaker or different, `Check.lean` would not compile.
- The Lean proofs use only Lean's three standard axioms. The finite checks are run by Lean itself (`decide +kernel`), not by an outside program.
- The same proofs are also on [prove2.me](https://prove2.me), which checked them again on its own computers with the same version of Lean. There they are packaged differently: 100 separate theorems and 3 pages of definitions, and six large finite checks are cut into smaller steps to save memory. So the files there are not identical to the files here.
- `check_examples.py` checks the 19 example blocks in `examples.json` directly. `check_tall.py` checks the examples for tall blocks.
- `searches/` has the search programs and the complete output of each run. `searches/check_logs.py` checks that no starting layer was skipped.

## What could still be wrong

- Lean checks the proofs, not the meaning of the definitions. Please read `TallBox/Defs.lean`; it is short.
- The five values marked "Computer" are not proved in Lean. The two programs were written separately, but both build the block layer by layer and use the answers for smaller blocks. A mistake in that common idea would affect both. The answer for 5 × 6 × 6 uses the one for 5 × 5 × 6.
- No mathematician has reviewed this work.

## Check it yourself

You need [elan](https://github.com/leanprover/elan) and a computer with 32 GB of memory. The build takes about half an hour
on a fast machine. A few files need up to 12 GB each; they are linked so that Lean builds them one after another.

```bash
sha256sum -c SHA256SUMS
lake exe cache get
lake build
lake env lean Check.lean
python3 check_examples.py
python3 check_tall.py
python3 searches/check_logs.py
```

`Check.lean` must print `[propext, Classical.choice, Quot.sound]` for each of the 29 theorems.
Lean version 4.33.1, Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.

To run the searches again:

```bash
gcc -O3 -march=native -fopenmp -o layer_search searches/claude/layer_search.c
gcc -O3 -march=native -fopenmp -o layer_search_566 searches/claude/layer_search_566.c
g++ -O2 -std=c++17 -pthread -o solver11 searches/bonnie/main.cpp
```

The arguments for the runs are in the first lines of the logs. Most runs take seconds; 5 × 5 × 7 takes minutes, and
5 × 6 × 6 took 17 minutes with one program and two and a half hours with the other.

## Who did what

- **Robert Foster** directed the project and is responsible for this release.
- **Claude** (Anthropic) chose the questions, found most of the arguments and examples, wrote the definitions, the statements, the plans, many of the finite checks in Lean and one of the two search programs for each block, checked every proof, and wrote the documents.
- **Clyde**, a local agent (OpenClaw running Qwen4-35B-A3B on a DGX Spark), wrote most of the other Lean proofs. For the earlier part Clyde had detailed instructions, and Claude had first tested some of the steps for 4 × 5 × 5 and 4 × 5 × 6 with proofs of its own. For the later part, including the thin blocks, Clyde had only statements, ideas and hints. Clyde also cut the largest check for 4 × 5 × 5 into small parts.
- **Bonnie**, a second local agent (Hermes Agent with qwen3.6 27B), wrote the other search program, cut the checks for 4 × 4 × 7 and 4 × 5 × 6 into small parts, and found and checked the example for 3 × 4 × 6.

Each Lean file added since the last release says who wrote it.

## License

MIT, see `LICENSE`.
