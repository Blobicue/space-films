# The proofs behind "Two become one"

Some mathematics of two black holes that become one, in Lean 4 with Mathlib. The record that this came with says what the film shows, how near to the truth it is, what is measured and what is made up.

**How this was made.** The proofs were largely written by Claude, an AI model by Anthropic (Claude Opus 5.6), at the direction of Blobicue. Lean checks that they are right. Whether the definitions say what they are meant to is for people to judge, and nobody who works in the field has reviewed them.

## Checking it

With [elan](https://github.com/leanprover/elan) on Linux, and bubblewrap for the last step:

```sh
./check.sh
```

`lean-toolchain` and `lake-manifest.json` fix the versions of Lean and Mathlib. The script fetches Mathlib already built (some gigabytes), builds the proofs, makes sure that none has a gap or rests on anything but the three axioms that all of Lean's mathematics rests on (`Axioms.lean`), and then runs `lake comparator --paranoid`. That holds the proofs to what `PairLaws.lean` says, word for word, and has them checked again by four other checkers, which are not Lean's own kernel: [lean4lean](https://github.com/digama0/lean4lean), [nanoda](https://github.com/ammkrn/nanoda_lib), [con-leche](https://github.com/leanprover/con-leche) and [con-ron](https://github.com/leanprover/con-ron).

Comments here and there name files of the program that draws the film (`scene/`, `live/`). That program is not part of this package.

## What is in it

- `PairLaws.lean`: all thirteen claims, with no proof. Read this one and `Pair/Formulas.lean`.
- `Pair/Formulas.lean`: the formulas.
- `Pair/Closer.lean`: how they come closer by what the waves take (`closes`), how long that lasts (`time_left`, `there_is`), that the tone rises (`rises`), how far round they still go (`angle_left`), and what the waves tell of their masses (`one_mass`, `twice`).
- `Pair/Given.lean`: the most that they can give away, if the horizons never get smaller in all: less than 29.3 in 100 for two that do not turn (`most_given`), and never more than half (`most_of_any`).
- `Pair/Sky.lean`: that light goes the right way through the space that stands for both (`way_right`), that this is one hole once they are in one place (`one_at_last`), and how near two can come before it breaks down between them (`between`).

Taken for granted: slow circles by Newton's law, Einstein's quadrupole formula for what waves carry away, Hawking's area law, and how large the horizon of a hole that turns is. All of this is known ([Peters, 1964](https://doi.org/10.1103/PhysRev.136.B1224); [Hawking, 1971](https://doi.org/10.1103/PhysRevLett.26.1344)). No earlier proof of it by a machine was found in papers, and two collections in Lean that name such things were not read, so it is not called the first.

## Licence

MIT, see `LICENSE`. Mathlib is not in this package; it is under the Apache License 2.0.
