# The proofs behind "A star torn apart"

Some mathematics of a star that a black hole tears apart, in Lean 4 with Mathlib. The record that this came with says what the film shows, what is left out, what is measured and what is made up.

**How this was made.** The proofs were largely written by Claude, an AI model by Anthropic (Claude Opus 5.6), at the direction of Blobicue. Lean checks that they are right. Whether the definitions say what they are meant to is for people to judge, and nobody who works in the field has reviewed them.

## Checking it

With [elan](https://github.com/leanprover/elan) on Linux, and bubblewrap for the last step:

```sh
./check.sh
```

`lean-toolchain` and `lake-manifest.json` fix the versions of Lean and Mathlib. The script fetches Mathlib already built (some gigabytes), builds the proofs, makes sure that none has a gap or rests on anything but the three axioms that all of Lean's mathematics rests on (`Axioms.lean`), and then runs `lake comparator --paranoid`. That holds the proofs to what `TornLaws.lean` says, word for word, and has them checked again by four other checkers, which are not Lean's own kernel: [lean4lean](https://github.com/digama0/lean4lean), [nanoda](https://github.com/ammkrn/nanoda_lib), [con-leche](https://github.com/leanprover/con-leche) and [con-ron](https://github.com/leanprover/con-ron).

Comments here and there name files of the program that draws the film (`live/`). That program is not part of this package.

## What is in it

- `TornLaws.lean`: all thirteen claims, with no proof. Read this one and `Torn/Formulas.lean`.
- `Torn/Formulas.lean`: what is reckoned, and nothing else.
- `Torn/Fall.lean`: the program reckons each bit's fall by the clock of who is far away. That keeps its turning (`keeps_turning`) and its energy (`keeps_energy`), as near a hole that does not turn it has to. What turns by less than 2 is taken (`taken`), and how much the star has to turn to come as near as it does and no nearer (`nearest`).
- `Torn/Apart.lean`: nearer than `r³ = 2 R³ M / m` the hole pulls the near side of a star away from its middle harder than the star holds it (`too_close`). Whether a star is torn outside of the horizon, where it can be seen, hangs on how heavy the hole is (`seen_to_be_torn`, which takes the place that is usually named for it, `r³ = R³ M / m`, a little nearer in): round the heaviest ones stars are swallowed whole. What is nearer than the middle just then stays, what is further is gone for good (`half_stays`).
- `Torn/Fades.lean`: what comes back gets less as time to the power of -5/3 in the end (`fades`), for every star of which some is only just held, with no jump in how much. It does so from the beginning only if there is as much of each energy (`fades_at_once`), which is what Rees (1988) took for granted and no real star has.

Taken for granted: that the star comes from rest far away, that all of it goes at one speed as it comes apart (`half_stays`), that each bit goes its own way from then on, and that nothing but the hole's pull as Newton has it counts far out (`back`, `half_stays`, `fades`). That the light fades as what comes back does is not proved.

## Whose it is

None of it is new to physics. Where a star is torn is from [Hills (1975)](https://doi.org/10.1038/254295a0), what comes back and how it gets less from [Rees (1988)](https://doi.org/10.1038/333523a0) and [Phinney (1989)](https://resolver.caltech.edu/CaltechAUTHORS:20190605-100857897), and that the beginning is not so from [Lodato, King and Pringle (2009)](https://arxiv.org/abs/0810.1288). The space round the hole is that of [Schwarzschild (1916)](https://arxiv.org/abs/physics/9905030). One search found no earlier proof of it by a machine, which is not to say that there is none.

## Licence

MIT, see `LICENSE`. Mathlib is not in this package; it is under the Apache License 2.0.
