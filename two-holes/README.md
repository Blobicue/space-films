# Two become one

![Two black holes before the Milky Way, its light drawn into thin rings round each](still.jpg)

[Film in 4K](https://github.com/Blobicue/space-films/releases/download/two-holes-1.0.0/two-become-one-4k.mp4) · [Film in 1080p](https://github.com/Blobicue/space-films/releases/download/two-holes-1.0.0/two-become-one-1080p.mp4) · [The proofs](proofs)

By [Blobicue](https://orcid.org/0009-0004-2597-8942), 1 January 2027.

A film of 42 seconds of two black holes, each as heavy as ten suns, that go round each other before the Milky Way until they are one, and some of the mathematics behind it, proved in Lean 4. What is heard is the waves of space that they give off.

## In plain words

**What this says.** Two black holes that go round each other lose energy by shaking space itself. So they come closer and go round faster until they are one. The shaking can be turned into sound, and that rising tone is what one hears. The proofs are some of the mathematics behind this, written so that a computer program can check every step: how long the two have left, why the tone rises, and how much of their weight they can lose at most.

**What it does not say.** It is no new law of nature, and no discovery about real black holes. It does not say that the film shows the moment when they meet as it truly is. Nobody can work that out without a very large computer, and here it is a smooth guess. It does not say that experts have looked at it, as none have.

## How this was made

The film, the program that drew it, the proofs and this text were largely written by Claude, an AI model by Anthropic (Claude Opus 5.6), at the direction of Blobicue, who set the goals and is responsible for this record. That the proofs are right was checked by machine, as said below. Nobody who works in the field has reviewed them, nor whether the definitions say what they are meant to. The film is computed from equations, pixel by pixel. No image or video model was used.

## What is in it

- [`two-become-one-4k.mp4`](https://github.com/Blobicue/space-films/releases/download/two-holes-1.0.0/two-become-one-4k.mp4) and [`two-become-one-1080p.mp4`](https://github.com/Blobicue/space-films/releases/download/two-holes-1.0.0/two-become-one-1080p.mp4): the film, 60 frames a second, with sound.
- [`two-holes-proofs.zip`](https://github.com/Blobicue/space-films/releases/download/two-holes-1.0.0/two-holes-proofs.zip): the proofs, as a project that builds by itself. `PairLaws.lean` in it is the one file to read: it says all that is claimed, and nothing of the proofs.
- [`SHA256SUMS`](https://github.com/Blobicue/space-films/releases/download/two-holes-1.0.0/SHA256SUMS): to check that the files are whole.

## How near to the truth the film is

Nobody has a formula for how two black holes become one. Only large computers can solve Einstein's equations for it, and no such solution is used here.

- Far apart, the way the two go is known well. The space that light goes through is two exact holes laid over each other, which is nearly right: 4 to 15 % off Einstein's equations around one of the two, and up to 32 % at the worst place.
- From about five times their common mass (as a length) until they are one, how far apart they still are is a smooth guess, and the space is not a solution: 19 % off, and up to 43 % at the worst place. Take the shape of the dark in these moments for a good guess.
- Afterwards it is one hole that spins, and exact again.

## What is proved

For the formulas, not for the program that draws the film:

- How the two come closer by what the waves carry away, how long they have left, that the tone rises, and how often they still go round.
- That the tone tells only one mass of the two, and swings twice in each round.
- That two which do not spin can give away less than 29.3 % of what they weigh, and any two at most half.
- That light goes the right way through the space that stands for both, that this is just one hole once both are in one place, and how near two that stand still can come before it breaks down between them.

All of this is known physics (P. C. Peters, 1964; S. W. Hawking, 1971), or is about the picture, proved here so that a machine could check it. Taken for granted are slow circles by Newton's law, Einstein's quadrupole formula for what waves carry away, Hawking's area law, and how large the horizon of a spinning hole is. Nothing of Einstein's equations themselves is proved here.

## What is measured

- How one hole bends light that goes by, against the formula: within 0.07 %.
- The edge of the dark of a hole that moves at up to half the speed of light: within 0.1 %.
- The picture against the same light in finer steps: within 0.02 degrees.
- What the waves of the film carry away, against what the one that is left lacks: 0.043 of 0.048. The rest is in weaker waves that are not made.

The program and its tests are not part of this record.

## What is made up

- The bright stars are real ones, where they are in our sky. The Milky Way, its dust and the faint stars are made up, in about the right place.
- The picture is shown some 400 times slower than it would be. The tone is as high as it is in truth. There is no sound in space: a detector such as LIGO's measures these waves.
- There is no gas. The waves themselves are not seen in the sky, and would be far too weak to see.

## Credits

- What such a pair looks like was first shown in full by [Bohn and others (2014)](https://arxiv.org/abs/1410.7775), through a true simulation.
- The space is that of [Combi and Ressler (2024)](https://arxiv.org/abs/2403.13308). The way the two go is from Boyle and others (2007), [McWilliams (2019)](https://arxiv.org/abs/1810.00040) and Buonanno and Damour (1999). The one that is left is from Barausse, Morozova and Rezzolla (2012), Berti and Volonteri (2008), and Berti, Cardoso and Will.
- Stars: D. Hoffleit and W. H. Warren Jr., The Bright Star Catalogue, 5th revised edition, 1991.
- Proofs: Lean 4 and [Mathlib](https://github.com/leanprover-community/mathlib4), by its community, which the proofs build on and do not contain. That claims are kept in a file apart and held to the proofs by Lean's comparator is a way of working seen in [constantterm/gln](https://github.com/constantterm/gln). Nothing of its code is used.

## Licences

The proofs are under the MIT licence. The film and this text are under Creative Commons Attribution 4.0 (CC BY 4.0).
