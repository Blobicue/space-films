# Nothing here stands still

![Beside a spinning black hole, seen from close by: gas drawn out into bright rings round the dark, and one small lantern in front of it](still.jpg)

[Film in 4K](https://github.com/Blobicue/space-films/releases/download/spinning-hole-1.0.0/nothing-stands-still-4k.mp4) · [Film in 1080p](https://github.com/Blobicue/space-films/releases/download/spinning-hole-1.0.0/nothing-stands-still-1080p.mp4) · [The proofs](proofs)

By [Blobicue](https://orcid.org/0009-0004-2597-8942), 1 January 2027.

A film of 77 seconds from beside a black hole that spins at up to 99.8 % of the fastest it can, and the mathematics behind it, proved in Lean 4. Near such a hole space itself is taken round, and everything in it, whatever engine it has. Lanterns are let go there. Each is seen more than once, as its light comes straight and again round the hole.

## In plain words

**What this says.** When a black hole spins, it drags space round with it. Close to it nothing can hold its place, whatever engine it has. The film shows what somebody there would see, worked out from Einstein's theory as it stands in textbooks. The proofs are the mathematics behind such statements, written so that a computer program can check every step, as one checks a sum and not an opinion.

**What is special.** Light can circle such a hole many times, so the same thing is seen again and again in ever thinner rings. In 2026 others found a short formula for how thin those rings get when the hole spins nearly as fast as it can. They tried it out with numbers. Here is a proof that it holds, with a limit on how far off it can be.

**What it does not say.** It is no new law of nature, and no discovery about a real black hole. It does not say that the film is right in every detail: part of it is made up, and listed below. It does not say that experts have looked at it, as none have.

## How this was made

The film, the program that drew it, the proofs and this text were largely written by Claude, an AI model by Anthropic (Claude Opus 5.6), at the direction of Blobicue, who set the goals and is responsible for this record. That the proofs are right was checked by machine, as said below. Nobody who works in the field has reviewed them, nor whether the definitions say what they are meant to. The film is computed from equations, pixel by pixel. No image or video model was used.

## What is in it

- [`nothing-stands-still-4k.mp4`](https://github.com/Blobicue/space-films/releases/download/spinning-hole-1.0.0/nothing-stands-still-4k.mp4) and [`nothing-stands-still-1080p.mp4`](https://github.com/Blobicue/space-films/releases/download/spinning-hole-1.0.0/nothing-stands-still-1080p.mp4): the film, 60 frames a second, with sound.
- [`spinning-hole-proofs.zip`](https://github.com/Blobicue/space-films/releases/download/spinning-hole-1.0.0/spinning-hole-proofs.zip): the proofs, as a project that builds by itself. `Challenge.lean` in it is the short file that says what is claimed of the ring law, and nothing of the proofs.
- [`SHA256SUMS`](https://github.com/Blobicue/space-films/releases/download/spinning-hole-1.0.0/SHA256SUMS): to check that the files are whole.

## What is proved

For the formulas, not for the program that draws the film:

- Near a hole that spins nothing stands still, whatever engine it has, and at the horizon all goes round at one rate.
- What is dropped with no push to the side is taken round all the same, without end by the time far away.
- The faster the hole spins, the nearer gas can circle it.
- Light and falling things keep four numbers on their way, Carter's among them, and where light can circle, which is the edge of the dark.
- Each thing is seen again and again, in rings that close in on the edge of the dark, and how fast those thin out, for light in the plane of the gas and out of it.
- One law for the rings of a hole that spins nearly as fast as one can, for light in the plane of its gas that goes with the hole.

All of these are known physics, proved here again so that a machine could check them. The last is a known formula too. It is from S. Chowdhury ([arXiv:2610.02900](https://arxiv.org/abs/2610.02900)) and from González-Moya, Övgün and Saavedra ([arXiv:2610.21848](https://arxiv.org/abs/2610.21848)), who found it by matching two approximations and tried it out in numbers. Here is the first proof of it that we could find, with a proven limit on its error. That limit is crude: by numbers that were tried out, the true error is far smaller. There may be earlier proofs that we did not find.

Taken for granted are the metrics of Schwarzschild and Kerr as they stand in the books, and that light and matter follow their straightest ways. That Einstein's equations lead to these metrics is not proved here.

## What is measured

The program is held to exact answers by tests, on what is really drawn:

- How wide the dark is: within 0.3 %. Where the gas is seen: 0.1 % for the first image, 0.3 % for the second, 5 % for the third. These are for a hole that does not spin; with spin, light is held to a second calculation in other coordinates.
- How fast each image of a lantern is seen to blink, against how much its light is shifted: within 3 %, or 0.004 where it has nearly stopped.
- The light of the gas near a hole with a spin of 0.998, against a finer calculation: within 5 to 7 %, and 17 % where one looks nearly along the gas.

The program and its tests are not part of this record.

## What is made up

- The pattern of the gas is drawn and not simulated, and so is how dense it is. Gas this close would be too hot to see.
- The picture is dimmed on the way in, as eyes would get used to it, and nearer in all is shown slower. The dark rim round the later images of a lantern is drawn so that they can be seen.
- When the spin changes it does so everywhere at once, which no hole can do.
- There is no sound in space. Each tone is the gas on that side: as high as it goes round fast, and shifted as its light is.
- The 2,887 brightest stars are where they are in our sky. Fainter ones and the clouds of the Milky Way are made up.

## Credits

- Stars: D. Hoffleit and W. H. Warren Jr., The Bright Star Catalogue, 5th revised edition, 1991.
- The physics is that of R. P. Kerr, B. Carter, J. M. Bardeen, W. H. Press, S. A. Teukolsky, K. S. Thorne and others. `README.md` in the proofs says what is whose.
- Proofs: Lean 4 and [Mathlib](https://github.com/leanprover-community/mathlib4), by its community, which the proofs build on and do not contain. That claims are kept in a file apart and held to the proofs by Lean's comparator is a way of working seen in [constantterm/gln](https://github.com/constantterm/gln). Nothing of its code is used.
- The words in the film are set in Instrument Serif (SIL Open Font License).

## Licences

The proofs are under the MIT licence. The film and this text are under Creative Commons Attribution 4.0 (CC BY 4.0).
