# Nothing here stands still

![Beside a spinning black hole, seen from close by: gas drawn out into bright rings round the dark, and one small lantern in front of it](still.jpg)

[Film, 62 MB](nothing-stands-still-1080p.mp4?raw=true) · [The proofs](proofs)

By [Blobicue](https://orcid.org/0009-0004-2597-8942), 1 January 2027.

A film of 77 seconds from beside a black hole that spins at up to 99.8 % of the fastest it can, and the mathematics behind it, proved in Lean 4. Near such a hole space itself is taken round, and everything in it, whatever engine it has. Lanterns are let go there. Each is seen more than once, as its light comes straight and again round the hole.

## In plain words

**What this says.** When a black hole spins, it drags space round with it. Close to it nothing can hold its place, whatever engine it has. The film shows what somebody there would see, worked out from Einstein's theory as it stands in textbooks. The proofs are the mathematics behind such statements, written so that a computer program can check every step, as one checks a sum and not an opinion.

**What is special.** Light can circle such a hole many times, so the same thing is seen again and again in ever thinner rings. In 2026 others found a short formula for how thin those rings get when the hole spins nearly as fast as it can. They tried it out with numbers. Here is a proof that it holds, with a limit on how far off it can be. One of them also gave a finer second part of it, which comes nearer to the truth. That is proved here too, with a limit of its own.

**What it does not say.** It is no new law of nature, and no discovery about a real black hole. It does not say that the film is right in every detail: part of it is made up, and listed below. It does not say that experts have looked at it, as none have.

## How this was made

The film, the program that drew it, the proofs and this text were largely written by Claude, an AI model by Anthropic (Claude Opus 5.6), at the direction of Blobicue, who set the goals and is responsible for this record. That the proofs are right was checked by machine, as said below. Nobody who works in the field has reviewed them, nor whether the definitions say what they are meant to. The film is computed from equations, pixel by pixel. No image or video model was used.

## What is in it

- [`nothing-stands-still-1080p.mp4`](nothing-stands-still-1080p.mp4?raw=true): the film, 1920 by 1080, 60 frames a second, with sound.
- [`proofs`](proofs): the proofs, as a project that builds by itself. `Challenge.lean` in it is the short file that says what is claimed of the ring law and its second term, and nothing of the proofs.

## What is proved

For the formulas, not for the program that draws the film:

- Near a hole that spins nothing stands still, whatever engine it has, and at the horizon all goes round at one rate.
- What is dropped with no push to the side is taken round all the same, without end by the time far away.
- The faster the hole spins, the nearer gas can circle it.
- Light and falling things keep four numbers on their way, Carter's among them, and where light can circle, which is the edge of the dark.
- Each thing is seen again and again, in rings that close in on the edge of the dark, and how fast those thin out, for light in the plane of the gas and out of it.
- One law for the rings of a hole that spins nearly as fast as one can, for light in the plane of its gas that goes with the hole.

- The second term of that law, and how much is left after it.

All of these are known physics, proved here again so that a machine could check them. The law for the rings is a known formula too. It is from S. Chowdhury ([arXiv:2610.02900](https://arxiv.org/abs/2610.02900)) and from González-Moya, Övgün and Saavedra ([arXiv:2610.21848](https://arxiv.org/abs/2610.21848)), who found it by matching two approximations and tried it out in numbers. Here is the first proof of it that we could find, with a proven limit on its error. The second term is Chowdhury's alone (equation 65 there, for light from far away to far away). Here it is proved for light between any two places that are not too near the hole, also with a limit on what is left, and no earlier proof of it was found either. What is left gets smaller and smaller as the hole nears the fastest spin and the light passes nearer to the edge of the dark, but that is not shown for rings so late that the light has gone round an enormous number of times. Both limits are crude: by numbers that were tried out, the true error is far smaller. There may be earlier proofs that we did not find.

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

None of the people named here had a part in this, or has looked at it.

**Used in the film**

- **The space round the hole.** R. P. Kerr, [Gravitational Field of a Spinning Mass as an Example of Algebraically Special Metrics](https://doi.org/10.1103/PhysRevLett.11.237), 1963. How light and falling things go in it: B. Carter, [Global Structure of the Kerr Family of Gravitational Fields](https://doi.org/10.1103/PhysRev.174.1559), 1968.
- **The edge of the dark.** J. M. Bardeen, [Timelike and null geodesics in the Kerr metric](https://ui.adsabs.harvard.edu/abs/1973blho.conf..215B/abstract), 1973, and for who stands still beside a hole J. L. Synge, [The Escape of Photons from Gravitationally Intense Stars](https://doi.org/10.1093/mnras/131.3.463), 1966. How a view changes for who moves: A. Einstein, [Zur Elektrodynamik bewegter Körper](https://doi.org/10.1002/andp.19053221004), 1905.
- **The gas.** How near it can circle: J. M. Bardeen, W. H. Press and S. A. Teukolsky, [Rotating Black Holes](https://doi.org/10.1086/151796), 1972. How hot it is: D. N. Page and K. S. Thorne, [Disk-Accretion onto a Black Hole](https://doi.org/10.1086/152990), 1974. How its light is shifted: J.-P. Luminet, [Image of a spherical black hole with thin accretion disk](https://www.semanticscholar.org/paper/Image-of-a-spherical-black-hole-with-thin-accretion-Luminet/f7620b57e0446b24b0fb149ff7eef929237c7c2d), 1979.
- **How fast the hole can spin.** K. S. Thorne, [Disk-Accretion onto a Black Hole. II. Evolution of the Hole](https://doi.org/10.1086/152991), 1974.
- **The stars.** D. Hoffleit and W. H. Warren Jr., [The Bright Star Catalogue, 5th revised edition](http://ui.adsabs.harvard.edu/abs/1995yCat.5050....0H/abstract), 1991, for where the bright stars are, how bright and how hot. Read from [the file that brettonw made of it](https://github.com/brettonw/YaleBrightStarCatalog) (MIT licence). How our galaxy lies among them: [The Hipparcos and Tycho Catalogues](https://www.cosmos.esa.int/web/hipparcos/catalogues), ESA, 1997.
- **Colours and light.** How the eye sees the light of something hot: C. Wyman, P.-P. Sloan and P. Shirley, [Simple Analytic Approximations to the CIE XYZ Color Matching Functions](https://jcgt.org/published/0002/02/01/paper.pdf), 2013. How bright light spreads in the eye: J. Jimenez, [Next Generation Post Processing in Call of Duty: Advanced Warfare](https://www.iryoku.com/next-generation-post-processing-in-call-of-duty-advanced-warfare/), 2014.
- **Pieces of program.** D. Hoskins, [Hash without Sine](https://www.shadertoy.com/view/4djSRW) (MIT licence), which scatters the made-up stars. S. L. Moshier, [Cephes](https://www.netlib.org/cephes/), for an exact angle.
- **The words** are set in [Instrument Serif](https://github.com/Instrument/instrument-serif), by the Instrument Serif Project Authors (SIL Open Font License).
- **The sound** is made from the same formulas as the picture. No recording and nobody else's music is in it.

**Used in the proofs**

- **The law for the rings.** S. Chowdhury, [Uniform Strong-Deflection Lensing in Near-Extremal Kerr](https://arxiv.org/abs/2610.02900), 2026, and V. González-Moya, A. Övgün and J. Saavedra, [Photon-Return and Polar-Focusing Crossovers near Extremal Kerr](https://arxiv.org/abs/2610.21848), 2026. The formula is theirs, and its second term is Chowdhury's.
- Whose the rest of the mathematics is stands, with links, in [the README of the proofs](proofs/README.md#whose-it-is).
- **The proofs.** [Lean 4](https://github.com/leanprover/lean4) and [Mathlib](https://github.com/leanprover-community/mathlib4), by its community, which the proofs build on and do not contain. Checked again by [lean4lean](https://github.com/digama0/lean4lean) (M. Carneiro), [nanoda](https://github.com/ammkrn/nanoda_lib) (ammkrn), [con-leche](https://github.com/leanprover/con-leche) and [con-ron](https://github.com/leanprover/con-ron) (both from the Lean FRO).

**A way of working, with nothing of its code**

- That claims are kept in a file apart and held to the proofs by Lean's comparator is a way of working seen in [constantterm/gln](https://github.com/constantterm/gln).

## Licences

The proofs are under the MIT licence. The film and this text are under Creative Commons Attribution 4.0 (CC BY 4.0).
