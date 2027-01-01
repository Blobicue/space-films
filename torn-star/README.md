# A star torn apart

![A black hole with a glowing blue-white stream of gas that comes in from the right, bends round it and is torn into wisps](still.jpg)

[Film, 60 MB](torn-star-1080p.mp4?raw=true) · [The proofs](proofs)

By [Blobicue](https://orcid.org/0009-0004-2597-8942), 1 January 2027.

A film of 56 seconds of a star that comes too near to a black hole, and some of the mathematics behind it, proved in Lean 4. The star is drawn out into a stream. Half of it is thrown away for good, and the other half comes back, wraps round the hole and meets itself.

## In plain words

**What this says.** A black hole pulls harder on the near side of a star than on its far side. If the star comes too near, that difference is stronger than the star's own weight, which holds it together, and it is torn. Astronomers have seen flares in far galaxies that they take for this. The proofs are some of the mathematics behind it, written so that a computer program can check every step: how near is too near, which half of the star comes back, and how what comes back gets less with time.

**What is shown.** The star is a white dwarf, a burnt-out star as large as a planet, of 0.6 of our Sun's mass. The hole is as heavy as 10,000 suns. Such a pair was chosen because all of it then takes minutes and not months.

**What it does not say.** It is no new law of nature, and no discovery about a real star. It does not say that the film is right in every detail: what was left out and what is only made to look right is listed below. It does not say that experts have looked at it, as none have.

## How this was made

The film, the program that drew it, the proofs and this text were largely written by Claude, an AI model by Anthropic (Claude Opus 5.6), at the direction of Blobicue, who set the goals and is responsible for this record. That the proofs are right was checked by machine, as said below. Nobody who works in the field has reviewed them, nor whether the definitions say what they are meant to. The film is computed from equations: first what the gas does, grain by grain, and then each pixel. No image or video model was used.

## What is in it

- [`torn-star-1080p.mp4`](torn-star-1080p.mp4?raw=true): the film, 1920 by 1080, 60 frames a second, with sound.
- [`proofs`](proofs): the proofs, as a project that builds by itself. `TornLaws.lean` in it is the one file to read: it says all that is claimed, and nothing of the proofs.

## What is proved

Thirteen statements about formulas, which `TornLaws.lean` lists, and nothing else. The program that reckons the gas is tested against them, and not proved. Neither is the picture, nor the sound. In words, they say:

- That the fall, as it is reckoned here, keeps the energy and the turning that it has to keep near a hole that does not spin, and how much turning brings the star just so near and no nearer.
- From how near on the hole pulls the near side of a star away from its middle harder than the star holds it, and for which holes a star is torn outside of the horizon, where it can be seen. (The second takes the place that is usually named for it, a little nearer in.)
- That what is nearer to the hole as the star comes apart stays with it, and what is further away is gone for good.
- That what comes back gets less as time to the power of -5/3 in the end, for every star of which some is only just held, with no jump in how much. And that it does so from the beginning only if there is as much of each energy.

All of this is known physics (Hills, 1975; Rees, 1988; Phinney, 1989), proved here so that a machine could check it. Taken for granted is that the star comes from rest far away, that all of it goes at one speed as it comes apart, that each bit goes its own way from then on, and that far out the hole pulls as Newton has it. That the light fades as what comes back does is not proved.

## What is measured

How near the program comes to what is known without it:

- The energy and the turning of a fall: within one millionth. How near a fall comes, against the proof: within 0.0001 of the horizon's radius.
- How much the hole bends light that passes far off: within 2 %. The edge of the dark: within 0.01 %.
- A star by itself, its heat against its weight: within 2 %. How dense its middle is: within 12 %, in a test with only 3,000 grains. The star in the film has two million, and what comes back of it is followed as 2.7 million smaller ones.
- How much of the star stays: 51.0 of 100, where the proofs give all that was nearer than the middle, which is half of an even star.
- How what comes back gets less: from 55 minutes on, as time to a power between -1.68 and -1.79, where -5/3 (-1.67) is proved for the end. This was not followed for so long. It is reckoned from how each grain moved two minutes after the star was torn, as if each went its own way from there.

The program and its tests are not part of this record.

## What is left out

- The hole does not spin. Its pull is that of Einstein's theory, and the star's own weight and pressure are Newton's. What comes back has no weight of its own: beside the hole's pull it is about a hundred thousand times too small to matter.
- The gas is a simple one. A real white dwarf has a little more to it, and torn from nearer than here it might catch fire in its middle. This one is not expected to, and here it can not.
- What comes back is so hot and thin that the light caught in it holds it up, and its pressure is reckoned so. But none of that light gets out of the gas on its way. In truth some would, and would blow part of the gas away with it.

## What is made up

- **How bright it is.** Gas like this shines mostly in X-rays. What is shown is the small part that an eye could see, and for each part of the film the camera is set as bright as is good to look at. Within one part, how much brighter hotter gas is, and its colour, are not made up.
- **How far one sees into the gas.** In truth one would look at a white wall. The gas here is about a hundred million times harder to see through than it would have to be to see into it. So it is thinned, by as much for each part of the film as lets the dense gas stand out. What is true is that dense gas hides more than thin gas, and by how much more.
- **How hot the star and the torn bits are.** The heat of the star was chosen. In the third part, where the camera draws back, it is turned up as the gas spreads, which would otherwise go dark. The heat of what comes back was not chosen: it follows from its pressure.
- **Lone grains.** A grain with few others near it is drawn wider and thinner, so that it is not seen as a dot.
- **The time.** The first two parts are shown slower than they are, at 0.46 and at 0.4 of the speed, and the last two 16 and 20 times as fast. The film ends eleven minutes after the star has passed, before the flare fades.
- **The sound.** There is no sound in space. Each tone is a beat of the gas, twelve octaves higher than it is: how fast it would ring by its own weight, or how fast the hole pulls at it, whichever is faster there. It is as loud as that gas is bright, and comes from where it is seen.
- **The sky.** The 2,887 brightest stars are where they are in our sky. Fainter ones and the clouds of the Milky Way are made up. A camera set for gas so bright would see none of them: they are kept in sight for the look.

## Credits

None of the people named here had a part in this, or has looked at it.

**Used in the film**

- **The space round the hole.** K. Schwarzschild, [On the gravitational field of a mass point according to Einstein's theory](https://arxiv.org/abs/physics/9905030), 1916.
- **The star before it is torn.** J. H. Lane, [On the theoretical temperature of the Sun](https://doi.org/10.2475/ajs.s2-50.148.57), 1870, and R. Emden, Gaskugeln, 1907.
- **Gas reckoned as grains.** R. A. Gingold and J. J. Monaghan, [Smoothed particle hydrodynamics: theory and application to non-spherical stars](https://doi.org/10.1093/mnras/181.3.375), 1977, and L. B. Lucy, [A numerical approach to the testing of the fission hypothesis](https://doi.org/10.1086/112164), 1977. In the form of V. Springel and L. Hernquist, [Cosmological SPH simulations: The entropy equation](https://arxiv.org/abs/astro-ph/0111016), 2002. The shape of a grain: H. Wendland, [Piecewise polynomial, positive definite and compactly supported radial functions of minimal degree](https://doi.org/10.1007/BF02123482), 1995.
- **Where gas runs into gas.** J. J. Monaghan, [SPH and Riemann Solvers](https://doi.org/10.1006/jcph.1997.5732), 1997, as V. Springel has it in [The cosmological simulation code GADGET-2](https://arxiv.org/abs/astro-ph/0505010), 2005, and D. S. Balsara, [von Neumann stability analysis of smoothed particle hydrodynamics](https://doi.org/10.1016/S0021-9991%2895%2990221-X), 1995.
- **How the grains pull at each other, and when each is reckoned again.** J. Barnes and P. Hut, [A hierarchical O(N log N) force-calculation algorithm](https://doi.org/10.1038/324446a0), 1986, and T. R. Saitoh and J. Makino, [A Necessary Condition for Individual Time-Steps in SPH Simulations](https://arxiv.org/abs/0808.0773), 2009.
- **The stars.** D. Hoffleit and W. H. Warren Jr., [The Bright Star Catalogue, 5th revised edition](http://ui.adsabs.harvard.edu/abs/1995yCat.5050....0H/abstract), 1991, for where the bright stars are, how bright and how hot. Read from [the file that brettonw made of it](https://github.com/brettonw/YaleBrightStarCatalog) (MIT licence). How our galaxy lies among them: [The Hipparcos and Tycho Catalogues](https://www.cosmos.esa.int/web/hipparcos/catalogues), ESA, 1997.
- **Colours and light.** The light of something hot: M. Planck, [Ueber das Gesetz der Energieverteilung im Normalspectrum](https://doi.org/10.1002/andp.19013090310), 1901. How the eye sees it: C. Wyman, P.-P. Sloan and P. Shirley, [Simple Analytic Approximations to the CIE XYZ Color Matching Functions](https://jcgt.org/published/0002/02/01/paper.pdf), 2013. How bright light spreads in the eye: J. Jimenez, [Next Generation Post Processing in Call of Duty: Advanced Warfare](https://www.iryoku.com/next-generation-post-processing-in-call-of-duty-advanced-warfare/), 2014.
- **Gas that light holds up.** S. Chandrasekhar, [An Introduction to the Study of Stellar Structure](https://archive.org/details/in.ernet.dli.2015.212456), 1939.
- **Why the star's rim is darker than its middle.** A. S. Eddington, [The Internal Constitution of the Stars](https://goobi.tib.eu/viewer/fulltext/828626820/337), 1926.
- **How gas takes up light.** H. A. Kramers, [On the theory of X-ray absorption and of the continuous X-ray spectrum](https://doi.org/10.1080/14786442308565244), 1923.
- **How the camera goes.** F. N. Fritsch and R. E. Carlson, [Monotone Piecewise Cubic Interpolation](https://doi.org/10.1137/0717021), 1980.
- **Chance**, which scatters the made-up stars and makes the noise that the tones are cut from. A. Appleby, [MurmurHash2](https://chromium.googlesource.com/external/smhasher/+/5b8fd3c31a58b87b80605dca7a64fad6cb3f8a0f/MurmurHash2.cpp) (public domain), C. Ericson, [Real-Time Collision Detection](https://realtimecollisiondetection.net/books/rtcd), 2005, and G. Marsaglia, [Xorshift RNGs](https://doi.org/10.18637/jss.v008.i14), 2003.
- **The sound** is made from the same gas as the picture. No recording and nobody else's music is in it.

**Used in the proofs**

- **Where a star is torn.** J. G. Hills, [Possible power source of Seyfert galaxies and QSOs](https://doi.org/10.1038/254295a0), 1975.
- **What comes back, and how it gets less.** M. J. Rees, [Tidal disruption of stars by black holes of 10^6–10^8 solar masses in nearby galaxies](https://doi.org/10.1038/333523a0), 1988, and E. S. Phinney, [Manifestations of a Massive Black Hole in the Galactic Center](https://resolver.caltech.edu/CaltechAUTHORS:20190605-100857897), 1989. That it is not so from the beginning: G. Lodato, A. R. King and J. E. Pringle, [Stellar disruption by a supermassive black hole: is the light curve really proportional to t^(-5/3)?](https://arxiv.org/abs/0810.1288), 2009.
- **The proofs.** [Lean 4](https://github.com/leanprover/lean4) and [Mathlib](https://github.com/leanprover-community/mathlib4), by its community, which the proofs build on and do not contain. Checked again by [lean4lean](https://github.com/digama0/lean4lean) (M. Carneiro), [nanoda](https://github.com/ammkrn/nanoda_lib) (ammkrn), [con-leche](https://github.com/leanprover/con-leche) and [con-ron](https://github.com/leanprover/con-ron) (both from the Lean FRO).

**Only read, with nothing of them in here**

- When a white dwarf that is torn catches fire: S. Rosswog, E. Ramirez-Ruiz and W. R. Hix, [Tidal disruption and ignition of white dwarfs by moderately massive black holes](https://arxiv.org/abs/0808.2143), 2009.
- That claims are kept in a file apart and held to the proofs by Lean's comparator is a way of working seen in [constantterm/gln](https://github.com/constantterm/gln).

## Licences

The proofs are under the MIT licence. The film and this text are under Creative Commons Attribution 4.0 (CC BY 4.0).
