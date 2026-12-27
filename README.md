# Absolute Shtukas over Spec ℤ

**Jarad Forristal · Research preprints · Volumes I–VI**

Can one continuous motion recover a different arithmetic operation at every prime? In characteristic 2, Frobenius squares. In characteristic 3, it cubes. These six preprints propose a geometry in which the same flow returns by Frobenius at each prime *p* after exactly log *p* units of time.

[Read Volume VI][vi-short] · [Explore the series][series] · [Read the six-page overview][v-short] · [Check the proof status][proofs]

## Volume VI · The Intrinsic & The Great Crested Shtuka

Two genus-two curves over 𝔽₁₇ have the same zeta function and isomorphic Jacobian groups over every finite extension. Why can we still tell them apart? We can match the restriction maps or the norm maps separately, but no single choice matches both. Of sixteen pointed double covers on each curve, **eight on the first and none on the second** have nonzero trace cube. [Read the §24.5 results.][vi-trace]

The volume constructs the Great Crested Shtuka using two ordered integral frames and specialization at the real place. **Theorem C** gives a test for effective descent in the stationary mixed category. For finite étale covers under the hypotheses of §24.3, wild inertia must fix a sheet at each geometric boundary point. This condition also suffices. The sheet can vary from point to point.

The comparison in arbitrary dimension uses the external resolution theorem in Chapter 13. Recovering the entire system from one absolutely 1-étale space and ring line remains open. [See the results and hypotheses.][vi-short]

## Absolute shtukas and integral Frobenius

Multiplication by 1 and multiplication by *p* both become invertible when you allow division by *p*. Reduce modulo *p* and the first map preserves a line while the second sends every point to zero. Can the geometry of an absolute shtuka recover that distinction?

To the author’s knowledge, Volume I is the first proposal to combine integral attachments at every prime, a relative perfectoid period suspension and a comparison of fixed-rank bundles across two geometries of time. [Read the construction.][i-pdf]

Volume II takes two routes to the answer. The first moves sections through one return. The second computes the map using ordered Witt divisors. On the common effective systems of §37, the two calculations agree in the original integral lattices. [Compare them side by side.][comparison]

## Motivic spectra and Scholze’s Conjecture 13.7

- **How far can the construction reach?** Theorem A proposes a strong symmetric monoidal realization of all motivic spectra over Spec ℤ[1/N] in homological variance. The enlarged coefficients depend on the motivic source. [Read Theorem A.][theorem-a]
- **Can multiplication and distance recover addition?** Theorem B proposes a counterexample to Peter Scholze’s Conjecture 13.7. For each prime, the paper describes a family of marked ultrametric monoids satisfying the six conditions in Lecture XIII that admits no compatible addition even locally. The argument depends on the paper’s disk and moduli conventions. [Inspect the hypotheses.][theorem-b]

## Read and cite the six volumes

The ZIPs for Volumes I–V include TeX sources, verification code and replay instructions.

| Volume | Preprint | Reading guide and manuscript | Sources | Citation |
| --- | --- | --- | --- | --- |
| I | [Absolute Shtukas over Spec ℤ][i] | [Referee guide][i-short] · [Full PDF][i-pdf] | [ZIP][i-zip] | [Collection DOI][i-doi] |
| II | [The Arithmetic Geometry of Time][ii] | [Short paper][ii-short] · [Full PDF][ii-pdf] | [ZIP][ii-zip] | [DOI][ii-doi] |
| III | [The Integral Geometry of Motives][iii] | [Short paper][iii-short] · [Full PDF][iii-pdf] | [ZIP][iii-zip] | [DOI][iii-doi] |
| IV | [The Arithmetic of Bad Reduction][iv] | [Short paper][iv-short] · [Full PDF][iv-pdf] | [ZIP][iv-zip] | [DOI][iv-doi] |
| V | [The Geometry Beneath Arithmetic][v] | [Short paper][v-short] · [Full PDF][v-pdf] | [ZIP][v-zip] | [Standalone v1.0][v] |
| VI | [The Intrinsic & The Great Crested Shtuka][vi-short] | [Results][vi-short] · [Trace powers][vi-trace] | — | [v1.0](CITATION.cff) |

When citing a specific result, include the volume, version and theorem or section number. Volume I’s DOI identifies collection v1.3. Its lead manuscript is *Arithmetic descent and Frobenius time*. The [citation file](CITATION.cff) lists all six works.

## Four calculations to try

| Question | Result | Where to check |
| --- | --- | --- |
| Every step passes its local test. How often does rank stay constant around a cycle? | In the weighted rank-2 and rank-3 model with 2*q* stops over a field of size *q*, the share tends to **1/e ≈ 36.79%**. Each class receives inverse-automorphism weight. | [Run the rank experiment][rank] |
| Can two elliptic curves at 3 agree in radius and first matching time yet require different powers to clear denominators? | A sign change breaks a cancellation. The least powers of a uniformizer are **24 and 33**. | [Trace the nine-power difference][powers] |
| How much can change when an elliptic curve is lifted over the dual numbers? | Both lifts have 25 points. On one, multiplication by five kills **25** points. On the other, it kills **5**. | [Compare the two equations][torsion] |
| Can every finite field miss a difference between two rings of integers? | The two rings have equal map counts into every finite field. Into ℤ/97²ℤ they have **32 and 0** maps. | [See the second digit at work][fields] |

The rank experiment uses an auxiliary cyclic permutation. Frobenius automatically preserves rank on the formal scheme inputs of Volume I.

## Verify the downloads

[SHA256SUMS](SHA256SUMS) lists the 15 downloads for Volumes I–V. Run the following command from a checkout with Python 3 and curl. It streams Volumes I–V from converge.fast.

```sh
python3 verify.py
```

## Reproduce a calculation

Download the [Volume V source ZIP][v-zip] and extract it. From its root, run the surface test with Python 3.10 or later. It uses the standard library.

```sh
python3 -B checks/finite/surfaces.py
```

The program compares conductors 26 and 52 with labels 1 and 5. Through 4,096, all 2,738 tests with at most three prime factors counted with multiplicity agree. Allow four factors and **24 = 2 × 2 × 2 × 3** separates the pair. Chapter 39 gives the argument beyond this finite range. [Try the same example in the browser.][surface]

## What Lean verifies

For Volumes I–V, each source archive includes a `CHECKS.md` with the toolchain, assumptions and replay steps for that volume. The reported checks include the following.

- **Volume I** checks algebraic steps such as projector lifting and splitting images and kernels.
- **Volume II** reports that all 81 modules in the framed proof passed Lean kernel replay. The axiom audit covered 1,500 declarations including generated auxiliaries. The proofs cover Gauss descent on the stated systems and strict shrinking on the static, globally framed first wall.
- **Volume III** derives the two 5-torsion counts from hypotheses on the groups and comparison maps.
- **Volume IV** supplies 75 named theorems in 12 Mathlib modules. Separate numerical programs check the permutation examples and local distinction.
- **Volume V** checks that the stated finite comparison data rule out a cover. The manuscript supplies the geometric family and the comparison with those data.

For Volume VI, see the [scope and verification notes][vi-checks]. The arithmetic results of §24.5 stand separately from the categorical comparisons, which require the additional hypotheses of Proposition 8.

The central geometric arguments are written proofs awaiting independent human review. OpenAI ChatGPT agents assisted extensively with conjectures, proofs, writing, code and review. For a specific claim, the [verification notes][proofs] describe where the formal proofs end and the geometric arguments begin.

[series]: https://converge.fast/research/absolute-shtukas/
[proofs]: https://converge.fast/research/absolute-shtukas/#proofs
[comparison]: https://converge.fast/research/absolute-shtukas/arithmetic-geometry-of-time/Results.pdf#page=2
[theorem-a]: https://converge.fast/research/absolute-shtukas/geometry-beneath-arithmetic/Absolute-Shtukas-V.pdf#page=2
[theorem-b]: https://converge.fast/research/absolute-shtukas/geometry-beneath-arithmetic/Absolute-Shtukas-V.pdf#page=7
[i]: https://converge.fast/research/absolute-shtukas/arithmetic-descent-and-frobenius-time/
[i-short]: https://converge.fast/research/absolute-shtukas/arithmetic-descent-and-frobenius-time/Results.pdf
[i-pdf]: https://converge.fast/research/absolute-shtukas/arithmetic-descent-and-frobenius-time/Absolute-Shtukas-I.pdf
[i-zip]: https://converge.fast/research/absolute-shtukas/arithmetic-descent-and-frobenius-time/Absolute-Shtukas-v1.3.zip
[i-doi]: https://doi.org/10.5281/zenodo.25602383
[ii]: https://converge.fast/research/absolute-shtukas/arithmetic-geometry-of-time/
[ii-short]: https://converge.fast/research/absolute-shtukas/arithmetic-geometry-of-time/Results.pdf
[ii-pdf]: https://converge.fast/research/absolute-shtukas/arithmetic-geometry-of-time/Absolute-Shtukas-II.pdf
[ii-zip]: https://converge.fast/research/absolute-shtukas/arithmetic-geometry-of-time/Absolute-Shtukas-II-v1.0.zip
[ii-doi]: https://doi.org/10.5281/zenodo.25623195
[iii]: https://converge.fast/research/absolute-shtukas/integral-geometry-of-motives/
[iii-short]: https://converge.fast/research/absolute-shtukas/integral-geometry-of-motives/Results.pdf
[iii-pdf]: https://converge.fast/research/absolute-shtukas/integral-geometry-of-motives/Absolute-Shtukas-III.pdf
[iii-zip]: https://converge.fast/research/absolute-shtukas/integral-geometry-of-motives/Absolute-Shtukas-III-v1.0.zip
[iii-doi]: https://doi.org/10.5281/zenodo.25625382
[iv]: https://converge.fast/research/absolute-shtukas/arithmetic-of-bad-reduction/
[iv-short]: https://converge.fast/research/absolute-shtukas/arithmetic-of-bad-reduction/Results.pdf
[iv-pdf]: https://converge.fast/research/absolute-shtukas/arithmetic-of-bad-reduction/Absolute-Shtukas-IV.pdf
[iv-zip]: https://converge.fast/research/absolute-shtukas/arithmetic-of-bad-reduction/Absolute-Shtukas-IV-v1.0.zip
[iv-doi]: https://doi.org/10.5281/zenodo.25625385
[v]: https://converge.fast/research/absolute-shtukas/geometry-beneath-arithmetic/
[v-short]: https://converge.fast/research/absolute-shtukas/geometry-beneath-arithmetic/Results.pdf
[v-pdf]: https://converge.fast/research/absolute-shtukas/geometry-beneath-arithmetic/Absolute-Shtukas-V.pdf
[v-zip]: https://converge.fast/research/absolute-shtukas/geometry-beneath-arithmetic/Absolute-Shtukas-V-v1.0.zip
[rank]: https://converge.fast/research/absolute-shtukas/v1.1/rank-lab/#count
[powers]: https://converge.fast/research/absolute-shtukas/arithmetic-geometry-of-time/Results.pdf#page=3
[torsion]: https://converge.fast/research/absolute-shtukas/integral-geometry-of-motives/Results.pdf#page=3
[fields]: https://converge.fast/research/absolute-shtukas/arithmetic-of-bad-reduction/Results.pdf#page=4
[surface]: https://converge.fast/research/absolute-shtukas/geometry-beneath-arithmetic/#surface-test

[vi-short]: volume-vi/README.md
[vi-trace]: volume-vi/README.md#trace-powers-and-finite-jacobians
[vi-checks]: volume-vi/README.md#scope-and-verification
