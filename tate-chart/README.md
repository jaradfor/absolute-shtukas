# The Tate line on an integral Witt chart

[Volume I §11](https://converge.fast/research/absolute-shtukas/arithmetic-descent-and-frobenius-time/Absolute-Shtukas-v1.3.pdf#page=34) takes the comparison of the Tate line to be the inclusion of its divisor ideal, with companion 1 in ideal coordinates. [Volume II §13.3](https://converge.fast/research/absolute-shtukas/arithmetic-geometry-of-time/zenodo-25623195-Absolute-Shtukas-II.pdf#page=42) spells out the multiplier in the cyclotomic frame. Does this multiplier cut out the given marking? On the integral affine chart the answer is yes.

## Statement

```lean
Absolute.Verified.Tate.cp_table (p : ℕ) [Fact p.Prime] :
  Absolute.Verified.Tate.ChartStatement p 𝓞_ℂ_[p]
```

[ChartTest.lean](ChartTest.lean) gives the full statement. Fix any prime $p$, including 2. Put $O=\mathcal O_{\mathbb C_p}$, $T=\varprojlim_{x\mapsto x^p} O/p$ and $A=W_p(T)$. Let $F$ be Witt Frobenius and $\theta:A\to O$ Fontaine’s map.

The proof constructs a compatible sequence $z_{n+1}^p=z_n$ starting with a primitive $p$-th root of unity. Its reduction gives $t\in T$, the parameter $\epsilon^{1/p}$ of the manuscript. Write $[t]$ for the Teichmüller lift. For every $i\geq 0$ the calculation gives

$$
d=\sum_{j=0}^{p-1}[t]^j,\qquad
d_i=F^i(d),\qquad (d_i)=\ker(\theta\circ F^{-i}).
$$

In particular $A/(d)\simeq O$ by the prescribed evaluation. The ideal is independent of the choice of roots. On $\operatorname{Spec} A$, the comparison from the Frobenius pullback of the free line has coefficient $d_i$. Its restriction to an open is an isomorphism exactly when the open misses the image of $\operatorname{Spec} O$ under the corresponding closed immersion. These are translates of one marking.

## Where to check each claim

Names are relative to `Absolute.Verified`. Matching the written construction to its formulas is a reading of the manuscripts. The proofs below start with those formulas.

| Claim | Lean sources and declarations |
|---|---|
| Fixed frames and maps | [Comparison](Comparison.lean) defines `Absolute.Manuscripts.I.BoundedComparison`. [Tate](Tate.lean) gives `Tate.pair` with forward coefficient $d$ and companion 1. [Observable](Observable.lean) proves `Framed.same_tate` for the corresponding framed point. |
| Concrete test | [PadicTest](PadicTest.lean) proves `Tate.cp_complete` and `Tate.cp_nonunit`. [Geometric](Geometric.lean) supplies `Tate.compatible_roots` and `Tate.modp_surjective`. |
| Marking | [Kernel](Kernel.lean), [Tilt](Tilt.lean) and [Marking](Marking.lean) prove the kernel and quotient statements. [Geometric](Geometric.lean) proves `Tate.independent_of_roots`. |
| Bundle and open locus | [LineBundle](LineBundle.lean) defines `Geometry.frame` and `Geometry.comparison`. [ChartTest](ChartTest.lean) gives `Tate.rankOne`. [Geometric](Geometric.lean) proves `Tate.exact_open` and `Tate.geometric_leg`. |
| Base change | [SchemeChange](SchemeChange.lean) and [OneChart](OneChart.lean) prove compatibility in the chosen frames. [ThetaChange](ThetaChange.lean) proves `Tate.shifted_natural` for maps of $p$-adically complete commutative rings where $p$ is a nonunit. [ChartTest](ChartTest.lean) gives `Tate.marking_square`. Equality of extended kernel ideals in `Tate.kernel_change` uses characteristic-zero valuation domains and a compatible root sequence in the source. |
| Moduli and degree zero | [Framed](Framed.lean) gives `Framed.represents` and `Framed.natural` for one pair of maps with fixed rank, bounds, frames and divisor equation. [Moduli](Moduli.lean) computes the additive group $H^0$ of the structure sheaf. For rank one and bounds $(0,1)$, `Tate.marked_values` evaluates the forward coefficient after the marking to 0 at the Tate point and 1 at the unit point. |

## Scope of the legs test

[Scholze and Weinstein, Definition 11.1.1](https://www.math.uni-bonn.de/people/scholze/Berkeley.pdf#page=100) uses maps to a fixed curve. [Definition 11.4.1](https://www.math.uni-bonn.de/people/scholze/Berkeley.pdf#page=106) uses maps to $\mathrm{Spd}\,\mathbb Z_p$. [Proposition 11.3.1](https://www.math.uni-bonn.de/people/scholze/Berkeley.pdf#page=104) relates these to untilts and sections on diamonds. [Volume II §16](https://converge.fast/research/absolute-shtukas/arithmetic-geometry-of-time/zenodo-25623195-Absolute-Shtukas-II.pdf#page=48) specifies this latter marking and its graph. Its [mixed-characteristic example](https://converge.fast/research/absolute-shtukas/arithmetic-geometry-of-time/zenodo-25623195-Absolute-Shtukas-II.pdf#page=49) uses the same free line and multiplier.

The Lean calculation gives the integral ideal and affine closed immersion. It supplies no map to a fixed curve. The analytic graph, descent over arbitrary perfectoid tests, the global construction over $\operatorname{Spec}\mathbb Z$, unframed moduli and higher cohomology remain outside the theorem. The auxiliary result `Tate.no_scheme_projection` only rules out scheme maps **from** this Witt chart to an affine characteristic-$p$ base.

## Replay

Use Lean 4.36.0, Python 3.10 or newer and Git. With Elan installed, run these commands from this directory.

```sh
lake exe cache get
LEAN_BIN="$(lean --print-prefix)/bin/lean" python3 -B check.py
```

The Lake manifest pins mathlib to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. To reuse a populated Lake packages directory with these revisions, set `MATHLIB_PACKAGES` to its absolute path and run only the second command.

[check.py](check.py) compiles the sources in a fresh temporary directory, one job at a time, with implicit variable creation disabled and warnings treated as errors. It runs [Audit.lean](Audit.lean) and replays all 17 mathematical modules with `leanchecker`. The audit checks each declaration against the allowed axioms `propext`, `Classical.choice` and `Quot.sound`. The theorem `cp_table` uses only those three.
