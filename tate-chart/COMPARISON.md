# Comparison of shtukas

This table adapts [the comparison by @willmcginnis](https://github.com/willmcginnis/gln/blob/a1cf72de9039fac6912014d09221532c531a6379/ShtukaNotes/COMPARISON.md#L20-L31) of four entries in GLN. The [related discussion](https://github.com/constantterm/gln/issues/290) asks about independent Frobenius actions. Our first column tests one local example from [Volume I §11](https://converge.fast/research/absolute-shtukas/arithmetic-descent-and-frobenius-time/Absolute-Shtukas-v1.3.pdf#page=34) in the [cyclotomic frame of II §13.3](https://converge.fast/research/absolute-shtukas/arithmetic-geometry-of-time/zenodo-25623195-Absolute-Shtukas-II.pdf#page=42).

| Ingredient | Absolute Shtukas · framed Tate chart | `ShtukasOverIntegers` | `Grand.Sht` | `ShtukaOf` | `ArthurParameters` local pair |
| --- | --- | --- | --- | --- | --- |
| Legs | Partly. No map to a fixed curve. Yes for the untilt marking in [II §16](https://converge.fast/research/absolute-shtukas/arithmetic-geometry-of-time/zenodo-25623195-Absolute-Shtukas-II.pdf#page=48) (read). Lean identifies its integral ideal. | Partly. Ordered, typed positive real positions¹ | Partly. Two embeddings | No | No curve maps shown |
| Vector bundle | Yes on the chart. A free line and its Frobenius pullback (Lean). | Partly. Adelic frame and function | No. A field | Partly. Lattices | Partly. Witt matrices |
| Frobenius isomorphism away from legs | Yes on the chart. The comparison is invertible on an open exactly when the open misses the marked image (Lean). | Partly. Dilation of positions¹ | Partly. Flow and Hecke action | Partly. Scale relation¹ | Partly. Modulo `Tiny J` for `Ambient`, only in extensions for `Carrier` |
| Varies over a base | Yes for marked affine tests. The comparison and evaluation commute with base change (Lean). | No | No | No | Yes over algebras |
| Moduli and cohomology | Partly. An affine scheme for one bounded comparison in fixed frames and a class in additive Zariski $H^0$ (Lean). | No | Partly. Intersection numbers¹ | No | Unexamined |

The four GLN columns summarize the author’s readings. ¹ marks entries with additional Lean calculations in the notes. The last row goes beyond the definition. For Absolute Shtukas, [`cp_table` and the accompanying proofs](README.md) concern the integral Witt chart at each prime. They leave the analytic graph, global descent and higher cohomology outside the calculation.
