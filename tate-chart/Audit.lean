import ChartTest
import Lean.Util.CollectAxioms

/-! Check the axiom dependencies of each declaration in the chart modules. -/
open Lean
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for mod in #[`Comparison, `Tate, `Legs, `Primitive, `Kernel, `Tilt, `LineBundle,
               `SchemeChange, `OneChart, `Marking, `Geometric, `Framed, `Moduli,
               `Observable, `PadicTest, `ThetaChange, `ChartTest] do
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    let cs := env.header.moduleData[idx.toNat]!.constNames
    if cs.isEmpty then throwError "empty module {mod}"
    for name in cs do
      let some ci := env.find? name | throwError "missing constant {name}"
      if ci.isUnsafe then throwError "unsafe declaration {name}"
      for ax in ← Lean.collectAxioms name do
        unless allowed.contains ax do throwError "forbidden dependency {name} on {ax}"
    IO.println s!"Audited {mod} ({cs.size} declarations)"

open Absolute.Verified

#check Tate.spatial_commutes
#check Tate.rankOne
#check Tate.chart_change
#check Tate.independent_of_roots
#check Tate.no_scheme_projection
#check Tate.cp_complete
#check Tate.cp_nonunit
#check Tate.theta_natural
#check Tate.shifted_natural
#check Tate.marking_square
#check Tate.kernel_change
#check Framed.represents
#check Framed.natural
#check Framed.over_base
#check Framed.hZero
#check Framed.same_tate
#check Tate.marked_values
#print Tate.ChartStatement
#check Tate.cp_table
#print axioms Tate.cp_table
#print axioms Tate.kernel_change
#print axioms Tate.marking_square
#print axioms Tate.chart_change
#print axioms Tate.independent_of_roots
#print axioms Framed.natural
#print axioms Framed.over_base
#print axioms Framed.same_tate
