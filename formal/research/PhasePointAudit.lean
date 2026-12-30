import PhasePoint
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-! Report the direct dependencies on sorryAx reachable from each tested declaration.
This check runs against the isolated statement package. -/
set_option maxHeartbeats 50000000
open Lean Elab Command

namespace PhasePointAudit

def audit (start : Name) : CommandElabM Unit := do
  let env := (← getEnv).setExporting false
  let axs ← collectAxioms start
  logInfo m!"{start} uses {axs}"
  if !(axs.contains ``sorryAx) then return
  let mut seen : NameSet := ({} : NameSet).insert start
  let mut todo := #[(start, [start])]
  let mut index := 0
  let mut count := 0
  while index < todo.size do
    let (n, path) := todo[index]!
    index := index + 1
    let some info := env.find? n | continue
    let deps := info.getUsedConstantsAsSet
    if deps.contains ``sorryAx then
      count := count + 1
      if count ≤ 3 then
        let line := String.intercalate " -> " (path.reverse.map toString)
        logInfo m!"path {line}"
      else
        logInfo m!"direct {n}"
    for d in deps do
      if d != ``sorryAx && !seen.contains d then
        seen := seen.insert d
        if (← collectAxioms d).contains ``sorryAx then
          todo := todo.push (d, d :: path)
  logInfo m!"{start}: {count} immediate users of sorryAx in dependency closure"

open PhasePoint MainClauses.ArithmeticGeometry

theorem library_application : LocalConstantsAreDeligne ∧ AllCalibrations :=
  PhasePoint.extract Results.purity_and_riemann_hypothesis.2.2.2.1.1

run_cmd do
  for c in [``PhasePoint.point, ``OnRight, ``Agrees, ``Calibration, ``restrict_right,
            ``one_value, ``calibrations, ``PhasePoint.extract, ``AllCalibrations,
            ``library_application] do
    audit c

end PhasePointAudit
