import MotivicRHFromGLn
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-! Report the direct dependencies on sorryAx reachable from each tested declaration.
This check runs against the isolated statement package. -/
set_option maxHeartbeats 50000000
open Lean Elab Command

namespace MotivicAudit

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

run_cmd do
  for c in [``MotivicXi.extract, ``MotivicExtract.normalize,
            ``MotivicExtract.from_projectors, ``MotivicExtract.from_motive_result,
            ``MotivicExtract.from_pure, ``MotivicExtract.from_twist] do
    audit c

end MotivicAudit
