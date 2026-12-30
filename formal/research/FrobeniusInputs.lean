/-
The imports and dependencies are from openai/math, commit
d8a83e95f2784780115951f4e26343f0de305676, under Apache-2.0.
Assembly order reconstructed from PadicLogarithms/Theorems and
Proofs/GeometricPeriodFields. No challenge or solution entry file is imported.
-/
import OAI.NumberTheory.Transcendence.Arith.Geometry.Transference
import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Crossing
import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Kirsz
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostSimulate
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchFinish
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorTree
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskPanel
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskRouting
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorConstruction
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarStep
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorNumeric
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorMeso
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBOutput
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Final
import OAI.NumberTheory.Transcendence.Tensor.Tropical.Crossing
import OAI.NumberTheory.Transcendence.Tensor.Robust.Final
import OAI.NumberTheory.Transcendence.Tensor.Dual.Multiplicity
import OAI.NumberTheory.Transcendence.Tensor.Sensor.Core
import OAI.NumberTheory.Transcendence.Tensor.Sensor.Transfer
import OAI.NumberTheory.Transcendence.Tensor.Sensor.Principle
import OAI.NumberTheory.Transcendence.Compiler.Core.Pack
import OAI.NumberTheory.Transcendence.Compiler.Slots.Proof
import OAI.NumberTheory.Transcendence.Curves.Localization.Carrier
import OAI.NumberTheory.Transcendence.MumfordTate.L.Stage
import OAI.NumberTheory.Transcendence.Curves.Taylor.SpectralProof
import OAI.NumberTheory.Transcendence.MumfordTate.L.WholeProof
import OAI.NumberTheory.Transcendence.MumfordTate.L.Split
import OAI.NumberTheory.Transcendence.Curves.Localization.Packet
import OAI.NumberTheory.Transcendence.Curves.Localization.Trace
import OAI.NumberTheory.Transcendence.MumfordTate.L.JetProof
import OAI.NumberTheory.Transcendence.Compiler.Recipe.Proof
import OAI.NumberTheory.Transcendence.MumfordTate.L.SlotProof
import OAI.NumberTheory.Transcendence.MumfordTate.L.StretchProof
import OAI.NumberTheory.Transcendence.MumfordTate.F.Simulation
import OAI.NumberTheory.Transcendence.MumfordTate.F.SensorProof

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace OAI.NumberTheory.Transcendence
open MumfordTate

theorem localSensorInputs :
    Compiler.Slots.PackingPrinciple ∧ L.ComplexityTheorem ∧
    L.BlockTheorem ∧ L.SlotTheorem ∧ F.Stretch := by
  let h0 := @Arith.TransferLaws.assemblyStep
  let h1 := @Tensor.WireGeometry.PriceGeometry.assemblyStep
  let h2 := @Tensor.WireGeometry.MetricResults.assemblyStep
  let h3 := @Tensor.Diagonal.Host.assemblyStep
  let h4 := @Tensor.Diagonal.CrossingImpliesPatch.assemblyStep
  let h5 := @Tensor.Diagonal.HasNames.assemblyStep
  let h6 := @Tensor.Diagonal.HasPanelCert.assemblyStep h5
  let h7 := @Tensor.Diagonal.HasOpenLift.assemblyStep
  let h8 := @Tensor.Diagonal.SparseGenus.assemblyStep
  let h9 := @Tensor.Diagonal.HasSeparator.assemblyStep
  let h10 := @Tensor.Diagonal.PatchImpliesCompression.assemblyStep h6 h7 h8 h9
  let h11 := @Tensor.Diagonal.Graded.Numeric.assemblyStep
  let h12 := @Tensor.Diagonal.HasMeso.assemblyStep h11
  let h13 := @Tensor.Diagonal.CompressionImpliesPhaseA.assemblyStep h8 h12
  let h14 := @Tensor.Diagonal.Recut.assemblyStep
  let h15 := @Tensor.Diagonal.NoCrossing.assemblyStep h3 h4 h10 h13 h14
  let h16 := @Tensor.Tropical.assemblyStepBlock h1 h2 h15
  let h17 := @Tensor.RobustPrice.assemblyStep h16
  let h18 := @Tensor.Dual.LaurentMultiplicity.assemblyStep h0 h17
  let h19 := @Tensor.Sensor.SensorCore.assemblyStep h18
  let h20 := @Tensor.Sensor.SensorStrong.assemblyStep h19
  let h21 := @Tensor.Sensor.SensorPrinciple.assemblyStep h20
  let h22 := @Compiler.Principle.assemblyStep h21
  let h23 := @Compiler.Slots.PackingPrinciple.assemblyStep h22
  let h24 := @Curves.Kernel.CarrierClaim.assemblyStep
  let h25 := @MumfordTate.L.ComplexityTheorem.assemblyStep h24
  let h26 := @Curves.Cover.SpectralKit.assemblyStep
  let h27 := @MumfordTate.L.MatricesTheorem.assemblyStep
  let h28 := @MumfordTate.L.WholeTheorem.assemblyStep h26 h27
  let h29 := @MumfordTate.L.BlockTheorem.assemblyStep h28 h27
  let h30 := @Curves.Kernel.KernelClaim.assemblyStep h24
  let h31 := @Curves.Kernel.ModerateClaim.assemblyStep
  let h32 := @MumfordTate.L.JetTheorem.assemblyStep h24 h30 h31
  let h33 := @Compiler.HasRecipes.assemblyStep
  let h34 := @MumfordTate.L.SlotTheorem.assemblyStep h32 h24 h33
  let h35 := @MumfordTate.L.Stretch.assemblyStep
  let h36 := @MumfordTate.F.Stretch.assemblyStep h27 h35
  exact ⟨h23, h25, h29, h34, h36⟩

theorem checkedOriginalSensor : F.Sensor := by
  obtain ⟨a, b, c, d, e⟩ := localSensorInputs
  exact @F.Sensor.assemblyStep a b c d e

#print axioms localSensorInputs
#print axioms checkedOriginalSensor
end OAI.NumberTheory.Transcendence
