# Sources and attribution

The preprint is signed **tongxuanzhe**. Research, drafting, code production and verification used AI assistance. The accompanying texts report work in progress. No affiliation, journal acceptance, priority claim or endorsement by the cited projects is implied.

## External Lean material

- [`FrobeniusInputs.lean`](../formal/research/FrobeniusInputs.lean) assembles a finite set of imports and adapts the comparison from the [upstream proof](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Transcendence/MumfordTate/F/SensorProof.lean).
- [`SingleCover.lean`](../formal/research/SingleCover.lean) adapts that proof to require a single cover at a chosen scale. Each file identifies the source and modification in the file itself. Both draw on [openai/math](https://github.com/openai/math) at revision `d8a83e95f2784780115951f4e26343f0de305676`. The [upstream Apache License 2.0](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE) is reproduced in [Apache-2.0.txt](Apache-2.0.txt) for that material.
- [`PrimitiveStrip.lean`](../formal/research/PrimitiveStrip.lean) imports the [upstream theorem file](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean) at a different revision, `0a7d702ba75db81ba09de7600adeefcd637588c1`.
- Some research modules use [constantterm/gln](https://github.com/constantterm/gln/tree/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474). A [statement interface](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Challenge.lean) and the [results file](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Results/Main.lean) play different roles. The local audit of one cannot certify the other.
- The core calculations use [Lean](https://github.com/leanprover/lean4) and [Mathlib](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612). The external source trees, binary caches and proof objects are not redistributed. The included records contain module names, dependency edges, digests and local verification output.

The third-party license above applies to the identified upstream material. This release does not assign a blanket license to the paper or the original project files.
