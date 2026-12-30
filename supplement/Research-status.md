# Mathematical scope and verification record

**tongxuanzhe · 31 December 2026**

The guiding question was whether the finite-place parameters of a pure geometric system over a number field could be recovered accurately enough to identify its completed function, with all bad factors and the correct Tate multiplicity. The paper isolates two obstructions that persist even before one studies zeros. Passing to a local Euler polynomial can lose whole inertia orbits. Passing from matrices to their traces can lose a Brauer class.

The principal conclusions are the geometric construction in Theorem A, the restricted-coefficient detection theorem B, and the sharp family in Theorem C. They are mathematical proofs submitted for review. Only the components identified below have corresponding Lean checks. The paper makes no assertion of priority or general motivic Riemann hypothesis.

## 1. Reading the proofs

| Question | Where to look | Inputs and conclusion |
| --- | --- | --- |
| How many copies admit matrices over a prescribed number field? | Sections 2–3 | Tame characters, one Jacobi valuation, the local invariants of cyclic algebras and a real sign give the exact criterion. The local prototype can be enlarged by split nodes without changing the obstruction. |
| Can a single Jacobian impose these conditions at several primes? | Section 3 | The reciprocal polynomial with a freely chosen constant term controls all other primes. Two toric-rank-one places permit a monodromy argument for every coefficient prime. The tensor corollary uses the full similitude group. |
| How much information do restricted twists recover? | Sections 4–5 | A coefficient orbit is completed before rotating one summand. The minimal ranks over extensions of the dyadic field follow from residual orbits and two disjoint slope sets. Equality below the thresholds includes local constants. |
| What is needed for a supercuspidal Brauer identity? | Sections 6–7 and Appendix A | The algebraic implication retains the graded crystalline comparison as an explicit hypothesis. Check the height sign, the equivariant finite cutoff, descent on the weight complex, and the realization with automorphisms. None is used in the proofs of A–C. |
| Can the local information be read globally? | Section 8 | Determinant lines detect the maximal deviation of string centres. Positional multiplicities pack a finite list into one extension. A different construction uses two extensions of equal degree to isolate a conjugacy class. |
| What is the remaining analytic obstacle? | Section 9 and Appendix B | The square-root estimate, the continuation of the individual pieces and the comparison with actual factors remain explicit hypotheses. The alternative discrete spectral identity is also an input. The proof distinguishes the spectral phase from its arithmetic calibration. |
| Which calculations have independent checks? | Appendix C and pages L1–L5 | Two Lean modules and two audits are typeset in full. The numerical tests evaluate character sums and count points in distinct ways. Additional records are described below. |

In the original numbering, the most recent local constructions are notes 3259–3262. The tensor and analytic arguments collect 2849, 2850, 2853, 2918, 2920–2921, 3096–3102, 3236 and 3243–3258. References to these internal numbers in code are provenance markers. All arguments used by the paper are stated there or attributed to their external sources. Exploratory drafts, superseded formulations, machine-specific logs and external source trees are excluded.

## 2. Scope of the original global question

For a pure system of weight $w$, use the unitary coordinate $s$ so that the unnormalized coordinate is $s+w/2$. For a finite place $v$ take the actual Frobenius action on the inertia invariants of the monodromy kernel. The desired conductor includes $|d_k|^{\mathrm{rank}}$. If $w$ is even, $m$ is the composition multiplicity of the trivial character after twisting by $w/2$, and in odd weight $m=0$.

A proof for all pure motives would have to work simultaneously over the original number field and at the coefficient characteristic. The following are separate tasks.

1. **Good-place comparison.** The argument with the split endomorphism algebra passes from common determinants over each centre to arbitrary coefficient projectors. Establishing the central determinants, their simultaneous exceptional set and their comparison with linearized crystalline Frobenius needs geometric input. A theorem about an abstract comparison estimate by itself does not identify a specific period matrix with that estimate.
2. **Monodromy at the exceptional places.** Proposition 8.1 is local linear algebra. The continuity hypothesis of Corollary 8.2 concerns the complete finite Euler product for tensor powers. The product over good places alone cannot imply the conclusion.
3. **One finite test for compatibility.** The extension in Theorem 8.3 can be fixed before the second realization is known. It uses an open normal inertia kernel on the first side. The functional equations in Corollary 8.4 are one sufficient way to compare the merged polynomials. Direct equality of those polynomials is sufficient as well. The resulting field of traces can be strictly smaller than every field of definition of a single copy.
4. **Analytic control.** The estimate in Proposition 9.1 is of square-root strength. Applying it to a single ambient representation is useful only when holomorphy for each cleared simple constituent is supplied. Cancellation between poles and zeros would otherwise invalidate the passage to subquotients. Neither input is deduced from the geometric local examples.
5. **Arithmetic normalization.** The putative spectral construction needs a discrete spectrum, the correct multiplicities, the actual conductor scale, and an identification of local factors. The comparison of the two off-centre arguments reads a phase. An additional identity is necessary to identify that phase with Deligne constants. Additivity of a spectral multiset is needed for removing complete Dedekind factors in the absence of a direct splitting.
6. **Underlying definitions.** A formal theorem about a particular package requires a comparison of the package's period rings, Weil actions, epsilon factors, reciprocity conventions and realizations with the arithmetic objects above. Compilation alone cannot supply this identification.

The finite tests of Appendix B can expose missing data in such a comparison. For example, the regular character forces the total multiplicity bounds to be tight. Restrictions from a larger group can still merge local conjugacy classes. The extra cyclic coordinate and all the rotations are used to separate them. Likewise, two adjacent power tests recover the full weight list only with the signed comparison and the majorization assumption in that appendix.

## 3. Formal checks

The [source index](../formal/MODULES.md) covers all 102 local Lean files. The [source notice](Sources.md) specifies the two distinct OAI revisions and the separate GLn interface. The records belong to the following four categories.

### Core files compiled for this edition

Lean 4.34.1 on x86-64 Windows was used with the Mathlib revision in the Lake configuration. The two proof files and their audits were compiled again in a separate directory with one worker, using the existing compiled Mathlib dependencies. Each returned exit code zero. The reports [IndexAx.out](../formal/records/IndexAx.out) and [RotationAx.out](../formal/records/RotationAx.out) matched that run line by line. The audit covers 12 declarations, including a definition and a structure. Only the standard axioms of propositional extensionality, classical choice and quotient soundness occur, sometimes in subsets.

- The determinant computation assumes order invariance, multiplicativity on nonzero elements, and the specified scalar or return valuation. It does not manufacture a valued field or derive the geometric order.
- The rotation computation assumes the two polynomial equalities, the bound on the degrees of the selected factors, unit constants and the rotation-order condition. It proves equality of the selected polynomials.
- The archive also contains independent finite group checks for [ClassFibre](../formal/research/ClassFibre.lean), [ClassMoment](../formal/research/ClassMoment.lean) and [RegularRestriction](../formal/research/RegularRestriction.lean). Their [reports](../formal/records/class-fibre) list only the standard axioms. The original fresh replays returned zero. The short replay files contain the launch message, while the return codes were observed by the invoking process. The checks concern finite groups, sums and character selection.

### Results using actual external proof modules

The [ERH ledger](../formal/records/erh384) contains a source build record for 1,081 OAI modules, 199,784 lines, ending at the formal conjectures module. The [arithmetic strip module](../formal/research/PrimitiveStrip.lean) imports the upstream proof. It obtains the upstream Riemann hypothesis statement, the primitive Dirichlet case and the reduction to all positive levels, a shift, and results for the particular Dedekind, Hecke and Artin definitions in that library. The 12 entries in the [assembly audit](../formal/records/erh384/StripAssemblyAudit1.out) and 8 in the [arithmetic audit](../formal/records/erh384/PrimAx1.out) use only the three standard axioms or subsets. The two local modules also passed fresh replay in the recorded environment. These applications depend on the upstream theorem. They are not independent proofs of the upstream results.

Here is the classical meaning of the Dirichlet reduction. A character of positive modulus with primitive inducing character $\chi_0$ has an Euler product differing by finitely many factors $1-\chi_0(p)p^{-z}$. In the open strip each has nonzero value because $|\chi_0(p)p^{-z}|<1$. Put $z=s-w/2+it$. A zero with $w/2<\Re s<w/2+1$ must therefore satisfy $\Re s=(w+1)/2$ if the primitive result holds. The Artin result used by the archive does not rule out poles on the central line. The mixed result has further hypotheses on the remaining factors.

The [Frobenius ledger](../formal/records/sensor382) contains 392 OAI modules, 121,667 lines. Of those, 147 reused matching local artifacts from an earlier build. The graph is the dependency closure of the 36 direct imports in [FrobeniusInputs](../formal/research/FrobeniusInputs.lean). The two assembly declarations and the [single-cover adaptation](../formal/research/SingleCover.lean) compiled in their recorded environment. The additional independent fresh replay of this assembly was stopped before completion. Its success is not claimed. The application to a specific geometric realization would still require the mathematical hypotheses on levels and comparison data.

The two ledgers record hashes, direct dependency order and build results. The local checks against the original source and binary trees were performed in the research environment. The release verifier checks the ledger itself without those trees. Recompilation on another system can change binary digests.

### Conditional modules using the GLn interface

The files imported from the GLn environment need special care. For the [phase audit](../formal/records/phase-point/PhaseAudit1.out) the elementary evaluations and restriction to the right half-plane reached only the standard axioms. The statement package contained placeholders. In particular, the dependency closure of the calibration reached 72 declarations directly using `sorryAx`, extraction reached 78, and the library application reached 83. These counts belong to the local interface. They imply no defect count for a separate upstream proof implementation. No end-to-end independent replay of that full proof environment is asserted here. The same distinction matters when reading conditional automation in the other GLn modules.

### Additional research modules

The remaining modules are retained as exact source material. Many formalize implications from named hypotheses, bounds on finite sums, or algebraic reductions. The source index records imports and entry points. Inclusion in the archive is not a claim that the entire research directory can be built as one project or that every declaration has received an independent audit. There is no combined build target spanning incompatible upstream revisions.

## 4. A correction retained for future work

A previous long-interval argument omitted a length factor. In its original notation, the normalized excess over a cell of mass $\lambda_z$ contains

$$
(1-\lambda_z)\,H\int_z e^{-t}b_z(t)\,dt.
$$

The factor $H$ remains after division by the total height. When every cell has mass at most one half, summing yields a lower bound of $H/2$ times the total weighted integral. The former long-interval error estimate cannot follow. The derived long-prime estimate and the claimed individual zero multiplicity bound were withdrawn in note 2681. They are not used in the preprint. Local fixed-length estimates alone do not repair that step.

The natural point to resume the project is the explicit hypotheses in Sections 6–9. The finite algebraic arguments can be checked independently of those inputs.
