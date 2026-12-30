# Lean source index

There are 102 Lean source files with 8,952 lines in this distribution, including audit scripts. The entries below are grouped by subject. Each module name opens its source. The last column is a navigation aid listing selected declarations. It does not certify that a file or its imports have been checked.

The environment column records the transitive import family. **Base** uses the Lean and Mathlib environment. **ERH** and **Frobenius** refer to different revisions of the upstream OAI libraries. **Interface** imports the external statement package and **Results** also requires the implementation. See [external material](../supplement/Sources.md) and [verification scope](../supplement/Research-status.md).

## Core proof and audit files

| Module | Lines | Environment | Selected declarations or checks |
| --- | ---: | --- | --- |
| [LocalIndex](LocalIndex.lean) | 99 | Base | `valuation_one`, `remove_gcd`, `restriction` |
| [LocalIndexAudit](LocalIndexAudit.lean) | 10 | Base | `LocalIndex.remove_gcd`, `LocalIndex.restriction` |
| [TwistSeparation](TwistSeparation.lean) | 82 | Base | `first_product`, `rotation_unique`, `two_probes` |
| [TwistSeparationAudit](TwistSeparationAudit.lean) | 6 | Base | `TwistSeparation.rotation_unique`, `TwistSeparation.two_probes` |

## Inertia, class separation and restriction

| Module | Lines | Environment | Selected declarations or checks |
| --- | ---: | --- | --- |
| [ClassFibre](research/ClassFibre.lean) | 169 | Base | `cyclic_order`, `cyclic_order_full`, `selector` |
| [ClassFibreAudit](research/ClassFibreAudit.lean) | 16 | Base | `ClassFibre.cyclic_order_full`, `ClassFibre.selector` |
| [ClassMoment](research/ClassMoment.lean) | 58 | Base | `fibre_zero`, `moment_zero`, `separate` |
| [ClassMomentAudit](research/ClassMomentAudit.lean) | 5 | Base | `ClassMoment.moment_zero`, `ClassMoment.separate` |
| [RegularRestriction](research/RegularRestriction.lean) | 67 | Base | `total`, `weighted_tight`, `saturation` |
| [RegularRestrictionAudit](research/RegularRestrictionAudit.lean) | 7 | Base | `RegularRestriction.weighted_tight`, `RegularRestriction.saturation` |

## Pure strings, extensions and local Euler data

| Module | Lines | Environment | Selected declarations or checks |
| --- | ---: | --- | --- |
| [EulerSpectra](research/EulerSpectra.lean) | 74 | Base | `line_at`, `euler_at`, `euler_injective` |
| [LocalSpectra](research/LocalSpectra.lean) | 73 | Base | `entry`, `packed`, `recover_local_spectra` |
| [LocalTable](research/LocalTable.lean) | 82 | Base | `large_filler`, `index_of_ne`, `read_table` |
| [PowerSpectra](research/PowerSpectra.lean) | 62 | Base | `next_of_pow`, `mismatch_neighbours`, `power_spectra` |
| [PowerSupport](research/PowerSupport.lean) | 69 | Base | `Neighbours`, `neighbours_filter`, `support_lower_bound` |
| [PureCriterion](research/PureCriterion.lean) | 91 | Base | `WeilData`, `obtain_triple`, `split_pure` |
| [PureEquivariance](research/PureEquivariance.lean) | 56 | Base | `balanced`, `fixed`, `simultaneous` |
| [PureExtension](research/PureExtension.lean) | 71 | Base | `shear_commute`, `Covariant`, `split` |
| [PureHom](research/PureHom.lean) | 99 | Base | `conj`, `conj_apply`, `scale_gap` |
| [PureLowering](research/PureLowering.lean) | 105 | Base | `den_ne`, `solve_tail`, `right_inverse` |
| [PureRaising](research/PureRaising.lean) | 70 | Base | `no_positive_kernel`, `unique_up`, `force_up` |
| [PureSpectrum](research/PureSpectrum.lean) | 73 | Base | `ChainData.covariant`, `gap_grade`, `split_spectral` |
| [PureStrings](research/PureStrings.lean) | 117 | Base | `up_nil`, `as_maps`, `triple` |
| [PureWeil](research/PureWeil.lean) | 63 | Base | `wlog_shift`, `split_weil`, `gap_two_obstruction` |
| [RootsAudit](research/RootsAudit.lean) | 15 | Base | `RootTables.sep_of_polynomial`, `RootTables.recover_of_polynomial` |
| [RootTables](research/RootTables.lean) | 162 | Base | `small_field`, `sep_of_polynomial`, `recover_of_polynomial` |
| [SeparateCoeffs](research/SeparateCoeffs.lean) | 87 | Base | `cancel_coeff`, `prod_coeff_zero`, `distinguish` |

## Trace comparison and coefficient orbits

| Module | Lines | Environment | Selected declarations or checks |
| --- | ---: | --- | --- |
| [FrobeniusInputs](research/FrobeniusInputs.lean) | 98 | Frobenius | `localSensorInputs`, `checkedOriginalSensor` |
| [HodgeRigidity](research/HodgeRigidity.lean) | 105 | Base | `simultaneous`, `positive_integral_mass`, `row_error` |
| [HodgeRigidityAudit](research/HodgeRigidityAudit.lean) | 13 | Base | `HodgeRigidity.positive_integral_mass`, `HodgeRigidity.row_error` |
| [OrbitDescent](research/OrbitDescent.lean) | 95 | Base | `mul_after_aut`, `orbit_descent`, `reading_descent` |
| [OrbitEvidence](research/OrbitEvidence.lean) | 56 | Base | `Common`, `compare_roots`, `compare_polynomials` |
| [OrbitNilpotent](research/OrbitNilpotent.lean) | 69 | Base | `det_equal`, `charpoly_equal`, `insert_equal` |
| [OrbitReciprocity](research/OrbitReciprocity.lean) | 138 | Interface | `Conclusion`, `one_form`, `audit` |
| [OrbitSummand](research/OrbitSummand.lean) | 97 | Base | `Reading.ambient`, `Reading.compare`, `compare_over_fields` |
| [OrbitTags](research/OrbitTags.lean) | 99 | Base | `mapAdd`, `permute`, `equivariant` |
| [SingleCover](research/SingleCover.lean) | 88 | Frobenius | `SingleCoverBound`, `singleCover` |
| [TraceAudit](research/TraceAudit.lean) | 10 | Base | `TraceRigidity.unit_sum`, `TraceRigidity.compare_sums` |
| [TraceRigidity](research/TraceRigidity.lean) | 95 | Base | `powers`, `unit_sum`, `compare_sums` |

## Completions, local constants and arithmetic strips

| Module | Lines | Environment | Selected declarations or checks |
| --- | ---: | --- | --- |
| [AmpAudit](research/AmpAudit.lean) | 32 | Base | `ScalarAmplification.Increment.pair`, `ScalarAmplification.amplification` |
| [MotivicAnalyticData](research/MotivicAnalyticData.lean) | 80 | Base | `RawCompletion`, `Conclusion`, `extract` |
| [MotivicAudit](research/MotivicAudit.lean) | 46 | Interface | `audit` |
| [MotivicRHFromGLn](research/MotivicRHFromGLn.lean) | 136 | Interface | `from_pure`, `ForSubquotients`, `from_twist` |
| [MotivicXi](research/MotivicXi.lean) | 199 | Base | `finiteL_order`, `full_order`, `Cleared.duality` |
| [PhasePoint](research/PhasePoint.lean) | 67 | Interface | `AllCalibrations`, `calibrations`, `extract` |
| [PhasePointAudit](research/PhasePointAudit.lean) | 51 | Interface | `audit`, `library_application` |
| [PrimitiveStrip](research/PrimitiveStrip.lean) | 76 | ERH | `hecke`, `artin`, `mixed` |
| [PrimitiveStripAudit](research/PrimitiveStripAudit.lean) | 10 | ERH | `ArithmeticStrip.artin`, `ArithmeticStrip.mixed` |
| [ScalarAmplification](research/ScalarAmplification.lean) | 295 | Base | `Increment.separated`, `Increment.pair`, `amplification` |
| [ScalarAudit](research/ScalarAudit.lean) | 52 | Results | `audit`, `library_application` |
| [ScalarGaloisInputs](research/ScalarGaloisInputs.lean) | 134 | Results | `take_two`, `Inputs`, `extract` |
| [StripAssembly](research/StripAssembly.lean) | 94 | Base | `OnLine.change_level`, `conductor_reduction`, `from_two_fibres` |
| [StripAssemblyAudit](research/StripAssemblyAudit.lean) | 14 | Base | `StripAssembly.conductor_reduction`, `StripAssembly.from_two_fibres` |

## Finite corrections and two-fibre comparisons

| Module | Lines | Environment | Selected declarations or checks |
| --- | ---: | --- | --- |
| [ConvexStrip](research/ConvexStrip.lean) | 157 | Base | `order_pair_on_line`, `critical_strip`, `unitary_strip` |
| [ConvexSwap](research/ConvexSwap.lean) | 108 | Base | `ConvexSignData`, `split_convex`, `swap_transfer` |
| [ExactCorrection](research/ExactCorrection.lean) | 70 | Base | `divided`, `correction`, `two_directions` |
| [FiniteCorrections](research/FiniteCorrections.lean) | 78 | Base | `assemble`, `derivative_system` |
| [PrimitiveFibres](research/PrimitiveFibres.lean) | 205 | Base | `Angular`, `powers`, `ae_powers` |
| [PrimitiveFibresAudit](research/PrimitiveFibresAudit.lean) | 20 | Base | `PrimitiveFibres.powers`, `PrimitiveFibres.ae_powers` |
| [TwinApproximation](research/TwinApproximation.lean) | 122 | Base | `map`, `scale`, `left` |
| [TwinCompletion](research/TwinCompletion.lean) | 99 | Base | `Completion`, `Completion.order`, `Completion.orders` |
| [TwinPair](research/TwinPair.lean) | 140 | Base | `mixed_positive`, `no_twins`, `matched_leading` |
| [TwinPolarization](research/TwinPolarization.lean) | 142 | Base | `polarize`, `ConvexFrame`, `gaps` |
| [TwinShell](research/TwinShell.lean) | 121 | Base | `pairing`, `self_zero`, `cross_value` |
| [TwinSign](research/TwinSign.lean) | 142 | Base | `outer`, `inner`, `nonnegative` |
| [TwinStrip](research/TwinStrip.lean) | 100 | Base | `order_pair_on_line`, `critical_strip`, `unitary_strip` |
| [TwoFibreRows](research/TwoFibreRows.lean) | 165 | Base | `outer`, `inner`, `nonnegative` |
| [TwoFibreScale](research/TwoFibreScale.lean) | 78 | Base | `normalize`, `larger`, `Within.normalize` |
| [TwoFibreStrip](research/TwoFibreStrip.lean) | 156 | Base | `order_pair_on_line`, `critical_strip`, `unitary_strip` |
| [TwoFibreTransfer](research/TwoFibreTransfer.lean) | 104 | Base | `doubleRow`, `doubleTransfer`, `doubleLast` |
| [TwoRows](research/TwoRows.lean) | 152 | Base | `outer`, `inner`, `nonnegative` |

## Prime sums and estimates

| Module | Lines | Environment | Selected declarations or checks |
| --- | ---: | --- | --- |
| [PathAudit](research/PathAudit.lean) | 18 | Base | `PathMinorant.inside`, `PathMinorant.lower` |
| [PathMinorant](research/PathMinorant.lean) | 112 | Base | `outside`, `inside`, `lower` |
| [PrimeBinomial](research/PrimeBinomial.lean) | 78 | Base | `even_bounds`, `int_bounds`, `real_bounds` |
| [PrimeCancellation](research/PrimeCancellation.lean) | 66 | Base | `win_gap`, `root_exp`, `win_gap_bound` |
| [PrimeDyadic](research/PrimeDyadic.lean) | 79 | Base | `pointwise`, `sector_bound`, `dyadic_absolute` |
| [PrimeIntegral](research/PrimeIntegral.lean) | 71 | Base | `step_integrable`, `win_exp_integrable`, `win_exp` |
| [PrimeMass](research/PrimeMass.lean) | 69 | Base | `log_sqrt_bound`, `mass_sqrt`, `prime_sqrt` |
| [PrimeParity](research/PrimeParity.lean) | 79 | Base | `log_fac_div`, `mass`, `mass_identity` |
| [PrimePowers](research/PrimePowers.lean) | 90 | Base | `log_shift`, `psi_wide`, `extra_powers` |
| [PrimeTest](research/PrimeTest.lean) | 72 | Base | `moments`, `one_sided`, `sectors` |
| [PrimeTranslate](research/PrimeTranslate.lean) | 86 | Base | `shifted`, `shifted_integrable`, `win_sum` |
| [PrimeWeight](research/PrimeWeight.lean) | 62 | Base | `win_mask`, `win_diff`, `stair_bounds` |

## Algebraic rank, flags and harmonic tensors

| Module | Lines | Environment | Selected declarations or checks |
| --- | ---: | --- | --- |
| [CrossingAudit](research/CrossingAudit.lean) | 13 | Base | `CrossingLayers.layer_integrable`, `CrossingLayers.from_reduction` |
| [CrossingLayers](research/CrossingLayers.lean) | 234 | Base | `reduction_excess`, `layer_integrable`, `from_reduction` |
| [FlagBracket](research/FlagBracket.lean) | 63 | Base | `power_derivation`, `cubic`, `generate_odd` |
| [FlagLink](research/FlagLink.lean) | 64 | Base | `trace_gap`, `trace_closed`, `trace_strict` |
| [FlagMass](research/FlagMass.lean) | 69 | Base | `avg`, `avg_step`, `total` |
| [FlagMoments](research/FlagMoments.lean) | 98 | Base | `second`, `quartic_shift`, `fourth` |
| [FlagShift](research/FlagShift.lean) | 93 | Base | `shift_all`, `first_coefficient`, `first_negative` |
| [FlagTrace](research/FlagTrace.lean) | 104 | Base | `cube_shift`, `comm_shift`, `detect_trace` |
| [FlagWeight](research/FlagWeight.lean) | 74 | Base | `centered_weight`, `finish_eval`, `coefficient` |
| [HarmonicPolynomial](research/HarmonicPolynomial.lean) | 78 | Base | `stable_eval`, `diff`, `kills` |
| [HarmonicProject](research/HarmonicProject.lean) | 71 | Base | `Represents.unique`, `represents_eval`, `simultaneous` |
| [HarmonicRank](research/HarmonicRank.lean) | 60 | Base | `ker_le_nil`, `zeros_at_least`, `detect` |
| [HarmonicSort](research/HarmonicSort.lean) | 420 | Base | `three_blocks`, `approximate`, `subadditive` |
| [HarmonicTrace](research/HarmonicTrace.lean) | 69 | Base | `trace_formula`, `Represents.composition`, `Represents.trace_powers` |
| [PencilRank](research/PencilRank.lean) | 62 | Base | `relative`, `crossing`, `no_defect` |
| [PencilSums](research/PencilSums.lean) | 65 | Base | `on_base_locus`, `signed`, `off_base_locus` |
| [PrimitiveRanks](research/PrimitiveRanks.lean) | 44 | Base | `four`, `pure_four`, `zero_column` |
| [SortAudit](research/SortAudit.lean) | 28 | Base | `HarmonicSort.Cost.approximate`, `HarmonicSort.Cost.subadditive` |
| [StratumRanks](research/StratumRanks.lean) | 65 | Base | `two_rows`, `alt`, `recover` |
