import checks.AllProofs
import checks.AllOrdered
import checks.AllConditioned
import checks.AllStopped
import checks.AllJointLimits
import checks.Checked
import checks.IdentityByIntegration
import checks.LinearByEnergy

/-! Source order, with statement, proof and local definitions. -/

-- 1.1 def:solution [101-114]
#check Manuscript.Solution
#check Manuscript.initial_value
#check Manuscript.Mark
#check Manuscript.State
#check Manuscript.Path
#check Manuscript.Density
#check Manuscript.intensity
#check Manuscript.IsNoise
#check Manuscript.Elementary
#check Manuscript.cost
#check Manuscript.Integral
#check Manuscript.Unique
#check Manuscript.InitialValue
#check Manuscript.initial
#check Manuscript.dynamics_iff
#check Manuscript.solution_iff
#print axioms Manuscript.initial_value
#print axioms Manuscript.solution_iff
#print axioms Manuscript.dynamics_iff

-- 1.2 thm:main [170-191]
#check Manuscript.Theorem12
#check Manuscript.main
#check Manuscript.heat
#check Manuscript.Profile
#check Manuscript.energies
#check Manuscript.Λ
#check Manuscript.Unique
#check Manuscript.Separated
#check Manuscript.ZeroSolution
#check Manuscript.Results
#check Manuscript.all_results
#check Manuscript.all_by_tests
#check Manuscript.all_by_area
#check Manuscript.all_by_sampling
#print axioms Manuscript.main
#print axioms Manuscript.all_by_tests
#print axioms Manuscript.all_by_area
#print axioms Manuscript.all_by_sampling
#print axioms Manuscript.all_results
#check Manuscript.all_by_conditioning
#check Manuscript.all_by_joint_limit
#check Manuscript.all_by_ordered_limits
#check Manuscript.all_by_stopping
#check Manuscript.main_by_conditioning
#check Manuscript.main_by_ordered_limits
#check Manuscript.main_by_joint_limit
#check Manuscript.verified
#check Manuscript.check_manuscript
#check Manuscript.main_by_stopping
#check Manuscript.all_by_fixed_tests
#check Manuscript.checked
#check Manuscript.full_check
#check StableHeat.Cut.Concentration.main_by_area
#check Manuscript.main_by_fixed_tests
#check StableHeat.Restart.main_by_sampling
#check Manuscript.uniform_check
#check Manuscript.verified_by_fixed_tests
#check Manuscript.zero_by_conditioning
#check Manuscript.zero_by_conditional_mean
#print axioms Manuscript.all_by_conditioning
#print axioms Manuscript.all_by_joint_limit
#print axioms Manuscript.all_by_ordered_limits
#print axioms Manuscript.all_by_stopping
#print axioms Manuscript.main_by_conditioning
#print axioms Manuscript.main_by_ordered_limits
#print axioms Manuscript.main_by_joint_limit
#print axioms Manuscript.verified
#print axioms Manuscript.check_manuscript
#print axioms Manuscript.main_by_stopping
#print axioms Manuscript.all_by_fixed_tests
#print axioms Manuscript.checked
#print axioms Manuscript.full_check
#print axioms StableHeat.Cut.Concentration.main_by_area
#print axioms Manuscript.main_by_fixed_tests
#print axioms StableHeat.Restart.main_by_sampling
#print axioms Manuscript.uniform_check
#print axioms Manuscript.verified_by_fixed_tests
#print axioms Manuscript.zero_by_conditioning
#print axioms Manuscript.zero_by_conditional_mean

-- 2.1 lem:comparison [408-418]
#check Manuscript.Lemma21
#check Manuscript.lemma21
#check Manuscript.Field
#check Manuscript.Datum
#check Manuscript.heatFunction
#check Manuscript.heatMeasure
#check Manuscript.Mild
#check Manuscript.FiniteTerms
#print axioms Manuscript.lemma21

-- 2.2 prop:marginal [454-463]
#check Manuscript.Proposition22
#check Manuscript.proposition22
#check Manuscript.Mild
#check Manuscript.Datum
#check Manuscript.state_distribution
#print axioms Manuscript.proposition22
#check Manuscript.proposition22_by_approximation
#print axioms Manuscript.proposition22_by_approximation

-- 2.3 prop:spectral [524-549]
#check Manuscript.Proposition23
#check Manuscript.proposition23
#check Manuscript.power
#check Manuscript.gamma
#check Manuscript.rho
#check Manuscript.rate
#check Manuscript.Point
#check Manuscript.UnitVector
#check Manuscript.potential
#check Manuscript.energy
#check Manuscript.LowestSimple
#print axioms Manuscript.proposition23
#check Manuscript.proposition23_by_energy
#print axioms Manuscript.proposition23_by_energy

-- 2.4 lem:linear [734-747]
#check Manuscript.Lemma24
#check Manuscript.lemma24
#check Manuscript.Field
#check Manuscript.Point
#print axioms Manuscript.lemma24
#check Manuscript.lemma24_by_comparison
#check Manuscript.lemma24_by_energy
#print axioms Manuscript.lemma24_by_comparison
#print axioms Manuscript.lemma24_by_energy

-- 2.5 lem:small-density [782-787]
#check Manuscript.Lemma25
#check Manuscript.lemma25
#check Manuscript.spaceTime
#check Manuscript.power
#check Manuscript.gamma
#check Manuscript.rho
#check Manuscript.rate
#check Manuscript.point_distribution
#print axioms Manuscript.lemma25
#check Manuscript.lemma25_by_gap
#print axioms Manuscript.lemma25_by_gap

-- 2.6 u:small [835-853]
#check Manuscript.Lemma26
#check Manuscript.lemma26
#check Manuscript.smooth
#check Manuscript.heatMeasure
#check Manuscript.MomentBound
#print axioms Manuscript.lemma26
#check Manuscript.lemma26_by_comparison
#print axioms Manuscript.lemma26_by_comparison

-- 2.7 prop:unique [1038-1043]
#check Manuscript.Proposition27
#check Manuscript.proposition27
#check Manuscript.Solution
#check Manuscript.Unique
#print axioms Manuscript.proposition27
#check Manuscript.proposition27_by_ordered_limits
#check Manuscript.proposition27_by_fixed_tests
#print axioms Manuscript.proposition27_by_ordered_limits
#print axioms Manuscript.proposition27_by_fixed_tests

-- 2.8 u:geometric [1077-1082]
#check Manuscript.Lemma28
#check Manuscript.lemma28
#check Manuscript.Eigenfunction
#check Manuscript.levy
#check Manuscript.weightMeasure
#check Manuscript.Site
#check Manuscript.averageMeasure
#check Manuscript.zoom
#check Manuscript.weightedGround
#check Manuscript.against
#check Manuscript.jumpFactor
#check Manuscript.discrepancy
#check Manuscript.geometric
#print axioms Manuscript.lemma28
#check Manuscript.lemma28_by_jumps
#print axioms Manuscript.lemma28_by_jumps

-- 2.9 u:both [1391-1403]
#check Manuscript.Lemma29
#check Manuscript.lemma29
#check Manuscript.bar
#check Manuscript.retained
#check Manuscript.remaining
#check Manuscript.smallTotal
#print axioms Manuscript.lemma29
#check Manuscript.lemma29_by_continuation
#print axioms Manuscript.lemma29_by_continuation

-- 2.10 u:jump [1555-1568]
#check Manuscript.Lemma210
#check Manuscript.lemma210
#check Manuscript.Remainders.width
#check Manuscript.Remainders.slope
#check Manuscript.Remainders.radius
#check Manuscript.Remainders.convex
#check Manuscript.Remainders.gap
#check Manuscript.Remainders.signed
#check Manuscript.Remainders.direction
#check Manuscript.Remainders.reach
#check Manuscript.Remainders.coefficient
#check Manuscript.Remainders.weighted
#check Manuscript.Remainders.total
#check Manuscript.Remainders.diff
#check Manuscript.Remainders.mainTerm
#check Manuscript.Remainders.scalar
#check Manuscript.Remainders.markTerm
#check Manuscript.Remainders.compensator
#check Manuscript.Remainders.Slice
#check Manuscript.Remainders.atSite
#check Manuscript.Remainders.bracket
#check Manuscript.Remainders.PointwiseEstimate
#print axioms Manuscript.lemma210
#check Manuscript.lemma210_by_calculus
#print axioms Manuscript.lemma210_by_calculus

-- 2.11 u:high [1617-1628]
#check Manuscript.Lemma211
#check Manuscript.lemma211
#check Manuscript.Remainders.errorTerm
#check Manuscript.Remainders.PointwiseEstimate
#print axioms Manuscript.lemma211
#check Manuscript.lemma211_by_layers
#print axioms Manuscript.lemma211_by_layers

-- 2.12 u:low [1721-1726]
#check Manuscript.Lemma212
#check Manuscript.lemma212
#check Manuscript.Remainders.highSum
#check Manuscript.Remainders.lowSum
#print axioms Manuscript.lemma212
#check Manuscript.lemma212_by_ordered_limits
#print axioms Manuscript.lemma212_by_ordered_limits

-- 2.13 u:physical [1786-1792]
#check Manuscript.Lemma213
#check Manuscript.lemma213
#check Manuscript.Remainders.timeWeight
#check Manuscript.Remainders.score
#check Manuscript.Remainders.zeroScore
#check Manuscript.Remainders.deficit
#check Manuscript.Remainders.flux
#check Manuscript.Remainders.score_eq
#check Manuscript.Remainders.flux_eq
#print axioms Manuscript.lemma213
#check Manuscript.lemma213_by_fixed_tests
#check Manuscript.lemma213_by_integration
#print axioms Manuscript.lemma213_by_fixed_tests
#print axioms Manuscript.lemma213_by_integration

-- 2.14 prop:certificate [1963-1966]
#check Manuscript.Proposition214
#check Manuscript.proposition214
#check Manuscript.Λ
#check Manuscript.enclosure
#print axioms Manuscript.proposition214
#check Manuscript.proposition214_by_pairing
#print axioms Manuscript.proposition214_by_pairing

-- 3.1 prop:existence [2158-2165]
#check Manuscript.Proposition31
#check Manuscript.proposition31
#check Manuscript.Cutoff.domain
#check Manuscript.Cutoff.Space
#check Manuscript.Cutoff.densityOn
#check Manuscript.Cutoff.asL1
#check Manuscript.Cutoff.Represents
#check Manuscript.Cutoff.Equation
#check Manuscript.Cutoff.Construction
#check Manuscript.Cutoff.Construction.process
#check Manuscript.Cutoff.Construction.field
#check Manuscript.Existence
#check Manuscript.build
#check Manuscript.cutoff_iff
#print axioms Manuscript.proposition31
#check Manuscript.proposition31_by_compactness
#check Manuscript.Replacement.counterexample
#check Manuscript.Replacement.identity
#check Manuscript.Replacement.corrected
#check Manuscript.Replacement.every_equation
#check Manuscript.Replacement.every_sequence_fails
#check Manuscript.Replacement.explicit_gap
#check Manuscript.Replacement.fixed_test
#check Manuscript.Replacement.necessary_factor
#check Manuscript.Replacement.simultaneous_failure
#check Manuscript.Replacement.varying_spaces
#check Manuscript.proposition31_by_counts
#check Manuscript.proposition31_with_band
#check Manuscript.proposition31_with_records
#print axioms Manuscript.proposition31_by_compactness
#print axioms Manuscript.Replacement.counterexample
#print axioms Manuscript.Replacement.identity
#print axioms Manuscript.Replacement.corrected
#print axioms Manuscript.Replacement.every_equation
#print axioms Manuscript.Replacement.every_sequence_fails
#print axioms Manuscript.Replacement.explicit_gap
#print axioms Manuscript.Replacement.fixed_test
#print axioms Manuscript.Replacement.necessary_factor
#print axioms Manuscript.Replacement.simultaneous_failure
#print axioms Manuscript.Replacement.varying_spaces
#print axioms Manuscript.proposition31_by_counts
#print axioms Manuscript.proposition31_with_band
#print axioms Manuscript.proposition31_with_records

-- 3.2 prop:mix [2448-2462]
#check Manuscript.Proposition32
#check Manuscript.proposition32
#check Manuscript.Scales.Sobolev
#check Manuscript.Scales.eigenvalues
#check Manuscript.Scales.gap
#check Manuscript.Scales.omega
#check Manuscript.Scales.SharpGap
#check Manuscript.Scales.test
#check Manuscript.Scales.box
#check Manuscript.Scales.A
#check Manuscript.Scales.exponential
#check Manuscript.Scales.star
#check Manuscript.Scales.Bounds
#check Manuscript.Scales.sharp_gap
#check Manuscript.Scales.change_measure
#check Manuscript.Scales.tilted_state
#check Manuscript.Scales.bounds_transfer
#print axioms Manuscript.proposition32
#check Manuscript.proposition32_by_projection
#check Manuscript.proposition32_by_limits
#print axioms Manuscript.proposition32_by_projection
#print axioms Manuscript.proposition32_by_limits

-- 3.3 lem:prefix [2719-2728]
#check Manuscript.Lemma33
#check Manuscript.lemma33
#check Manuscript.sumThrough
#check Manuscript.normBound
#print axioms Manuscript.lemma33
#check Manuscript.lemma33_by_maxima
#print axioms Manuscript.lemma33_by_maxima

-- 3.4 prop:screen [2748-2761]
#check Manuscript.Proposition34
#check Manuscript.proposition34
#check Manuscript.Scales.grid
#check Manuscript.Scales.scaledMass
#check Manuscript.Scales.prefixSum
#check Manuscript.Scales.screen
#check Manuscript.Scales.total
#check Manuscript.Scales.event
#check Manuscript.Scales.measurable_event
#print axioms Manuscript.proposition34
#check Manuscript.proposition34_by_maxima
#check Manuscript.proposition34_by_limits
#print axioms Manuscript.proposition34_by_maxima
#print axioms Manuscript.proposition34_by_limits

-- 3.5 m:packing [2900-2910]
#check Manuscript.Lemma35
#check Manuscript.lemma35
#check Manuscript.Marks.Levels
#check Manuscript.Marks.Readings
#check Manuscript.Marks.least
#check Manuscript.Marks.taper
#check Manuscript.Marks.reading
#check Manuscript.Marks.grade
#check Manuscript.Marks.Regular
#check Manuscript.Marks.before
#check Manuscript.Marks.score
#check Manuscript.Marks.scoreSpec
#check Manuscript.Marks.area
#check Manuscript.Marks.radius
#check Manuscript.Marks.band
#check Manuscript.Marks.inBox
#check Manuscript.Marks.rank
#check Manuscript.Marks.quantile
#check Manuscript.Marks.firstHalf
#check Manuscript.Marks.lo
#check Manuscript.Marks.hi
#check Manuscript.Marks.jump
#check Manuscript.Marks.credit
#check Manuscript.Marks.massAt
#check Manuscript.Marks.QuantileSpec
#check Manuscript.Marks.BandLaw
#check Manuscript.Marks.Coins
#check Manuscript.Marks.uniform
#check Manuscript.Marks.coins
#check Manuscript.Marks.ListOfPoints
#check Manuscript.Marks.distance
#check Manuscript.Marks.position
#check Manuscript.Marks.fees
#check Manuscript.Marks.Greedy
#check Manuscript.Marks.Neighbors
#check Manuscript.Marks.proposed
#check Manuscript.Marks.Chosen
#check Manuscript.Marks.Pathwise
#check Manuscript.Marks.MeanScore
#check Manuscript.Marks.Observed
#check Manuscript.Marks.Expected
#check Manuscript.Marks.Trigger
#check Manuscript.Marks.JumpBounds
#check Manuscript.Marks.Acceptance
#check Manuscript.Marks.PackingAt
#check Manuscript.Marks.Tests
#check Manuscript.Marks.Packing
#check Manuscript.Marks.greedy_unique
#check Manuscript.Marks.pathwise
#check Manuscript.Marks.band_law
#check Manuscript.Marks.value_eq
#check Manuscript.Marks.expected_mass
#print axioms Manuscript.lemma35
#check Manuscript.lemma35_by_conditioning
#print axioms Manuscript.lemma35_by_conditioning

-- 4.1 v:gain [3144-3154]
#check Manuscript.Lemma41
#check Manuscript.lemma41
#check Manuscript.Ordered.OnInterval
#check Manuscript.Ordered.Pair
#check Manuscript.Ordered.amount
#check Manuscript.Ordered.difference
#check Manuscript.Ordered.sizeBias
#check Manuscript.Ordered.normalized
#check Manuscript.Ordered.interval_iff
#check Manuscript.Ordered.restrict
#check Manuscript.Ordered.pair_iff
#check Manuscript.Ordered.moment_bound
#check Manuscript.lemma41_alternate
#print axioms Manuscript.lemma41
#check Manuscript.lemma41_by_stopping
#check Manuscript.lemma41_by_integers
#print axioms Manuscript.lemma41_alternate
#print axioms Manuscript.lemma41_by_stopping
#print axioms Manuscript.lemma41_by_integers

-- 4.2 v:multi [3699-3717]
#check Manuscript.Lemma42
#check Manuscript.lemma42
#check Manuscript.Ordered.Pair
#check Manuscript.Scales.grid
#check Manuscript.Scales.screen
#check Manuscript.Ordered.sizeBias
#check Manuscript.Ordered.difference
#check Manuscript.lemma42_alternate
#print axioms Manuscript.lemma42
#check Manuscript.lemma42_by_stopping
#print axioms Manuscript.lemma42_alternate
#print axioms Manuscript.lemma42_by_stopping

-- 4.3 prop:growth [3920-3931]
#check Manuscript.Proposition43
#check Manuscript.proposition43
#check Manuscript.Marks.Future
#check Manuscript.Marks.Continuation
#check Manuscript.Marks.Envelope
#check Manuscript.Marks.AllAccepted
#check Manuscript.Marks.Successful
#check Manuscript.Marks.Trigger
#check Manuscript.Marks.PackingAt
#check Manuscript.parameter_choice
#check Manuscript.Marks.future_law
#check Manuscript.Marks.all_accepted
#check Manuscript.Marks.recover_packing
#check Manuscript.proposition43_alternate
#print axioms Manuscript.proposition43
#check Manuscript.proposition43_by_conditioning
#check Manuscript.proposition43_by_stopping
#print axioms Manuscript.proposition43_alternate
#print axioms Manuscript.proposition43_by_conditioning
#print axioms Manuscript.proposition43_by_stopping

-- 4.4 prop:separation [4053-4061]
#check Manuscript.Proposition44
#check Manuscript.proposition44
#check Manuscript.Separated
#check Manuscript.separation
#check Manuscript.proposition44_area
#check Manuscript.proposition44_sampling
#print axioms Manuscript.proposition44
#check Manuscript.proposition44_by_conditioning
#check Manuscript.proposition44_by_joint_limit
#check Manuscript.proposition44_by_stopping
#print axioms Manuscript.proposition44_area
#print axioms Manuscript.proposition44_sampling
#print axioms Manuscript.proposition44_by_conditioning
#print axioms Manuscript.proposition44_by_joint_limit
#print axioms Manuscript.proposition44_by_stopping
