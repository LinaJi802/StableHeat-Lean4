import StableHeat

/-! Numbered statements of m12.15_lean.tex, in source order. -/

-- 1.1 def:solution [101-114]
#check StableHeat.HalfLine.WeakEquation
#check StableHeat.HalfLine.DensityPath
#check StableHeat.HalfLine.Solves
#check StableHeat.HalfLine.Rain
#check StableHeat.HalfLine.Schedule
#check StableHeat.HalfLine.Compensated
#check StableHeat.HalfLine.IntegralProcess
#check StableHeat.HalfLine.DensityPath.local_bound
#check StableHeat.HalfLine.DensityPath.cadlag_integral
#check StableHeat.HalfLine.DensityPath.well_defined
#check StableHeat.HalfLine.Compensated.convergence
#check StableHeat.HalfLine.IntegralProcess.unique
#check StableHeat.HalfLine.stochasticIntegral
#check StableHeat.HalfLine.weakEquation_iff
#check StableHeat.HalfLine.fixed_times_iff
#check StableHeat.HalfLine.solves_iff
#check StableHeat.HalfLine.predictable_iff
#check StableHeat.HalfLine.compensated_iff
#check StableHeat.HalfLine.Compensated.unique
#check StableHeat.Statement.intensity_eq
#check StableHeat.Statement.Equation
#check StableHeat.Statement.Equation.initial
#check StableHeat.Statement.equation_iff
#check StableHeat.Counting.equivalence
#check StableHeat.Paper.weakSolution_iff
#check StableHeat.Poisson.Known.compensated
#check StableHeat.Poisson.LocalIntegral.on_event
#check StableHeat.Statement.preState
#check StableHeat.Statement.jumps
#check StableHeat.Statement.pre_density
#check StableHeat.Statement.PredictableJumpTest
#check StableHeat.Statement.jump_intensity
#check StableHeat.Poisson.IsIntegral.jump
#check StableHeat.Paper.HasValues.jumps
#check StableHeat.SPDE.Solution
#check StableHeat.Paper.WeakSolution.solution
#print axioms StableHeat.HalfLine.DensityPath.cadlag_integral
#print axioms StableHeat.HalfLine.fixed_times_iff
#print axioms StableHeat.Statement.jumps
#print axioms StableHeat.Statement.jump_intensity

-- 1.2 thm:main [170-191]
#check StableHeat.Statement.main
#check StableHeat.Statement.classification
#check StableHeat.Statement.exists_solution
#check StableHeat.HalfLine.main
#check StableHeat.HalfLine.classification
#check StableHeat.HalfLine.witness
#check StableHeat.HalfLine.point_mass
#check StableHeat.Counting.main
#check StableHeat.Paper.main
#check StableHeat.main
#print axioms StableHeat.Statement.main
#print axioms StableHeat.Statement.classification
#print axioms StableHeat.HalfLine.main
#print axioms StableHeat.HalfLine.classification
#print axioms StableHeat.HalfLine.witness

-- 2.1 lem:comparison [408-418]
#check StableHeat.Statement.semigroup
#check StableHeat.Statement.subadditive
#check StableHeat.Statement.comparison
#check StableHeat.Statement.BorelData
#check StableHeat.Statement.diffuse
#check StableHeat.Statement.diffuseMeasure
#check StableHeat.Statement.Absorbs
#check StableHeat.Statement.FiniteIntegrals
#check StableHeat.Statement.absorption_function
#check StableHeat.Statement.absorption_measure
#check StableHeat.Statement.density_compatibility
#check StableHeat.Statement.function_integrable
#check StableHeat.Statement.measure_integrable
#check StableHeat.Heat.measure_flow
#check StableHeat.Heat.measure_subadd
#check StableHeat.Heat.function_comparison
#check StableHeat.Heat.V_mild
#check StableHeat.Heat.unique
#check StableHeat.Levy.normalization
#check StableHeat.Statement.B_T
#check StableHeat.Statement.linear
#check StableHeat.Statement.noiseSup
#check StableHeat.Statement.CompensatedOn
#check StableHeat.Statement.CompensatedOn.unique
#check StableHeat.Statement.weakLp
#check StableHeat.Statement.weakLp_marked
#check StableHeat.Statement.MaximalBounds
#print axioms StableHeat.Statement.absorption_measure
#print axioms StableHeat.Statement.absorption_function
#print axioms StableHeat.Statement.comparison
#print axioms StableHeat.Heat.function_comparison
#print axioms StableHeat.Levy.normalization
#print axioms StableHeat.Statement.weakLp
#print axioms StableHeat.Statement.weakLp_marked

-- 2.2 prop:marginal [454-463]
#check StableHeat.Statement.marginal
#check StableHeat.Statement.same_law
#check StableHeat.Statement.point_log
#check StableHeat.HalfLine.Solves.marginal
#check StableHeat.HalfLine.Solves.same_law
#check StableHeat.HalfLine.point_log
#check StableHeat.SPDE.Solution.conditional_laplace
#check StableHeat.SPDE.Solution.conditional_mean
#check StableHeat.SPDE.Solution.same_law
#check StableHeat.Statement.density_law
#print axioms StableHeat.Statement.marginal
#print axioms StableHeat.Statement.same_law
#print axioms StableHeat.HalfLine.Solves.marginal
#print axioms StableHeat.HalfLine.Solves.same_law
#print axioms StableHeat.Statement.density_law

-- 2.3 prop:spectral [524-549]
#check StableHeat.spectral
#check StableHeat.Spectral
#check StableHeat.rates
#check StableHeat.exponent_bounds
#check StableHeat.scaling_identities
#check StableHeat.ground_simple
#check StableHeat.point_deficit
#check StableHeat.Statement.kernel
#check StableHeat.Statement.PointSource
#check StableHeat.Statement.pointSource_exists
#check StableHeat.Statement.PointSource.integrable
#check StableHeat.Statement.PointSource.unique
#check StableHeat.Statement.IsProfile
#check StableHeat.Statement.profile_unique
#check StableHeat.Statement.Energies
#check StableHeat.Statement.eigenvalue
#check StableHeat.Statement.eigenvalue_eq
#check StableHeat.Statement.finite_energy
#check StableHeat.Statement.attainment
#check StableHeat.Lambda_ground
#check StableHeat.SimpleGround
#check StableHeat.profile_equation
#print axioms StableHeat.spectral
#print axioms StableHeat.Statement.attainment

-- 2.4 lem:linear [734-747]
#check StableHeat.linear
#check StableHeat.Heat.ClassicalHeat
#check StableHeat.Heat.UpperOnStrips
#print axioms StableHeat.linear

-- 2.5 lem:small-density [782-787]
#check StableHeat.Statement.small_density
#check StableHeat.Statement.density_limit
#check StableHeat.Statement.PointSource.even
#check StableHeat.Statement.profile_limit
#check StableHeat.Statement.heat_laplace
#check StableHeat.Statement.heat_laplace_limit
#check StableHeat.Statement.point_laplace
#check StableHeat.Statement.density_atom
#check StableHeat.Statement.atom_limit
#check StableHeat.SPDE.Solution.small_density
#print axioms StableHeat.Statement.small_density
#print axioms StableHeat.Statement.point_laplace
#print axioms StableHeat.Statement.density_limit
#print axioms StableHeat.SPDE.Solution.small_density

-- 2.6 u:small [835-853]
#check StableHeat.Statement.joint
#check StableHeat.Statement.very_small
#check StableHeat.Statement.JointEstimate
#check StableHeat.Statement.average
#check StableHeat.SPDE.Solution.joint
#check StableHeat.SPDE.Solution.density_point
#check StableHeat.SPDE.Solution.very_small
#print axioms StableHeat.Statement.joint
#print axioms StableHeat.Statement.very_small
#print axioms StableHeat.SPDE.Solution.joint
#print axioms StableHeat.SPDE.Solution.very_small

-- 2.7 prop:unique [1038-1043]
#check StableHeat.Statement.uniqueness
#check StableHeat.SPDE.pathwise_unique
#print axioms StableHeat.Statement.uniqueness
#print axioms StableHeat.SPDE.pathwise_unique

-- 2.8 u:geometric [1077-1082]
#check StableHeat.SPDE.Solution.geometric
#check StableHeat.Geometric.H_formula
#check StableHeat.Geometric.H_zero
#check StableHeat.Geometric.Ground
#check StableHeat.Geometric.G
#check StableHeat.Geometric.I
#check StableHeat.SPDE.zone
#check StableHeat.SPDE.spatialWeight
#print axioms StableHeat.SPDE.Solution.geometric

-- 2.9 u:both [1391-1403]
#check StableHeat.Both.both
#check StableHeat.Both.restricted
#check StableHeat.Both.expense
#print axioms StableHeat.Both.both

-- 2.10 u:jump [1555-1568]
#check StableHeat.Jump.Tune.compensator
#check StableHeat.Jump.Tune.comp_average
#check StableHeat.Jump.Tune
#check StableHeat.Jump.Tune.B
#check StableHeat.Jump.Tune.σ
#check StableHeat.Jump.Tune.φ
#check StableHeat.Jump.Tune.J
#check StableHeat.Jump.Tune.S
#check StableHeat.Jump.Tune.scale
#print axioms StableHeat.Jump.Tune.compensator
#print axioms StableHeat.Jump.Tune.comp_average

-- 2.11 u:high [1617-1628]
#check StableHeat.Jump.Tune.high_point
#check StableHeat.Jump.Tune.source_budget
#check StableHeat.Jump.Tune.rem
#check StableHeat.Jump.Tune.sourceScale
#print axioms StableHeat.Jump.Tune.high_point
#print axioms StableHeat.Jump.Tune.source_budget

-- 2.12 u:low [1721-1726]
#check StableHeat.Jump.Tune.low
#check StableHeat.Jump.Tune.low_limit
#check StableHeat.Jump.Tune.window
#check StableHeat.Jump.Tune.Rₛ
#print axioms StableHeat.Jump.Tune.low

-- 2.13 u:physical [1786-1792]
#check StableHeat.Physical.physical_pointwise
#check StableHeat.Physical.deficit
#check StableHeat.Physical.score
#check StableHeat.Physical.flux
#check StableHeat.Physical.increments
#print axioms StableHeat.Physical.physical_pointwise

-- 2.14 prop:certificate [1963-1966]
#check StableHeat.Statement.certificate
#check StableHeat.certificate
#check StableHeat.shots
#check StableHeat.Cert.certifiedLower
#check StableHeat.Cert.certifiedUpper
#check StableHeat.Cert.run_sound
#check StableHeat.Cert.table_minus_of_check
#check StableHeat.Cert.table_plus_of_check
#check StableHeat.endpoints
#check StableHeat.threshold
#check StableHeat.critical_regimes
#print axioms StableHeat.Statement.certificate
#print axioms StableHeat.Cert.certifiedLower
#print axioms StableHeat.Cert.certifiedUpper
#print axioms StableHeat.certificate
#print axioms StableHeat.threshold

-- 3.1 prop:existence [2158-2165]
#check StableHeat.Statement.regularization
#check StableHeat.Counting.regularization
#check StableHeat.Counting.measurable_build
#check StableHeat.Counting.Rain.regular
#check StableHeat.Counting.Rain.order
#check StableHeat.Counting.CutSolution.weak
#check StableHeat.Joint.existence
#check StableHeat.HalfLine.existence
#check StableHeat.Statement.CutEquation
#check StableHeat.Statement.cutoff_equation
#check StableHeat.Statement.cutoff_order
#check StableHeat.Statement.densityL1
#check StableHeat.Statement.strip_eq
#check StableHeat.Statement.representsL1
#check StableHeat.Statement.convergence_in_law
#check StableHeat.Statement.density_law
#check StableHeat.Statement.readDensity
#check StableHeat.Statement.readL1_meas
#check StableHeat.Statement.densityL1_read
#check StableHeat.Statement.cutoff_activity
#check StableHeat.Statement.cutoff_jumps
#check StableHeat.Statement.cutoff_flow
#check StableHeat.Statement.cutMeasure
#check StableHeat.Statement.cutoff_intensity
#check StableHeat.Statement.cutoff_rate
#check StableHeat.Statement.cut_measure_mean
#check StableHeat.Statement.cutExponent
#check StableHeat.Statement.cutoff_branch
#check StableHeat.Cut.coeff
#check StableHeat.Cut.sub_le
#check StableHeat.Cut.effective
#check StableHeat.Cut.mean_real
#check StableHeat.Cut.image_law
#check StableHeat.Cut.branch
#check StableHeat.Cut.ψ_bounds
#check StableHeat.Cut.square_error
#check StableHeat.Cut.count_bound
#check StableHeat.Cut.finite_activity
#check StableHeat.Cut.Good.expansion
#check StableHeat.Cut.heat_mean
#print axioms StableHeat.Statement.regularization
#print axioms StableHeat.Counting.regularization
#print axioms StableHeat.HalfLine.existence
#print axioms StableHeat.Statement.convergence_in_law
#print axioms StableHeat.Statement.cutoff_jumps
#print axioms StableHeat.Statement.cutoff_flow
#print axioms StableHeat.Statement.cutoff_intensity
#print axioms StableHeat.Statement.cutoff_branch

-- 3.2 prop:mix [2448-2462]
#check StableHeat.Statement.mixing
#check StableHeat.Statement.mixRate_eq
#check StableHeat.Statement.Z
#check StableHeat.Statement.weight
#check StableHeat.Statement.tilted
#check StableHeat.Gap.mix
#check StableHeat.Gap.gap_eq
#check StableHeat.Gap.sharp
#check StableHeat.Gap.delta_eq
#check StableHeat.Gap.next_eigenvalue
#check StableHeat.Gap.variational
#check StableHeat.Gap.omega_explicit
#check StableHeat.Statement.small_values
#check StableHeat.Statement.small_moment
#check StableHeat.Statement.small_jump_mass
#check StableHeat.Statement.critical_jump_mass
#check StableHeat.Poisson.Noise.compensation
#check StableHeat.Mix.jump_integral
#check StableHeat.Mix.physical_mass
#check StableHeat.Mix.expected_mass
#check StableHeat.Statement.massInBand_measurable
#print axioms StableHeat.Statement.mixing
#print axioms StableHeat.Gap.mix
#print axioms StableHeat.Gap.next_eigenvalue
#print axioms StableHeat.Statement.small_values
#print axioms StableHeat.Statement.small_jump_mass
#print axioms StableHeat.Poisson.Noise.compensation

-- 3.3 lem:prefix [2719-2728]
#check StableHeat.prefix_bound
#check StableHeat.prefixAllowance
#print axioms StableHeat.prefix_bound

-- 3.4 prop:screen [2748-2761]
#check StableHeat.Statement.screening
#check StableHeat.Statement.ledger_eq
#check StableHeat.Mix.screen
#print axioms StableHeat.Statement.screening
#print axioms StableHeat.Mix.screen

-- 3.5 m:packing [2900-2910]
#check StableHeat.Selection.Randomized.packing
#check StableHeat.Selection.Randomized.Candidates.accepted_iff
#check StableHeat.Selection.Randomized.Conditions.interpretation
#check StableHeat.Selection.Randomized.Conditions.gain
#check StableHeat.Selection.Randomized.T_preserving
#check StableHeat.Selection.Randomized.T_involution
#check StableHeat.Selection.Randomized.invariant
#check StableHeat.packing_iff
#check StableHeat.Selection.Randomized.Packing
#check StableHeat.Selection.Randomized.selected
#check StableHeat.Selection.Randomized.Conditions
#check StableHeat.Selection.Randomized.value
#check StableHeat.Selection.Randomized.accepted
#check StableHeat.Selection.Rule
#check StableHeat.Selection.Rule.massAt
#check StableHeat.Selection.near
#check StableHeat.Selection.weight
#print axioms StableHeat.Selection.Randomized.packing
#print axioms StableHeat.Selection.Randomized.invariant

-- 4.1 v:gain [3144-3154]
#check StableHeat.Statement.gain
#check StableHeat.Statement.OrderedPair
#check StableHeat.Statement.EquationOn
#check StableHeat.Statement.restricted_equation
#check StableHeat.Statement.EquationOn.segment
#check StableHeat.Statement.OrderedPair.twin
#check StableHeat.Statement.biasedLaw
#check StableHeat.Statement.massDifference
#check StableHeat.SPDE.Segment
#check StableHeat.SPDE.TestedUntil
#check StableHeat.Growth.one_interval
#check StableHeat.Growth.Twin
#print axioms StableHeat.Statement.gain
#print axioms StableHeat.Statement.EquationOn.segment
#print axioms StableHeat.Growth.one_interval

-- 4.2 v:multi [3699-3717]
#check StableHeat.Statement.multi
#check StableHeat.Statement.scaleMass
#check StableHeat.Statement.screenSum
#check StableHeat.Statement.ledger_eq
#check StableHeat.Growth.multi
#print axioms StableHeat.Statement.multi
#print axioms StableHeat.Growth.multi

-- 4.3 prop:growth [3920-3931]
#check StableHeat.Selection.Randomized.growth
#check StableHeat.Selection.Randomized.envelope
#check StableHeat.Cut.growth
#check StableHeat.Selection.Randomized.Successful
#check StableHeat.Selection.Randomized.Envelope
#check StableHeat.Growth.LowerPath
#check StableHeat.Growth.Likely
#check StableHeat.Cut.GrowthBound
#print axioms StableHeat.Selection.Randomized.growth

-- 4.4 prop:separation [4053-4061]
#check StableHeat.Statement.separation
#check StableHeat.HalfLine.separation
#check StableHeat.HalfLine.Witness
#check StableHeat.Joint.separation
#check StableHeat.Area.separation
#check StableHeat.Area.non_cauchy
#check StableHeat.Area.mass_not_cauchy
#check StableHeat.Area.mass_no_limit
#check StableHeat.Area.density_not_cauchy
#check StableHeat.Area.density_no_limit
#check StableHeat.Area.convergence_in_law_only
#check StableHeat.Statement.non_cauchy
#print axioms StableHeat.Statement.separation
#print axioms StableHeat.HalfLine.separation
#print axioms StableHeat.Area.non_cauchy
#print axioms StableHeat.Area.convergence_in_law_only
#print axioms StableHeat.Statement.non_cauchy

