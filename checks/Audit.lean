import checks.Specification
import checks.Contract
import checks.Conditional
import checks.Excursion
import checks.Transport
import checks.Inverse
import checks.Monotone
import checks.Averaged
import checks.Quotient
import checks.HeatGradient
import checks.Potential
import checks.Spatial
import checks.TimeDerivative
import checks.ClassicalHeat
import checks.Strength
import checks.Variation
import checks.Tilt
import checks.Increments
import checks.Localization
import checks.Endpoints
import checks.Energy
import checks.Projection
import checks.Propagation
import checks.Domination
import checks.GaussianOperator
import checks.RankOne
import checks.Propagator
import checks.Duhamel
import checks.LaplaceGap
import checks.SmallDirection
import checks.ChainFactor
import checks.JumpFactor
import checks.JumpChain
import checks.MovingPath
import checks.InsertionValue
import checks.MeckeBalance
import checks.CutDiscount
import checks.PriceFormula
import checks.LossEstimate
import checks.TransportTrace
import checks.AbsorbingTest
import checks.KernelError
import checks.AllPoints
import checks.PointError
import checks.RestartGap
import checks.UniformRestart
import checks.TwoPoints
import checks.GaussianFourth
import checks.PinnedLaw
import checks.ExcessProbability
import checks.SecondMoment
import checks.MomentForecast
import checks.MomentArray
import checks.QuadraticPrefix
import checks.BadScales
import checks.ExceptionalCount
import checks.MomentMaximal
import checks.ShrinkingWindows
import checks.MassWindow
import checks.ClosedWindow
import checks.GeneralAbsorption
import checks.GaussianProfile
import checks.LaplaceChain
import checks.WindowChainBound
import checks.BothKernels
import checks.TruncatedMoments
import checks.DyadicProbability
import checks.JensenFormula
import checks.AbsorptionInequality
import checks.BoxInterior
import checks.CertifiedSlabs
import checks.ShootingTable
import checks.EffectiveIntegrals
import checks.ResponseSup
import checks.ScoreFubini
import checks.StateWipe
import checks.ScoreLower
import checks.LeftExpansion
import checks.LeftAtEveryTime
import checks.LeftRating
import checks.PrefixMass
import checks.AcceptedPrefixes
import checks.UniformEnvelopes
import checks.DeterminingTests
import checks.MeasureCoordinates
import checks.TightCoordinates
import checks.PolishMeasures
import checks.StandardMeasures
import checks.LocalOscillation
import checks.RegularSkeleton
import checks.OneSidedControl
import checks.RationalLimits
import checks.RecoverPath
import checks.BorelRecord
import checks.NoiseLayers
import checks.RecordPast
import checks.RecordNoise
import checks.ConditionalPair
import checks.FutureFree
import checks.ConditionalRain
import checks.FutureSigma
import checks.RationalRain
import checks.ConditionalSupport
import checks.RestartNoise
import checks.RawState
import checks.CountableJumps
import checks.ComparisonStatement
import checks.ComparisonProof
import checks.MarginalStatement
import checks.MarginalProof
import checks.SpectralStatement
import checks.SpectralProof
import checks.LinearStatement
import checks.LinearProof
import checks.DensityStatement
import checks.PointDistribution
import checks.UniformDensity
import checks.UniformAverage
import checks.GeometricStatement
import checks.BothStatement
import checks.JumpDefinitions
import checks.JumpStatements
import checks.HeatIdentityStatement
import checks.CutLawStatement
import checks.CutLawProof
import checks.PrefixStatement
import checks.PrefixProof
import checks.GapStatement
import checks.GapProof
import checks.MixingStatement
import checks.TiltedLaw
import checks.TiltedState
import checks.TransportMixing
import checks.MixingProof
import checks.ScreeningStatement
import checks.ScreeningEvents
import checks.ScreeningProof
import checks.OrderedStatement
import checks.IntervalProof
import checks.NormalizedMoment
import checks.OrderedAlternative
import checks.SelectionScore
import checks.ScoreProof
import checks.QuantileStatement
import checks.RankInverse
import checks.QuantilePair
import checks.BandDistribution
import checks.BandLawStatement
import checks.BandLawProof
import checks.GreedyStatement
import checks.GreedyStep
import checks.GreedyUnique
import checks.PackingGeometry
import checks.LeftScore
import checks.OfferIdentification
import checks.CreditSum
import checks.MassExpectation
import checks.ReadAccepted
import checks.ScoreExpectation
import checks.ExpectedMassProof
import checks.PackingStatement
import checks.TriggeredMass
import checks.PackingTransfer
import checks.PackingProof
import checks.EnvelopeStatement
import checks.FutureLaw
import checks.FutureEnvelope
import checks.PostMark
import checks.HistoryEnvelope
import checks.JointTests
import checks.EnvelopeAlternative
import checks.AllStatements
import checks.AdjacentBands
import checks.BandTilt
import checks.CommonActivity
import checks.ConcavityIdentity
import checks.DyadicBoxes
import checks.EmptyHeat
import checks.GaussianPairing
import checks.GaussianResidual
import checks.GeometricSeries
import checks.HeatPreservesMass
import checks.JointGradient
import checks.LocalBudget
import checks.MassShift
import checks.MaximalClause
import checks.MehlerSquared
import checks.PolynomialSeries
import checks.RegularField
import checks.ReviewScales
import checks.SharpChord
import checks.SignedHeat
import checks.SmallLawGrid
import checks.SmoothAbsolute
import checks.SplitQuotient
import checks.TiltPeak
import checks.TimeL1
import checks.TrialPair
import checks.TwoProfiles
import checks.ConjugateGenerator
import checks.CorrectedStatement
import checks.CountableJumpsLemma
import checks.Diagonal
import checks.ExcessFormula
import checks.GaussianThreeTenths
import checks.GaussianUpper
import checks.HeatCurve
import checks.InteriorKernel
import checks.JumpLoss
import checks.KernelNorm
import checks.LowerAmplitude
import checks.LowerExponential
import checks.MomentSeries
import checks.PolynomialRecurrence
import checks.PotentialOperator
import checks.ProductResidual
import checks.RealTwoNorm
import checks.ReflectedTest
import checks.RegularMassIntegral
import checks.ShiftIntegral
import checks.TrialDifference
import checks.TrueGradient
import checks.UniformRadii
import checks.WeightDerivative
import checks.WindowIndicator
import checks.AmplitudeDerivative
import checks.BoxTailControl
import checks.DifferenceWeight
import checks.ExcessDrift
import checks.GaussianDominance
import checks.IntervalRecurrence
import checks.JointConvexity
import checks.JointScales
import checks.LogCoordinates
import checks.LowerMajorant
import checks.MassPeak
import checks.MetricSquare
import checks.PaddedSums
import checks.PotentialDifference
import checks.PrintedClause
import checks.ShotCost
import checks.SmoothPointLoss
import checks.StateJumps
import checks.TimeTwo
import checks.TrialStrip
import checks.UpperMajorant
import checks.WeightHeat
import checks.ComponentRemainders
import checks.ConfinedScore
import checks.ConvexApproximation
import checks.DensityTimes
import checks.DominatedDerivatives
import checks.GapCutoff
import checks.GaussianLower
import checks.LogEvolution
import checks.MeckeOnEvents
import checks.MehlerDecay
import checks.PotentialContact
import checks.QuadraticShift
import checks.SharpQuotient
import checks.ShotLimit
import checks.SingleAtom
import checks.SquareMaximum
import checks.CertifiedTaylorStages
import checks.CompensatedReward
import checks.ConfinedLoss
import checks.GapJump
import checks.GaussianAverages
import checks.KernelTimeDerivative
import checks.LastUnit
import checks.LinearAtCenter
import checks.LogDeficit
import checks.RaySlope
import checks.ShotBackward
import checks.SquareTriangle
import checks.TruncatedShift
import checks.WeightedTerminal
import checks.CutNoiseLaw
import checks.EnergyOnSet
import checks.EveryGapJump
import checks.GaugedEndpoint
import checks.KilledDifference
import checks.LogParabolic
import checks.QuadraticKernel
import checks.ShotMild
import checks.SlopeComparison
import checks.SmoothedState
import checks.SquareIncrement
import checks.TerminalUpper
import checks.ConjugatedEquation
import checks.CutLossMeasurable
import checks.JumpRatioChange
import checks.MarkWeighted
import checks.RayCurvature
import checks.ReverseLaw
import checks.ScoreState
import checks.ShiftedLaplaceBound
import checks.SquareChebyshev
import checks.TerminalControl
import checks.WindowVariance
import checks.InitialJumpRate
import checks.LevyInterval
import checks.LogGaussian
import checks.MassMartingales
import checks.MaximumUnion
import checks.MovingWeight
import checks.PathRegular
import checks.RegularConvolution
import checks.SlopeAlongRay
import checks.WindowTransport
import checks.AnalyticWaves
import checks.ContinuousEnd
import checks.FarLocations
import checks.InitialAtomLaw
import checks.LiveCount
import checks.PrefixByMaxima
import checks.RayIntegral
import checks.RemainderIntegral
import checks.RewardSlope
import checks.AnalyticMinimum
import checks.ContinuousExtension
import checks.LinearPerturbation
import checks.LiveStop
import checks.ScoreDerivative
import checks.SplitCost
import checks.WeightedDeficit
import checks.ZeroNormalized
import checks.BeforeLiveStop
import checks.CostDilation
import checks.FullDeficitRate
import checks.NormalizedLevy
import checks.OrderedHorizon
import checks.UndoLogTime
import checks.WeightedVersion
import checks.EffectiveArrival
import checks.ForwardUnit
import checks.HorizonDensity
import checks.ScalarCharge
import checks.EffectiveCounter
import checks.ForwardDeficit
import checks.HorizonClock
import checks.TangentCost
import checks.CompensatedCount
import checks.HorizonReciprocal
import checks.VerticalDerivatives
import checks.CutCompensated
import checks.HorizonDown
import checks.StoppedLeftMass
import checks.VerticalIncrement
import checks.DiscountAtLeft
import checks.HeatLag
import checks.RegularMeanExact
import checks.RootChord
import checks.ChordConvexity
import checks.CutoffDriftIdentity
import checks.RegularPower
import checks.TerminalTransport
import checks.TangentTruncation
import checks.UniformMassTail
import checks.UnitCoefficient
import checks.SmallDifference
import checks.TangentConvex
import checks.NormalFraction
import checks.TruncatedExpectation
import checks.CeilingTime
import checks.LargeRemainder
import checks.ThinKernel
import checks.TickStopping
import checks.CountableOptional
import checks.ThinMeasurable
import checks.ApproximateStop
import checks.ThinMoment
import checks.OptionalLimit
import checks.ThickMoment
import checks.OptionalHistory
import checks.ThinComparison
import checks.StoppedRatioLemma
import checks.CompactIntervalMass
import checks.CompactWindow
import checks.GapBounds
import checks.GapSampling
import checks.GapLaw
import checks.GapRight
import checks.GapFloor
import checks.GapSamplingEvent
import checks.ContinuousQuantile
import checks.CountableEvidence
import checks.CutoffDerivativeLemma
import checks.DifferentEffects
import checks.ExpandingInitialData
import checks.FixedScaleStatement
import checks.ConcreteGapStatement
import checks.FoldedIntegral
import checks.FourBoxTests
import checks.GapIntegrand
import checks.GeneralInnovation
import checks.GroundCoefficient
import checks.HeatStrongOne
import checks.InitialCompactMass
import checks.IntegerGainStatement
import checks.IntegratedRate
import checks.DiracExpansion
import checks.DuhamelRemainder
import checks.DuhamelLimit
import checks.IntensityBand
import checks.BandFloor
import checks.GapMark
import checks.GapRates
import checks.LogJump
import checks.LogMoment
import checks.KernelSlopeGaussian
import checks.CompactHeatSlope
import checks.LowestWeakMode
import checks.MarkDirection
import checks.DirectedIncrement
import checks.HighBySlope
import checks.MarkDecomposition
import checks.MarkPrices
import checks.MarkByCalculus
import checks.LocalCalculation
import checks.BiasRegions
import checks.IntegratedBias
import checks.MarkRegions
import checks.MeasurableGapKernel
import checks.MinorBranches
import checks.NearZeroPower
import checks.OpenComplement
import checks.OrnsteinCoordinate
import checks.NoiseExpansion
import checks.OrnsteinGenerator
import checks.PeakIncludesPoint
import checks.PointSmoothing
import checks.FreeRestartError
import checks.PointDominant
import checks.PowerEnvelope
import checks.LocalStrengthCost
import checks.ProfileDecay
import checks.ProfileFluxEnds
import checks.FluxBySign
import checks.HalfSlopeBarrier
import checks.RandomRestart
import checks.RandomOffset
import checks.RatioDisintegration
import checks.RawPeak
import checks.RecordedCandidateBox
import checks.RegularMassProjection
import checks.FutureOccupation
import checks.ResidualOnCompacts
import checks.LongCompactFloor
import checks.RestartComparison
import checks.PositiveStripError
import checks.RoundedInnovation
import checks.SameArrival
import checks.SamplingDisintegration
import checks.ScaledCost
import checks.PositiveCost
import checks.PointwiseScaledCost
import checks.GapCost
import checks.SmallGap
import checks.ExponentialMoments
import checks.LogRate
import checks.SpaceMarks
import checks.SpatialDrift
import checks.QuadraticRate
import checks.LikelihoodRate
import checks.WeightedMark
import checks.BackgroundDrift
import checks.MovingProfile
import checks.TestDrift
import checks.QuotientMark
import checks.RatioDrift
import checks.ProfileQuotient
import checks.SpatialTest
import checks.QuotientDrift
import checks.Exterior
import checks.ExteriorHeat
import checks.ExteriorBound
import checks.DiffusionWall
import checks.TailScale
import checks.EnvelopeDecay
import checks.FirstContact
import checks.StoppedIntegral
import checks.GapClock
import checks.StoppedRates
import checks.ClockExit
import checks.ContactProbability
import checks.SampleTime
import checks.StartingTail
import checks.ExitProfile
import checks.ExitPrice
import checks.ExitPriceBound
import checks.ExitGrid
import checks.MassExit
import checks.MassClock
import checks.DensityClock
import checks.Observation
import checks.ObservedRates
import checks.ChangedLaw
import checks.StoppingBound
import checks.ClockBarrier
import checks.SpatialGenerator
import checks.FractionOfGap
import checks.NormalizedExterior
import checks.TailAtLaunch
import checks.IntervalDistance
import checks.ClockMarks
import checks.IntegerClock
import checks.ScoreSupport
import checks.SecantCost
import checks.SequenceGapStatement
import checks.ShiftedBarrier
import checks.BarrierReaction
import checks.ShiftedEigenvalues
import checks.LeadingShiftedMode
import checks.ShiftedKernelPowers
import checks.ShiftedKernelLimits
import checks.ShiftedSupersolution
import checks.OffsetComparison
import checks.ShortCompactFloor
import checks.ConstantFloor
import checks.ShortGaussianBounds
import checks.OrnsteinDominatingFunction
import checks.OrnsteinDerivativeInMean
import checks.SmoothStrongOne
import checks.JensenNorms
import checks.JensenDominated
import checks.DeficitStrongOne
import checks.SmoothedSlope
import checks.HeatOnSigned
import checks.SmoothedSlopeL1
import checks.SignedHeatDerivative
import checks.HeatSpaceDerivatives
import checks.HeatSmoothTest
import checks.SpatialKernelSlope
import checks.KernelGradientL1
import checks.SpatialRationalTimes
import checks.SuccessEvent
import checks.ReadSuccess
import checks.SuccessProbability
import checks.SuccessConstants
import checks.RemoveCeiling
import checks.JointEvent
import checks.JointProbability
import checks.FullBandPaths
import checks.FullBandEvent
import checks.ArrivalLaw
import checks.ArrivalBounds
import checks.FirstMoments
import checks.StoppedSeeds
import checks.TwoArrivals
import checks.JointRequirement
import checks.PairCharge
import checks.SecondHistory
import checks.OrderedPairs
import checks.PackingSum
import checks.CountSquare
import checks.SuccessMoments
import checks.UniformTrials
import checks.LiteralSuccess
import checks.LiteralProbability
import checks.GeometricRate
import checks.CountIntegrals
import checks.RealSecondMoment
import checks.UniformRealMoments
import checks.SquaredPositivePart
import checks.JoinedWall
import checks.ComparisonOnInterval
import checks.BarrierLimit
import checks.UniformExterior
import checks.LossWithRadius
import checks.StoppedCell
import checks.DelayedRestart
import checks.StoppedLikelihoodPath
import checks.SeparateBoundaries
import checks.BoundaryDecay
import checks.StrengthContinuity
import checks.SecantExpansion
import checks.BothSecants
import checks.SeriesDerivative
import checks.SecantUpper
import checks.SecantContinuity
import checks.RebasedEvolution
import checks.ResetBounds
import checks.ResetSource
import checks.SmoothStart
import checks.SpatialBound
import checks.LinearSlope
import checks.LinearSourceDerivative
import checks.InteriorDerivative
import checks.InteriorTime
import checks.ClassicalVariation
import checks.VariationTrace
import checks.VariationInitial
import checks.DerivativeUnderState
import checks.DerivativeUnderExpectation
import checks.LaplaceStrength
import checks.VariationGradient
import checks.GaussianGauge
import checks.LogGauge
import checks.LogGenerator
import checks.MeasurableFactor
import checks.IntegrableComparison
import checks.FreeInitialTrace
import checks.RelativeInitialError
import checks.ComparisonAtZero
import checks.InitialPrice
import checks.AbsorbingKernel
import checks.InitialMode
import checks.InitialNorm
import checks.LogScalePrice
import checks.StrictCutoffDeficit
import checks.OrderOfCutoffLimits
import checks.StrictDriftOnSupport
import checks.TableChecksEveryStep
import checks.BoxUpdateRule
import checks.TailRestriction
import checks.TailGeneration
import checks.TailEquality
import checks.StoppedRain
import checks.StoppedBins
import checks.StoppedInsertion
import checks.StateAtStop
import checks.MassClockCap
import checks.StrongRestart
import checks.MarkCode
import checks.MassFromRestart
import checks.MassHeldMean
import checks.HeldMartingale
import checks.ScanDecoder
import checks.MarkStream
import checks.RecoverFirst
import checks.MeasurableScans
import checks.RecordedActivity
import checks.QuietGap
import checks.NextRecorded
import checks.ShiftEveryBin
import checks.RecordedUpdate
import checks.GapStates
import checks.RecordedSteps
import checks.CursorLaw
import checks.NoSkippedMark
import checks.ScanLimit
import checks.ExactScan
import checks.PathFromScans
import checks.ScansBorel
import checks.PrefixRules
import checks.InclusivePrefix
import checks.ScanPredictable
import checks.TailWithRadius
import checks.RelaxationViaBarrier
import checks.ExtensionTest
import checks.EnvelopeCap
import checks.RelativeJump
import checks.GuardProfile
import checks.GuardCore
import checks.GuardWeight
import checks.Damping
import checks.TangentEstimate
import checks.SpatialEntropy
import checks.SquareCarrier
import checks.LogRatio
import checks.RatioEnvelope
import checks.RatioMoment
import checks.LogSpatialDrift
import checks.BackgroundMark
import checks.BackgroundWeight
import checks.BackgroundMoment
import checks.StartingGuard
import checks.MeasureRatio
import checks.StartObservation
import checks.HalfLaw
import checks.HalfBudget
import checks.LogBudget
import checks.StartingLog
import checks.MassLocalization
import checks.StoppedFatou
import checks.DissipativeDrift
import checks.WindowControl
import checks.LogControl
import checks.WindowEstimate
import checks.LocalBalance
import checks.WindowTests
import checks.WindowSlice
import checks.LinearCovariate
import checks.CovarianceIdentity
import checks.RestoreIntensity
import checks.DriftViaCovariance
import checks.LogViaCovariance
import checks.ActiveDrifts
import checks.MeasurableCost
import checks.MeasurableWindow
import checks.WindowVersion
import checks.ObservedIntegral
import checks.ActualWindow
import checks.ActiveWindow
import checks.Average
import checks.TranslatedCost
import checks.ClockCompensator
import checks.CompensatedSquares
import checks.BackgroundSquare
import checks.FullGaussianWall
import checks.RelativeSites
import checks.LinearSurcharge
import checks.SurchargeWeight
import checks.RelativeRate
import checks.RelativeDrift
import checks.MovingRate
import checks.BackwardClock
import checks.ClockPenalty
import checks.ClockIntegral
import checks.WindowFactor
import checks.WindowKernel
import checks.WindowLoss
import checks.WindowLossSlice
import checks.PriorCharge
import checks.Depletion
import checks.CutoffDerivative
import checks.SurvivalDerivative
import checks.ProductDrift
import checks.ProductLoss
import checks.WindowReward
import checks.WindowIncrement
import checks.FinalIncrement
import checks.ExpectedFloor
import checks.WindowFubini
import checks.MeanLoss
import checks.LocalProduct
import checks.ProductAverage
import checks.EndpointTests
import checks.MovingQuotient
import checks.ObservedQuotient
import checks.ActualScreen
import checks.WindowBorel
import checks.BorelCharges
import checks.WindowAgreement
import checks.ObservationVersions
import checks.ActualCosts
import checks.ActualMean
import checks.FixedWindowLimit
import checks.LogarithmicScale
import checks.LowerScale
import checks.BoundedMean
import checks.PaidValue
import checks.LowerLiminf
import checks.MixedPowers
import checks.TransportDensity
import checks.RelativeMass
import checks.RootSlope
import checks.DensityEnergy
import checks.RatioHolder
import checks.NegativePower
import checks.JensenCost
import checks.CostOnSmall
import checks.DivergingCost
import checks.DiscardedMass
import checks.DiscountedMoment
import checks.QualifyingEvent
import checks.WindowTails
import checks.StoppedRatio
import checks.MomentAtWindow
import checks.EventMeasurable
import checks.ChargedMean
import checks.RetainedMean
import checks.ObservedMoment
import checks.SmallUpper
import checks.CostOfRetention
import checks.RetentionBudget
import checks.RetentionCeiling
import checks.ActualMoment
import checks.ActualRetention
import checks.RetainedValue
import checks.LastContradiction
import checks.GrowthViaSampling
import checks.LocalPowers
import checks.LocalLogs
import checks.FiveRates
import checks.ReadableRates
import checks.RateIntegrals
import checks.RateRecord
import checks.RateBounded
import checks.RatePaths
import checks.LikelihoodPath
import checks.LocalScene
import checks.OldLower
import checks.LocalWeight
import checks.LocalPenalty
import checks.LocalRatios
import checks.BoundRatioDrift
import checks.LocalEnvelope
import checks.LogCorrection
import checks.MovingSites
import checks.MovingMarks
import checks.MovingDrifts
import checks.LocalPath
import checks.PathSensors
import checks.FluxIntegral
import checks.FiniteDrift
import checks.StoppedDrift
import checks.WeightedIntegration
import checks.RatioPathCap
import checks.MomentReduction
import checks.MobileEnvelope
import checks.MobileDrift
import checks.MobilePaths
import checks.LossIntegral
import checks.ProductRegular
import checks.DriftReduction
import checks.CenteredSampling
import checks.MeasurableCover
import checks.BranchSelection
import checks.AnalyticPullback
import checks.EventCode
import checks.EventProjection
import checks.ExitProjection
import checks.BeforeExit
import checks.StopEvent
import checks.StopMeasurable
import checks.FinishTime
import checks.SamplingIdentities
import checks.SegmentInnovation
import checks.LastJump
import checks.SegmentJumps
import checks.SegmentAtoms
import checks.OrderedAtoms
import checks.PairedJumps
import checks.BeforeMark
import checks.ScoreJump
import checks.PredictableState
import checks.PreviousState
import checks.PredictableNull
import checks.DensityAtMark
import checks.FieldNull
import checks.Coinciding
import checks.SynchronizedMarks
import checks.TrueMultiplier
import checks.Reading
import checks.WindowReading
import checks.PastLaw
import checks.PartitionTally
import checks.TallyLimit
import checks.BoundedTransfer
import checks.TallyTruncation
import checks.TransportBox
import checks.BoxBalance
import checks.BalanceTransfer
import checks.FiberHistory
import checks.PredictableGap
import checks.PredictableFactor
import checks.IntensityVersion
import checks.FullTally
import checks.JacobianClock
import checks.ClockIntensity
import checks.QuadraticCells
import checks.DistinctCells
import checks.AtomPartition
import checks.AtomicLower
import checks.MarkClock
import checks.TestAlgebra
import checks.IntervalBalance
import checks.ExpectedRemainder
import checks.PastWeights
import checks.LimitClaim
import checks.AffineClaims
import checks.SignedCost
import checks.PositiveAtJumps
import checks.SqueezeClaims
import checks.RegularTrack
import checks.EdgeLaws
import checks.SampledWeights
import checks.GridBills
import checks.LinearEdges
import checks.TrackMaps
import checks.EnergyIdentity
import checks.SignedWeights
import checks.RemainderCost
import checks.DriftChain
import checks.QuadraticChain
import checks.ConstantTrack
import checks.ProductBounds
import checks.ProductLaw
import checks.AffineLaw
import checks.BeforeSection
import checks.HistoryDensity
import checks.PredictableIntegral
import checks.SignedDensity
import checks.DensityShift
import checks.BoundedVersion
import checks.ShiftedCosts
import checks.TransferMean
import checks.TransferProcess
import checks.MarkIdentity
import checks.ShiftCriterion
import checks.CutoffGate
import checks.RoundedSample
import checks.HitOnGrid
import checks.PastHit
import checks.HeldTrace
import checks.AliveBefore
import checks.AliveSum
import checks.StopMean
import checks.StopProcess
import checks.ConditionalWeight
import checks.FeeRate
import checks.UnitPulse
import checks.SpeedLaw
import checks.FromSpeed
import checks.TransitTest
import checks.TransitTrace
import checks.TransitImpulse
import checks.SingleGenerator
import checks.SquareImpulse
import checks.DensityOnClock
import checks.TransitEnergy
import checks.TransitMean
import checks.ConeProcess
import checks.GapProcess
import checks.RealMultiplier
import checks.FiberShift
import checks.IncreasingLaw
import checks.IntervalEvent
import checks.CountedDrift
import checks.MarkedAmounts
import checks.CollectedSides
import checks.ReceiptsSum
import checks.EarlierCount
import checks.CountingProcess
import checks.CountCut
import checks.CountEnergy
import checks.LogRebate
import checks.CoupledMultiplier
import checks.TransferPointRule
import checks.GapModel
import checks.FiniteCorrection
import checks.OriginalMarks
import checks.FiberModel
import checks.RelativePath
import checks.RatioSides
import checks.SignedSides
import checks.SignedJumps
import checks.GuardCut
import checks.Shield
import checks.ShieldSequence
import checks.GuardedRatio
import checks.RatioTrace
import checks.ClippedSlope
import checks.LogVariation
import checks.RatioTaylor
import checks.RelativeError
import checks.RelativeControl
import checks.RatioProcess
import checks.ChangeFee
import checks.RevisedLog
import checks.StoppedSignature
import checks.ExponentialCosts
import checks.UnaryRule
import checks.ExponentialRule
import checks.GridSequence
import checks.SequenceTrace
import checks.ExhaustValues
import checks.BudgetAtEnd
import checks.MeanLimit
import checks.ProcessLimit
import checks.LocalFamily
import checks.FamilyJumps
import checks.FamilyLaw
import checks.GlobalLikelihood
import checks.TerminalWeight
import checks.MartingaleHistory
import checks.LikelihoodSides
import checks.LocalTilt
import checks.TiltedPast
import checks.SecondTilt
import checks.ActiveIntensity
import checks.ReclockLog
import checks.ClockedDensity
import checks.MarkedProfile
import checks.JointTally
import checks.JointSignature
import checks.WeightedLaw
import checks.WeightedSections
import checks.WeightedDensity
import checks.WeightedProduct
import checks.SampleMixture
import checks.JointPathLimits
import checks.JointPathJump
import checks.SiteSignature
import checks.SiteDecrease
import checks.AdmissibleClock
import checks.ClockedPaths
import checks.RationalDebut
import checks.KnownEvent
import checks.PastProjection
import checks.InverseClock
import checks.TouchBefore
import checks.PastContact
import checks.RestrictedState
import checks.RestrictedTrack
import checks.KnownRates
import checks.PastCost
import checks.ContactEvent
import checks.PhysicalCutoff
import checks.StoppedFiber
import checks.VariableTally
import checks.SampledTracks
import checks.StoppedReading
import checks.StoppedMixture
import checks.ConstructedTilt
import checks.IntegratedPath
import checks.SquarePrimitive
import checks.RateTrace
import checks.BuiltProcess
import checks.EarnedMark
import checks.SquareFatou
import checks.SquareConvergence
import checks.PairNorm
import checks.JumpConvergence
import checks.PairLimit
import checks.TerminalIntegral
import checks.RestrictedRate
import checks.ContinuousGuard
import checks.CompensatedEnd
import checks.CompensatedIsometry
import checks.LocalTerminal
import checks.LikelihoodDrift
import checks.LikelihoodIsometry
import checks.LogAtFloor
import checks.LogClipError
import checks.ClippedProcess
import checks.CompensatedTail
import checks.LocalGapProcess
import checks.DebitConvergence
import checks.CompensatingLog
import checks.LogOnBand
import checks.FloorIntegral
import checks.LocalLogIntegral
import checks.GapLogIsometry
import checks.ClockInterval
import checks.ClockedFee
import checks.ClockedBudget
import checks.PaidEnergy
import checks.LogCoefficients
import checks.PanelValues
import checks.InstantRates
import checks.PathRates
import checks.RecordFees
import checks.GapNormalization
import checks.CenterEnergy
import checks.PositiveWeights
import checks.SlicedAccount
import checks.PositiveMean
import checks.ExpectedLoss
import checks.LossFatou
import checks.MarkedCost
import checks.LowerLoss
import checks.TimeReserve
import checks.OvershootReserve
import checks.SavedCost
import checks.SavedMesh
import checks.PureControl
import checks.ClippedLoss
import checks.AccountedLoss
import checks.GuardedMaximal
import checks.MarkSumGuard
import checks.GuardedMarkBound
import checks.MarkClipping
import checks.MixtureEventBound
import checks.PayingTwoSigns
import checks.FiniteClipIntegral
import checks.SignedMarkIntegral
import checks.FiniteLogBoxes
import checks.FiniteCompensator
import checks.CompensatedLogBoxes
import checks.CompensatedBoxLimit
import checks.CombinedDriftLimit
import checks.LocalCombinedDrift
import checks.LogExpansion
import checks.PairOfLogLimits
import checks.PassingSquareMeans
import checks.IsometryViaBoxes
import checks.BothBoxVariances
import checks.LogSumsAtCenter
import checks.CenterIsometries
import checks.AlmostEveryCenter
import checks.ReadingStopRates
import checks.MixtureNorm
import checks.JointIsometries
import checks.VerifiedTilt
import checks.FourMeans
import checks.SignedPanel
import checks.SignedRoll
import checks.IntegralParts
import checks.SignedBalance
import checks.LastReceipt
import checks.TaggedFees
import checks.TestAtStop
import checks.PanelDifference
import checks.ClockedTest
import checks.StoppedLaw
import checks.TerminalResidual
import checks.BoundResidual
import checks.ResidualMean
import checks.ClockMean
import checks.MixStopped
import checks.StoppedProduct
import checks.SmoothExtension
import checks.ExtendedStop
import checks.ReciprocalBounds
import checks.LogAndInverse
import checks.RatesProcess
import checks.ShockIntegral
import checks.IntegratedEvaluation
import checks.ExponentialRate
import checks.LocalRate
import checks.ShortTrace
import checks.ShortShift
import checks.TiltedTransit
import checks.SignedTests
import checks.LinearTest
import checks.SmoothBell
import checks.BellHeat
import checks.BellEvolution
import checks.ScaledField
import checks.BellFlow
import checks.BellTransit
import checks.BlendTransit
import checks.ProfileTransit
import checks.SpatialTransit
import checks.DriftData
import checks.ActualRate
import checks.SitesOnPath
import checks.LinearRates
import checks.RatioKernel
import checks.RatioInput
import checks.RatioJump
import checks.ActualPiRate
import checks.RatesOnPath
import checks.BeforeHeight
import checks.CappedTests
import checks.StoppedSpatial
import checks.HeightEvent
import checks.HeightStop
import checks.TestsAtHeight
import checks.ControlCharges
import checks.MixtureMean
import checks.WindowPaths
import checks.UnitMean
import checks.FirstTwoMeans
import checks.ReadPositive
import checks.JointSensors
import checks.WindowReads
import checks.MeasurableMeans
import checks.CenteredSections
import checks.TwoJointMeans
import checks.VerifiedDrift
import checks.WindowReduction
import checks.TimedRates
import checks.TimedLaw
import checks.SpanRate
import checks.SpanIntegration
import checks.WeightRule
import checks.DiscountRule
import checks.FadeSpeed
import checks.SurvivalRule
import checks.CostConversion
import checks.SpanMultiplier
import checks.WeightLift
import checks.MultiplierFee
import checks.GatePayment
import checks.GatedMean
import checks.WindowPayments
import checks.SafeReward
import checks.GatedSpan
import checks.PriorJ
import checks.GateFlag
import checks.WindowDay
import checks.DailyTests
import checks.PiTrack
import checks.DiscountCenter
import checks.ReadGate
import checks.ReadWeight
import checks.ReadIncrements
import checks.DiscountSections
import checks.VerifiedDiscount
import checks.ProductReduction
import checks.RescaledData
import checks.ZoomSolution
import checks.JointTesting
import checks.JointTest
import checks.StreamTransit
import checks.RelativeCharge
import checks.RelativePanel
import checks.MobileLaw
import checks.StreamRate
import checks.SafeIntegral
import checks.StreamTrack
import checks.SafeStream
import checks.RewardCenter
import checks.RewardBound
import checks.RewardFloor
import checks.MobileRead
import checks.VerifiedReward
import checks.VerifiedChange
import checks.SamplingGain
import checks.ExplicitChange
import checks.PathAverages
import checks.VerifiedLower
import checks.GainBySampling
import checks.RealizedDrift
import checks.RealizedMoving
import checks.RealizedFixed
import checks.JointDrifts
import checks.LogLimitsOnSample
import checks.ProbabilityOfMaximum
import checks.ContinuousStoppedDrift
import checks.LogAtEarlierStops
import checks.LogResidualPaths
import checks.LogMaximalBounds
import checks.ClockMaxima
import checks.AllClockReadings
import checks.ProjectedCrossings
import checks.InteriorLogReading
import checks.ReadAllPartialDrifts
import checks.MeasurableMaxima
import checks.TenComparison
import checks.TiltedSupersolution
import checks.ScaledComparison
import checks.AbsorptionLipschitz
import checks.AbsorptionSecant
import checks.AbsorptionDifference
import checks.LaplaceInitialBound
import checks.LaplaceInitialDerivative
import checks.BackwardHeatRegularity
import checks.BackwardBoundedTest
import checks.TimeChangedMartingale
import checks.InnerClock
import checks.LikelihoodOnClock
import checks.TiltMartingales
import checks.TotalScalePrice
import checks.RemovePotential
import checks.ComparisonOnTimes
import checks.OmittingLocalTests
import checks.SeparatedScaleTails
import checks.BothLogTails
import checks.TransferScans
import checks.CutByScans
import checks.BothStreams
import checks.OrderAtMark
import checks.MergedComparison
import checks.RecursiveCutoff
import checks.RecordedEquationLaw
import checks.TrialExtension
import checks.MeasurableJoins
import checks.FiniteTrialEnergy
import checks.TrialVariation
import checks.OrderedSlopes
import checks.StrictByVariation
import checks.SlopeComparisonLemma
import checks.TrialWeakDerivative
import checks.JoinedPairings
import checks.JoinedTests
import checks.JoinedDerivative
import checks.JoinCharges
import checks.TrialPotentialTerm
import checks.GaussianLocalSign
import checks.PositiveDistribution
import checks.PositiveGroundPairing
import checks.TruncatedQuotient
import checks.TrialsFromSign
import checks.PolynomialTailSign
import checks.TableByPairing
import checks.TruncatedTerminal
import checks.TwoMaximalPrices
import checks.JointMaxima
import checks.ExceptionalMaxima
import checks.UniformBand
import checks.BandPushforward
import checks.CandidateSkeleton
import checks.SingleBandFactor
import checks.ConditionalInsertion
import checks.PercentileCondition
import checks.ErasedPointLaw
import checks.MarkRectangles
import checks.UniformCheckStatement
import checks.SameDataStatement
import checks.UniformPointSource
import checks.MixedPointMass
import checks.TruncatedBackground
import checks.MixedTruncation
import checks.HalfTimePointBound
import checks.BarrierComparison
import checks.TrialTrajectories
import checks.LowerPointComparison
import checks.LimitingAmplitude
import checks.PointSourceBarriers
import checks.PowerComparison
import checks.UniformProfileDecay
import checks.UniformProfileSlopes
import checks.JointParameterLimit
import checks.TestsDecay
import checks.DecayStability
import checks.GaussianThreeTests
import checks.ProfileRegularity
import checks.GaussianScreen
import checks.ScreenedGenerator
import checks.ScreenedTransport
import checks.AllThreeScreens
import checks.ScreenedSquaredJumps
import checks.SpatialCutoffLimits
import checks.SpatialBounds
import checks.SpatialAlongClock
import checks.UniformDerivativeControl
import checks.UniformFirstDerivative
import checks.ProfileParameterC2
import checks.LimitReflection
import checks.BareProfile
import checks.PairWeightBound
import checks.ProfileDrift
import checks.BoundedMonotoneDrift
import checks.GaussianProfileUniqueness
import checks.UniformResponse
import checks.UnitKernelCost
import checks.FinitePulseFloor
import checks.UnmarkedInformation
import checks.ConditionalPercentiles
import checks.HalfPeriod
import checks.MaskProduct
import checks.TurnByConditioning
import checks.RankedEvents
import checks.AreaDisplacement
import checks.InvisibleTurn
import checks.MoveEvent
import checks.BadEventMass
import checks.LargeMarks
import checks.NoiseApproximation
import checks.CutoffGap
import checks.AreaLimit
import checks.SeparationViaArea
import checks.SecondProof
import checks.CoarseRestriction
import checks.ConditionalAllThresholds
import checks.SameDecision
import checks.UniformOnAcceptance
import checks.EffectiveBand
import checks.EffectivePair
import checks.EffectiveTrigger
import checks.UpperMehler
import checks.EndpointsByProjection
import checks.TerminalLower
import checks.BoundedReading
import checks.FinalObservation
import checks.NormalizedVector
import checks.ObservationIdentity
import checks.TerminalChanges
import checks.ObservedChanges
import checks.DerivativeScalePrice
import checks.SmallTestPair
import checks.EarlyProfile
import checks.RateIncrement
import checks.WeightedDifference
import checks.LateObservation
import checks.LogWindow
import checks.WindowBounds
import checks.SeparatedEvolution
import checks.OmitLeft
import checks.OmitRight
import checks.TwoTails
import checks.UniformTailLemma
import checks.UniformSupremum
import checks.EscapingGaussian
import checks.EscapingHeat
import checks.EscapingPotential
import checks.DeviationNorm
import checks.ExactLogCost
import checks.IntegratedDeviation
import checks.IntegralRankOne
import checks.MiddleIntegral
import checks.IntegratedWindow
import checks.DeviationEnvelope
import checks.MiddleRank
import checks.ProjectionFactors
import checks.LeadingProduct
import checks.PairedTerminals
import checks.TerminalMinor
import checks.TiltFactor
import checks.TotalFromDerivative
import checks.DampedRatio
import checks.ExponentialEffect
import checks.DampedMinor
import checks.SeparatedCovariance
import checks.CloseCovariance
import checks.TwoScaleBound
import checks.EntranceDamping
import checks.EntranceByDerivative
import checks.MixByProjection
import checks.ProjectedMixing
import checks.TerminalStrip
import checks.TerminalSuppression
import checks.DistantTerminal
import checks.TotalRectangle
import checks.LargeParameterBox
import checks.VariableThreshold
import checks.DominatedPieces
import checks.HighMarkBudget
import checks.MarkBudgets
import checks.ExpectedJumpCosts
import checks.WeakDerivativeIntegral
import checks.WeakDerivativeProducts
import checks.GaussianByParts
import checks.GaussianTestPairs
import checks.TestSubspace
import checks.PolarDerivative
import checks.GaussianGraphInclusion
import checks.GaussianGraphEquality
import checks.SimultaneousApproximation
import checks.GaussianTestSeparation
import checks.BoundedPotential
import checks.GaussianQuadraticForm
import checks.FormCost
import checks.GaussianOperatorGraph
import checks.GeneratorCoreAction
import checks.ShiftedGaussianForm
import checks.AdjointRelation
import checks.RealizedOperator
import checks.CrossFormIdentity
import checks.SpatialMomentOnTests
import checks.SpatialMomentLimit
import checks.WeakOperatorEquivalence
import checks.StableKilledOperator
import checks.GroundInDomain
import checks.RealizedGroundState
import checks.ProfileEnergyPair
import checks.BaseModeInDomain
import checks.OddModeInDomain
import checks.SquareRootDensity
import checks.GaussianGaugeNorm
import checks.ChangeOfHilbertSpace
import checks.GaussianUnitary
import checks.GraphSpatialMoment
import checks.GaussianProductRule
import checks.OscillatorFormDomain
import checks.WeightedDivergence
import checks.OscillatorRewriting
import checks.SchrodingerGraph
import checks.OperatorConjugation
import checks.HilbertSelection
import checks.OscillatorRepresentative
import checks.OscillatorEstimates
import checks.LocalACBound
import checks.OscillatorTest
import checks.OscillatorAction
import checks.ShiftedBall
import checks.PointEvaluation
import checks.CompactIntervalEstimate
import checks.RellichEstimate
import checks.CompactShiftedBall
import checks.DoubleWeakDerivative
import checks.SecondRepresentative
import checks.ConvexIntegrable
import checks.NoNegativeStates
import checks.ShiftedOscillatorEquation
import checks.CoreRange
import checks.DenseShiftedRange
import checks.OperatorCore
import checks.StableOperatorCore
import checks.StrengthEvolution
import checks.LogDerivativeBound
import checks.GaussianL2Limit
import checks.StrongLogEvolution
import checks.LogSpatialFields
import checks.ContinuousForcing
import checks.CompactTestWronskian
import checks.TestAdjoint
import checks.ClassicalDomain
import checks.ModalDynamics
import checks.ModalVariation
import checks.RemainderModulus
import checks.ContinuousErrorNorm
import checks.SpectralDissipation
import checks.EnergyEvolution
import checks.UniformDeficit
import checks.ErrorVanishes
import checks.WeightedDuality
import checks.FirstRate
import checks.FirstSmoothing
import checks.SecondRate
import checks.ArbitraryLag
import checks.ProfileFlow
import checks.FreeKernelNorm
import checks.FinalSmoothing
import checks.OptimalGaussian
import checks.DeficitByEnergy
import checks.IndependentSpectrum
import checks.GroundRepresentative
import checks.GeometricProof
import checks.BothProof
import checks.JumpDirection
import checks.JumpTerms
import checks.JumpAverages
import checks.JumpProof
import checks.LowSum
import checks.LowProof
import checks.ShiftedWeight
import checks.BracketOrder
import checks.CompensatorIntegral
import checks.GeometricIntegrals
import checks.GaussianProfiles
import checks.EigenFlux
import checks.PotentialOnTail
import checks.GroundMinimum
import checks.GaussianTails
import checks.DensityDerivatives
import checks.DensityGaussianDecay
import checks.BackwardKernel
import checks.BackwardPair
import checks.MassExitLemma
import checks.OpenAlarm
import checks.RationalExit
import checks.AlarmBoundary
import checks.CappedExit
import checks.LeftMass
import checks.PairExitTime
import checks.PairExitExact
import checks.ShiftedVariation
import checks.StoppedCost
import checks.HaltPairReading
import checks.PerturbedInputs
import checks.LinearizedGenerator
import checks.RightHaltGrid
import checks.HaltGridIncrement
import checks.LaplaceDirection
import checks.ConditionalRemainder
import checks.DiscountedTests
import checks.HaltGridLimit
import checks.MixedConditional
import checks.FirstExceedance
import checks.CrossingBoundary
import checks.DetectionTime
import checks.JensenExpectation
import checks.UpwardByJensen
import checks.SamplingParameters
import checks.ScaledStates
import checks.AbsorbingCone
import checks.GapOptional
import checks.OptionalWeights
import checks.ScaledLevy
import checks.ExactExitClock
import checks.CrossingWeights
import checks.PricesMeasurable
import checks.WeightSampling
import checks.StoppedCenter
import checks.ExitFirstInequality
import checks.TimeAfterExit
import checks.SpatialExitSlice
import checks.CenterTimeBound
import checks.ExitSecondInequality
import checks.ExactMassExit
import checks.ExitDecay
import checks.SamplingAtStopping
import checks.VerifiedOptionalStop
import checks.EntropyConstants
import checks.LogBox
import checks.SmallLogJumps
import checks.MixedMajorant
import checks.MixedExact
import checks.MarkMajorization
import checks.BracketComponents
import checks.JointSpaceSlope
import checks.MovingEvaluation
import checks.SimilarityDerivatives
import checks.SimilarityEquation
import checks.ReverseSimilarity
import checks.SurchargeEquivalence
import checks.LeakViaFraction
import checks.WindowMass
import checks.AdmittedWindows
import checks.ProbabilityOfEntry
import checks.QuarterEntry
import checks.LowerByStopping
import checks.WindowBills
import checks.BillAverage
import checks.ObservedBill
import checks.EarlierStops
import checks.ConditionalDiscount
import checks.StateAtRandomTime
import checks.CostAtClock
import checks.StoppedDiscount
import checks.ObservableQuotient
import checks.DiscountDominance
import checks.WindowOrder
import checks.WindowSuper
import checks.MeasurableExit
import checks.LimitDiscount
import checks.FiberSuper
import checks.KilledWeight
import checks.PiSupermartingale
import checks.MixtureCharge
import checks.SuperBudget
import checks.BoundedAccount
import checks.JointAccount
import checks.MomentByStopping
import checks.RetentionByStopping
import checks.ExactEnergy
import checks.RatioAtScale
import checks.PositiveBroad
import checks.RatioChain
import checks.TransportTests
import checks.InverseProfile
import checks.JensenAsWritten
import checks.EnergyAndJensen
import checks.RatioAlongPaths
import checks.CostByDensity
import checks.CostAtEvent
import checks.FullWindowCost
import checks.LastPower
import checks.FixedCostLimit
import checks.StopToInterval
import checks.StoppedGain
import checks.SecantOfPower
import checks.DominatedSecant
import checks.JointEnergyRise
import checks.BoundedMassTest
import checks.MassWeightedRate
import checks.InclinedLimit
import checks.ConstantPerturbation
import checks.PerturbedValues
import checks.ClockPerturbation
import checks.JointDrift
import checks.DensityInteraction
import checks.CrossCost
import checks.NormalizedDrift
import checks.MeasurableDrift
import checks.ShiftedRateBound
import checks.ConditionalRate
import checks.ControlledObservation
import checks.ObservationWindows
import checks.BoundedCompensator
import checks.CurveIncrement
import checks.ProductOnPast
import checks.NoiseLaw
import checks.SquaredNoise
import checks.BracketBalance
import checks.CompensateDrift
import checks.NoiseBracket
import checks.WeightedCross
import checks.NoiseCross
import checks.SignalWave
import checks.ScreenFlow
import checks.ScreenSignal
import checks.ScreenEndpoints
import checks.MovingHeatScreen
import checks.HeatLeftLimit
import checks.LeftCapital
import checks.DriftScaling
import checks.ScreenRateIdentity
import checks.PositiveBracket
import checks.PredictablePrimitive
import checks.ScreenBracket
import checks.ScreenMartingale
import checks.ScaleDecay
import checks.ActualLikelihoodBound
import checks.ExactScaledCost
import checks.IntegerGain
import checks.EveryLargeInteger
import checks.OneMaskInnovation
import checks.MaskIncrements
import checks.FiniteExceptionalTimes
import checks.DriftIsContinuous
import checks.DriftBeforeExit
import checks.DriftOverIntervals
import checks.IntegratedConditionalMass
import checks.ConditionalNetIntegral
import checks.ForecastWithMartingale
import checks.ClippingByCompensation
import checks.MaskNoisePace
import checks.DisjointMartingales
import checks.PotentialTails
import checks.RatioUnderDenominator
import checks.QuotientMartingale
import checks.NormalizeLaplace
import checks.LaplaceMarkShift
import checks.DenominatorTilt
import checks.RelativeWithoutSurcharge
import checks.SecondOnClock
import checks.BoundByBracket
import checks.NoiseCovariance
import checks.NoiseVariance
import checks.NoisePrefix
import checks.ScreenAllPrefixes
import checks.RadiusConditional
import checks.RadiusMoments
import checks.RadiusCovariance
import checks.RadiusPrefixVariance
import checks.DeficitRate
import checks.CostOfExceptions
import checks.ExceptionalByBracket
import checks.SingleMassExit
import checks.CutoffLevel
import checks.FirstAboveBudget
import checks.LevelSequence
import checks.LocalizeAtMass
import checks.HaltedCharge
import checks.ChargeRight
import checks.ChargeAllTimes
import checks.ChargeStopped
import checks.ChargeConditional
import checks.LocalizedBudget
import checks.StoppedClock
import checks.ExpectedStoppedMass
import checks.NoExplosionBound
import checks.JumpSequence
import checks.FatouHeatInput
import checks.FatouTail
import checks.IntegrableRegularPeak
import checks.RemoveJumpStops
import checks.StepByDrift
import checks.TiltInClock
import checks.RelativeClockValue
import checks.ExactRatioLaw
import checks.TrialGround
import checks.RayleighStability
import checks.CertificateByPairing
import checks.SpectrumByEnergy
import checks.DirectAtomData
import checks.RealAtomLimit
import checks.InfiniteGapNorm
import checks.LowDensityChain
import checks.DensityByGap
import checks.FreeHeatDerivative
import checks.ContactQuadratic
import checks.ContactMinorant
import checks.FreeHeatClassical
import checks.GaussianInitial
import checks.SpectralInterface
import checks.ComparisonCosts
import checks.TwoPairings
import checks.StrictLower
import checks.StrictEnergy
import checks.ComparisonLoss
import checks.RayMartingale
import checks.RayIdentity
import checks.RemovingExit
import checks.RayTrace
import checks.DualTransit
import checks.FourSquares
import checks.EdgeEstimate
import checks.MaskedPair
import checks.MarkedBalance
import checks.LossAtMark
import checks.ActualMarks
import checks.MarksLimit
import checks.SumOverTimes
import checks.CollectedLoss
import checks.AugmentedValue
import checks.AugmentedMartingale
import checks.StoppedAugmentation
import checks.SummableJumps
import checks.FullJumpSum
import checks.RightLossLimit
import checks.RestrictedJumpSum
import checks.UnshiftedLoss
import checks.ScaledRay
import checks.ScaledJump
import checks.UnshiftedCharge
import checks.RayCompensation
import checks.PredictableCharge
import checks.RadialCost
import checks.ConditionalCompensation
import checks.StartUniform
import checks.ObservedHeatJump
import checks.RadialTonelli
import checks.HeatChargeRate
import checks.TonelliBound
import checks.FixedCharge
import checks.LogMomentChain
import checks.FiniteCharge
import checks.ChargeMartingale
import checks.GenuineCompensator
import checks.Subheat
import checks.QuadraticCorrection
import checks.SinkFatou
import checks.FirstOrderLoss
import checks.SinkAtPoint
import checks.FreeEnergy
import checks.EnergyDifference
import checks.GaussianAbsorption
import checks.SinkRate
import checks.GradientLoss
import checks.EnergySlope
import checks.SpatialEnvelope
import checks.GaussianDilation
import checks.GaussianContinuity
import checks.DiniEnergy
import checks.DilationEnergy
import checks.MassEnergy
import checks.LastLogUnit
import checks.LogPotential
import checks.TimeMultiplier
import checks.AbsorbPerturbation
import checks.PerturbedBounds
import checks.PhysicalBound
import checks.LinearByEnergy
import checks.InteriorHeatKernel
import checks.BorelConvolution
import checks.PointCoefficient
import checks.LinearDuhamel
import checks.TrueMassByTail
import checks.UncappedVariation
import checks.BracketSplit
import checks.UniformEvolution
import checks.PositiveGradient
import checks.PointGradient
import checks.PointBarrier
import checks.PointRatio
import checks.InteriorRestart
import checks.GuardedDerivative
import checks.KillingClassical
import checks.ComparisonFlow
import checks.LogFlow
import checks.AbsorptionGenerator
import checks.MaximumCorrection
import checks.NormalizedSmoothing
import checks.ActualComparison
import checks.UniformComparison
import checks.LinearByComparison
import checks.ComparisonAtCenter
import checks.JointLinearWidth
import checks.JointFinalPower
import checks.WindowSupremum
import checks.WindowPowers
import checks.WindowProbability
import checks.ExpQuotient
import checks.AverageMonotone
import checks.AverageFromQuotient
import checks.EarlyAverage
import checks.PositiveAverage
import checks.VanishingPotential
import checks.VariationAfterRestart
import checks.ShiftedVariationLimit
import checks.ConditionalProductStep
import checks.RunningProductGrid
import checks.ReadHaltedPair
import checks.LocalProductComparison
import checks.LocalSupermartingale
import checks.RemoveProductCap
import checks.PairProductFatou
import checks.LivePairEstimate
import checks.PairSupermartingale
import checks.AllAgesProduct
import checks.PathVariation
import checks.AgainstContinuousPaths
import checks.RightAndLeftLimits
import checks.OrthogonalMartingale
import checks.StoppedPairCalculus
import checks.PairSurvival
import checks.ConditionalSurvivingProduct
import checks.JointAtPause
import checks.ThreeQuarters
import checks.SuccessAtPause
import checks.AfterBothMarks
import checks.TerminalMassConditional
import checks.ReturnToSecondMark
import checks.TwoCurvesPause
import checks.JointSuccessChain
import checks.MeasurablePairSurvival
import checks.PauseWithParameters
import checks.MarkedPause
import checks.BothTimeCases
import checks.ChargeViaExit
import checks.TestJointExit
import checks.RankFiltration
import checks.CandidatesByTime
import checks.CandidateClock
import checks.CandidateClockValue
import checks.PickThroughTime
import checks.CompletedRankClock
import checks.RankTrace
import checks.CompleteTrace
import checks.CandidateShell
import checks.RankEvents
import checks.RankEventsKnown
import checks.BothInShell
import checks.RankedReading
import checks.MassAtSecondRank
import checks.TwoMarkProduct
import checks.RestartedPairTests
import checks.PairInsertionTest
import checks.DoublePick
import checks.SelectedInsertion
import checks.TestsAtRanks
import checks.TwoMassReadings
import checks.OptionalComparisonAtRanks
import checks.InsertedProduct
import checks.MarkedFutureBounds
import checks.ShortIntervalAtRanks
import checks.OrderAtRanks
import checks.RankedValues
import checks.RankedNonnegative
import checks.RankMomentComparison
import checks.ConditionAtRank
import checks.OneAcceptedRank
import checks.RankIntegrals
import checks.RankedStopIntegrable
import checks.ConditionalRankIdentity
import checks.RankedOptionalChain
import checks.RankedConditionalEvents
import checks.ShortConditionalRanks
import checks.SimultaneousRanks
import checks.SingleInsertionHistory
import checks.SingleRankCharges
import checks.SingleRankReading
import checks.AcceptedMassReading
import checks.SingleRankConditional
import checks.AllRealAges
import checks.ConditionalNecessaryEvent
import checks.FutureAfterCandidate
import checks.FutureAfterHistory
import checks.CandidateIndependence
import checks.LateSuccessLevel
import checks.RatesAtSecond
import checks.LongCaseRanks
import checks.FiniteCandidateHistory
import checks.ActualCandidateFuture
import checks.ChargesAtArrival
import checks.CasesAtRanks
import checks.AllRankHistories
import checks.IntegrateSimultaneous
import checks.SelectedNearRank
import checks.PackedRankRow
import checks.RankWeightTonelli
import checks.ClassProbabilitySum
import checks.LaterClassSum
import checks.RankedDistancePartition
import checks.SquareByRank
import checks.ClassTonelli
import checks.AllRankPayments
import checks.IntegrateFirstRank
import checks.SummingClasses
import checks.RealRankIntegrals
import checks.SecondMomentByRank
import checks.BadCountIntegral
import checks.SimultaneousDisplacement
import checks.SingleMarkChange
import checks.InvolutionAtRanks
import checks.ExactTurnAtAllRanks
import checks.DeviationChain
import checks.RankDeviationProbability
import checks.SuccessAtEveryAge
import checks.FullArrivalEstimates
import checks.LiteralCount
import checks.LiteralMoments
import checks.EstimatesAtOneCutoff
import checks.WeightedTruncation
import checks.HalfWeight
import checks.DensityPointBox
import checks.SmallPointProjection
import checks.WidthHessian
import checks.NormalVariation
import checks.GradientVariation
import checks.ShiftedScore
import checks.ScoreHessian
import checks.ScoreBounds
import checks.SegmentGradient
import checks.QuadraticJump
import checks.JumpByHessian
import checks.LawByHessian
import checks.CharacteristicHessian
import checks.DriftMajorant
import checks.OffsetWithDrift
import checks.PriceByHessian
import checks.SetupHessian
import checks.FluxSubinterval
import checks.DifferentiatedBalance
import checks.PhysicalDerivative
import checks.ClosedHeatContinuity
import checks.DifferentiateDeficit
import checks.HeatByDerivatives
import checks.HeatByIntegration
import checks.ZeroAverage
import checks.WindowUniform
import checks.AverageByComparison
import checks.DensityInterface
import checks.BandThree
import checks.HeatBandDirect
import checks.SmallWindowChain
import checks.SumBandDirect
import checks.LowerSeriesChain
import checks.UpperSeriesChain
import checks.DensityBands
import checks.SmallAverage
import checks.NeighborScale
import checks.ProfileCostBound
import checks.ExceptionalRegions
import checks.StrictControl
import checks.StrictAverage
import checks.ThinZone
import checks.ThinAverage
import checks.ThinDistribution
import checks.DustIntegral
import checks.TwoPowerTails
import checks.ThresholdIntegral
import checks.IntegratedCutoffs
import checks.HeatLayer
import checks.SourceLayers
import checks.LayerBound
import checks.ComparableScales
import checks.GeometricAlternatives
import checks.SharpScaling
import checks.ComparisonScales
import checks.ComparableRate
import checks.LogarithmicDensity
import checks.ComparableCap
import checks.ShortScales
import checks.IntegratedComparison
import checks.CriticalLimit
import checks.AsymptoticByJumps
import checks.AverageByCalculus
import checks.FluxByCalculus
import checks.HeatFlux
import checks.HeatIdentityProof
import checks.PriceOrder
import checks.PartialDerivatives
import checks.RegularizationRate
import checks.DampingMass
import checks.EndpointMass
import checks.EndpointComparison
import checks.MovingSource
import checks.ClosedMovingSource
import checks.SmoothTests
import checks.GridSource
import checks.TimeTests
import checks.BackwardStochasticTest
import checks.LayerAlternatives
import checks.CommonHeatNoise
import checks.WeakTerminal
import checks.RegularWeak
import checks.TimeMassWeight
import checks.HolderGeneral
import checks.SpaceTimeMass
import checks.HeatInputCost
import checks.HeatTerminalBound
import checks.HeatPowerMass
import checks.SpatialPowerWeight
import checks.TruncatedHeat
import checks.IntegratedHeatInput
import checks.WeightedHolder
import checks.WindowConvolution
import checks.WindowEnergy
import checks.FirstMomentProfile
import checks.ShiftedConvolution
import checks.WindowLp
import checks.ConvolutionPower
import checks.InitialScoreBound
import checks.ShiftMeasurable
import checks.TranslationContinuity
import checks.TonelliConvolution
import checks.UniformShortTime
import checks.InputTransfer
import checks.LayerAbsorption
import checks.FixedHeatEquation
import checks.FixedHeatPower
import checks.IdentityByIntegration
import checks.JumpByCalculus
import checks.SignedTimeTest
import checks.SignedCurveEvaluation
import checks.SignedTestShift
import checks.SignedShiftIdentity
import checks.SignedCurveIntegral
import checks.MovingEvaluationBound
import checks.MovingJointContinuity
import checks.MovingDriftPrimitive
import checks.SignedTestProcess
import checks.FullMovingIntegral
import checks.StaticInput
import checks.FixedJumpPredictable
import checks.FixedJumpBound
import checks.ClippedMartingale
import checks.SplitJumpCost
import checks.CompensatedSplit
import checks.FixedCompensatedJump
import checks.StaticSmooth
import checks.StaticFields
import checks.StaticDynkin
import checks.StaticCoordinates
import checks.StationaryFee
import checks.StationaryNoJumps
import checks.DriftAtDensity
import checks.FixedDriftLaw
import checks.StaticTestValue
import checks.OffsetDerivative
import checks.OffsetDomination
import checks.PayDerivative
import checks.StationaryTerms
import checks.StationaryIdentity
import checks.PrimitiveProduct
import checks.PositiveWeightedStrip
import checks.LowerEndpointLimit
import checks.ExponentialAverage
import checks.NormalizedWeight
import checks.DampingRange
import checks.EndpointGap
import checks.FiniteScaleEstimate
import checks.OrderedScales
import checks.OrderedTerminal
import checks.EverySpacePoint
import checks.OrderedUniqueness
import checks.TwoTimeWeight
import checks.MovingPayment
import checks.FixedWeightIdentity
import checks.MovingIncome
import checks.PaymentJoint
import checks.WeightedPaymentDerivative
import checks.DriftOnStrip
import checks.FixedTestBalance
import checks.OffsetRemainder
import checks.UniformPriceLemma
import checks.IntegrableAtZero
import checks.DeficitFixedTests
import checks.HeatByFixedTests
import checks.LemmaByFixedTests
import checks.UniquenessFixedTests
import checks.WholeClosedInterval
import checks.SignedEquation
import checks.BackwardIntegralValue
import checks.BackwardProcess
import checks.BackwardTestEquation
import checks.ExponentialBackward
import checks.BackwardLaplaceLaw
import checks.LaplaceBeforeBorel
import checks.MeanBorelLimit
import checks.CutoffBorelLimit
import checks.CutoffByTests
import checks.HeatAfterStopping
import checks.MeanBeforeExtension
import checks.EvolvedMeasure
import checks.BorelMeanLaw
import checks.RainFactor
import checks.RainAverage
import checks.ConfigCondition
import checks.HeatInGivenFiltration
import checks.HeatOfCountedPath
import checks.HeatGivenMean
import checks.MeanOccupation
import checks.TranslationBudget
import checks.RectangleTranslation
import checks.UniformTranslation
import checks.TimeSlab
import checks.HeatEnvelope
import checks.LoneTranslation
import checks.SquareGrid
import checks.GridShifts
import checks.PaddedDifference
import checks.BoxTails
import checks.RestrictedMean
import checks.WholeTranslation
import checks.CommonModulus
import checks.DyadicCover
import checks.GridAverage
import checks.AverageMass
import checks.CellError
import checks.GridError
import checks.MeanVariation
import checks.CellIntegralBound
import checks.TailProjection
import checks.UniformGrid
import checks.L1Extension
import checks.GridCoefficients
import checks.BlockOperator
import checks.FiniteRankAverage
import checks.GridDistance
import checks.RandomGrid
import checks.MeshProbabilities
import checks.CompactMesh
import checks.UniformTightness
import checks.PeakNorm
import checks.SpaceTimeTail
import checks.ExcessLayer
import checks.UniformNorm
import checks.FieldTruncation
import checks.DelayedGrid
import checks.DelayedLimit
import checks.UniformCompact
import checks.CompactExpectation
import checks.ExpectedApproximation
import checks.ApproximationLimits
import checks.PrecedingCell
import checks.PastObservation
import checks.KnownCoefficient
import checks.PredictableAverage
import checks.SummableSelection
import checks.PredictableVersion
import checks.RestrictedPanel
import checks.FiltrationOfField
import checks.AveragedBounds
import checks.AveragedFormula
import checks.ExactNoiseError
import checks.PowerOnStrip
import checks.TestedAmplitudes
import checks.FieldReading
import checks.PowerOfGap
import checks.DifferenceProcess
import checks.PowerMaximal
import checks.RootProcess
import checks.DelayedProcesses
import checks.HistoryError
import checks.UniformHistoryError
import checks.StepCumulant
import checks.StepTransform
import checks.StepCurvature
import checks.StepIsometry
import checks.StepOrthogonal
import checks.ElementarySquare
import checks.SimpleIsometry
import checks.HilbertIsometry
import checks.SignedSquare
import checks.SignedApproximation
import checks.DenseSquares
import checks.QuadraticModular
import checks.CompletionByDistance
import checks.CompensatedCompletion
import checks.FirstHitInequality
import checks.MaximalSlices
import checks.ClippedMaximal
import checks.DoobSquare
import checks.SegmentEnergy
import checks.MarkCutoff
import checks.EnergyBudget
import checks.CutoffMaximal
import checks.PeakBounds
import checks.TwoReplacements
import checks.CutoffPaths
import checks.VanishingReplacements
import checks.CompactMarks
import checks.UnweightedCost
import checks.MarkDomination
import checks.UnweightedVariance
import checks.CompactPayments
import checks.FutureWitnessBox
import checks.StrictHeatSeed
import checks.UnweightedJumps
import checks.OneSidedGap
import checks.SharedSubsequence
import checks.StrictNoiseJumps
import checks.ClockBarrierLemma
import checks.ReadingNoise
import checks.PositiveStartEvent
import checks.SimpleWeights
import checks.VarianceDrop
import checks.WeightedPayments
import checks.FiniteMarkBox
import checks.WindowOne
import checks.CellWindow
import checks.RemainderEnergy
import checks.CellPower
import checks.WindowInMeasure
import checks.CellReadings
import checks.TwoClockFatou
import checks.TwoClockEquality
import checks.WeightedCells
import checks.CellExpansion
import checks.StrictWindowExcess
import checks.IntegralExpansion
import checks.SupremumCoefficient
import checks.ActualExcess
import checks.RightGrid
import checks.PairedIntegrals
import checks.ReadTrajectory
import checks.CellPath
import checks.CorrectedUpper
import checks.CellVector
import checks.CorrectedEstimate
import checks.GridPath
import checks.LusinSet
import checks.ClosedContinuity
import checks.FixedMarginal
import checks.ManyCoordinates
import checks.OpenExhaustion
import checks.VagueBounds
import checks.VagueOpen
import checks.VagueMeasurable
import checks.CountableObservables
import checks.CountableFactor
import checks.VagueCoordinate
import checks.VagueLaw
import checks.VagueVector
import checks.VagueRain
import checks.ProjectedLaw
import checks.SpatialPair
import checks.SliceDiscrepancy
import checks.TimePrimitive
import checks.SliceLimits
import checks.TimeDistance
import checks.EquationPart
import checks.SliceObservations
import checks.ReadPair
import checks.ResidualTest
import checks.SampleResidual
import checks.PairLaws
import checks.WeakResidual
import checks.VanishLoss
import checks.LimitPositive
import checks.LimitMoment
import checks.IntegralTimeline
import checks.ZeroResidual
import checks.IdentifyIntegral
import checks.LimitField
import checks.IdentifyField
import checks.GrowingCutoffs
import checks.WindowTail
import checks.WindowMean
import checks.TailPower
import checks.WindowStochastic
import checks.StripPrimitive
import checks.FieldResponse
import checks.InitialResponse
import checks.ResponseError
import checks.UniformWindows
import checks.Snapshot
import checks.OutsideSupport
import checks.UniformTail
import checks.TightSnapshots
import checks.SmoothRay
import checks.DetermineState
import checks.MeasurableRays
import checks.TimeSides
import checks.StateLimits
import checks.EssentialExtension
import checks.EssentialCadlag
import checks.RandomSnapshots
import checks.RestoredPath
import checks.BoundaryStrips
import checks.BoundedOmittedJump
import checks.DominatedMarks
import checks.GeneralStoppedEquation
import checks.MaskedSegment
import checks.BareIncrement
import checks.IncrementIsometry
import checks.MassDownside
import checks.MassForEveryCutoff
import checks.AllCutoffPower
import checks.AllCutoffReadings
import checks.ArbitraryCutoffProcess
import checks.ArbitraryCutoffBound
import checks.MeasureReadings
import checks.BoxFunctional
import checks.OrthogonalRise
import checks.SameDataUpper
import checks.ShortWindow
import checks.SmallPowerMaximum
import checks.PeakSplit
import checks.PeakSplitBounds
import checks.SmoothCompactSequence
import checks.RegularizedDistance
import checks.SmoothCompactApproximation
import checks.TransformDifference
import checks.BorelTransformErrors
import checks.ConditionalError
import checks.ConditionalSmoothLimit
import checks.ConditionalBeforeBorel
import checks.IntegratedLimits
import checks.LaplaceViaSmooth
import checks.IterateConditional
import checks.HalfLineFromLimits
import checks.MarginalFromLimits
import checks.SecondMarginalProof
import checks.OnePointLawByLimits
import checks.VanishingSpatialTail
import checks.VariableMarkInequality
import checks.WindowMarkSquare
import checks.ConditionalMarkEnergy
import checks.ConditionalVariance
import checks.RiseExpansion
import checks.VarianceAccount
import checks.RiseEndpoint
import checks.VarianceProjection
import checks.BalanceEndpoint
import checks.IncrementHalt
import checks.IncrementOvershoot
import checks.StoppedRiseMoments
import checks.RecordedExit
import checks.ExitAndExposure
import checks.ConditionalAbsoluteRise
import checks.WeightEventInequality
import checks.RareAbsolute
import checks.EarlyAbsoluteMoment
import checks.AbsoluteInteraction
import checks.PairMaximumLower
import checks.StrictPairGap
import checks.WindowProperties
import checks.GlueIntegrals
import checks.GlobalTests
import checks.PeaksOnAllHorizons
import checks.GlobalResponseError
import checks.WindowProbabilityLemma
import checks.UniformCutoffsEverywhere
import checks.CommonCutoffReadings
import checks.WindowRemainder
import checks.WindowSquareAlgebra
import checks.WindowTailCost
import checks.UniformWindowError
import checks.PointHeatFourth
import checks.PointHeatSlice
import checks.PointHeatTail
import checks.WindowPairTransfer
import checks.WindowStrictPair
import checks.WindowPeakPair
import checks.WindowPeakExcess
import checks.WindowScaleLimit
import checks.PointWindowBounds
import checks.PointWindowScale
import checks.FixedWindowProof
import checks.ConcreteProfile
import checks.WindowsAllTimes
import checks.ZeroConditionalFormula
import checks.ZeroAtFixedTimes
import checks.ZeroOnAllTimes
import checks.ZeroByConditioning
import checks.ZeroOnDivergence
import checks.CodeDensity
import checks.BorelSlice
import checks.RecordCompletion
import checks.RecordInput
import checks.RegularBranch
import checks.RecordPayment
import checks.RecordLimit
import checks.RecordIntegral
import checks.RecordResidual
import checks.RecordedEquation
import checks.DenseProbes
import checks.ProbeLimits
import checks.TestExtension
import checks.TimeExtension
import checks.BranchEvolution
import checks.RecordOrder
import checks.ConditionalTwin
import checks.InitialEvent
import checks.BranchGain
import checks.RandomGain
import checks.ZoomMap
import checks.ScaleFactors
import checks.ZoomIntensity
import checks.ZoomSlab
import checks.ZoomNoise
import checks.ZoomPlan
import checks.ZoomIntegral
import checks.ZoomState
import checks.ZoomDensity
import checks.ZoomInput
import checks.ZoomTest
import checks.ZoomEquation
import checks.ZoomPair
import checks.ZoomGain
import checks.ScaleDifference
import checks.ScaleCriterion
import checks.MeasurableCriteria
import checks.ScaledMean
import checks.ExceptionalSteps
import checks.SampledSteps
import checks.LastCrossing
import checks.SamplingClimb
import checks.SampledGrid
import checks.SampledMulti
import checks.SampledGrowth
import checks.SampledOrders
import checks.ThirdProof
import checks.OrderedProof
import checks.EnvelopeProof
import checks.AllProofs
import checks.FourthProof
import checks.AllOrdered
import checks.StopRestart
import checks.RewardsAtScale
import checks.OrthogonalRewards
import checks.ConditionalDrop
import checks.SumDropTails
import checks.JointStepControl
import checks.LeastCrossing
import checks.CrossingCost
import checks.LogChain
import checks.AllHeights
import checks.RecoveredDensity
import checks.RecoveredEquation
import checks.JoinedField
import checks.AllHorizons
import checks.StripContraction
import checks.HorizonData
import checks.HorizonProjections
import checks.HorizonSolution
import checks.NoiseEvent
import checks.NoiseRestriction
import checks.PastRectangle
import checks.SplitTransfer
import checks.FutureLimit
import checks.FutureSigmaLemma
import checks.UsualFuture
import checks.NoiseReconstruction
import checks.FieldRestrictions
import checks.HistoryByTime
import checks.ObservedNoise
import checks.SampledHistories
import checks.SampledSolution
import checks.MarkExhaustion
import checks.PacketSpace
import checks.PacketTests
import checks.VagueAssembly
import checks.PacketEncoding
import checks.AmbientSamples
import checks.TightAllTimes
import checks.ProkhorovFields
import checks.LimitExtraction
import checks.ProjectionAllTimes
import checks.TwoCutoffSamples
import checks.CoupledProkhorov
import checks.SimultaneousMarginals
import checks.JointPastIndependence
import checks.CommonFiltration
import checks.CoupledSolutions
import checks.IntegratedField
import checks.IntegratedClosedEvent
import checks.MeasurableRealization
import checks.CoupledAreaLimit
import checks.SignedAreaProbability
import checks.DivergenceDuration
import checks.FiniteLayerKernel
import checks.ObservedWeight
import checks.PredictableL1
import checks.ShareDisintegration
import checks.SolutionInJointHistory
import checks.FamilySolution
import checks.FamilyTightness
import checks.FamilyExtraction
import checks.JointRecovery
import checks.FamilyRecords
import checks.FamilyReadback
import checks.FamilyLimit
import checks.TwoMeasures
import checks.SmallOrdinaryError
import checks.OrdinaryConvergence
import checks.CoefficientBoxes
import checks.CoefficientExhaustion
import checks.IdentificationOnSamples
import checks.OneSubsequence
import checks.UnconditionalRecord
import checks.ProbePayments
import checks.BandFormula
import checks.OneSequenceBothPaths
import checks.EquationsFromProbes
import checks.SplitByBoundedSums
import checks.ConditionedPanelMass
import checks.DisintegrationSummary
import checks.NaturalHistory
import checks.EndOfRecord
import checks.LawOnAnInterval
import checks.RecordPayout
import checks.ConditionalPayout
import checks.RatioExpectation
import checks.GainGivenHistory
import checks.EventAndHistory
import checks.MeanFromConditionalLaw
import checks.EpochByRatio
import checks.RescaledHeight
import checks.StepPredictions
import checks.SevenDelta
import checks.FromHeights
import checks.FullClimb
import checks.PathByStopping
import checks.MultiByStopping
import checks.AtomScaleSum
import checks.StoppedOrderedProof
import checks.TimeProjection
import checks.ProjectedMass
import checks.MassStabilityInTime
import checks.VaryingPath
import checks.TrackTimeline
import checks.ExcessInLaw
import checks.WindowAverage
import checks.UniformAverageLemma
import checks.OpenWindows
import checks.HistoryProjection
import checks.PastEvent
import checks.TailTimeMass
import checks.TerminalPrice
import checks.AveragedTilt
import checks.ViewsOfMass
import checks.OpenLawTilt
import checks.NormalizeTilt
import checks.WindowPortmanteau
import checks.BoundaryAverage
import checks.PathwiseToLaw
import checks.ShiftedStopping
import checks.ReadStoppedMass
import checks.StoppedMassMean
import checks.MassAfterStopping
import checks.ForwardFiltration
import checks.ForwardDifference
import checks.StoppedOscillation
import checks.ExactOscillation
import checks.StoppedMaximalBound
import checks.PredictableInterval
import checks.PriceAtDip
import checks.EndpointAction
import checks.RightCharge
import checks.IncrementOfCharges
import checks.SimultaneousWages
import checks.ClockCost
import checks.IntervalWages
import checks.StoppedWageCost
import checks.ShortDipEstimate
import checks.FirstDip
import checks.ContactAtDip
import checks.DipStopping
import checks.WindowCatchesDip
import checks.AverageToWeightedLaw
import checks.DCTMovingBound
import checks.HeatOnChangingStrip
import checks.OpenTransferAtHalf
import checks.OscillationAtFirstDrop
import checks.FullDipPrice
import checks.ActualDipOnOpenWindow
import checks.LossByDips
import checks.NormalizeLoss
import checks.SurvivalTransfer
import checks.AvoidanceEvent
import checks.LimitAtFixedRadius
import checks.RemoveRadius
import checks.StabilityOnChangingStrip
import checks.StrongForMovingStates
import checks.JointProjectionTracks
import checks.ChangingPairLaw
import checks.ProjectChangingLaw
import checks.TransferUniformPath
import checks.ClosedStripOrder
import checks.MovingOrderAtAllTimes
import checks.TranslatingInitialState
import checks.ContinuityOfRecentering
import checks.CenteredSubsequence
import checks.ClosedCenteredTests
import checks.UniformThroughWindows
import checks.GrowthByWindows
import checks.SpatialMark
import checks.SpatialNoise
import checks.SpatialIntegral
import checks.SpatialState
import checks.SpatialBox
import checks.SpatialEquation
import checks.SpatialSolution
import checks.VagueTimeRamp
import checks.VagueTimeBounds
import checks.VagueLaterPositive
import checks.VagueEarly
import checks.MappingAtContinuity
import checks.RestrictedMarkEvent
import checks.IndependenceByTests
import checks.ObservationByTests
import checks.WeakByCompactness
import checks.SmoothingMass
import checks.HeatOnStrip
import checks.MeasurePathSmoothing
import checks.SmoothingDensity
import checks.SmoothingLaw
import checks.AllLimitLaws
import checks.LawByCompactness
import checks.PropositionByCompactness
import checks.PropositionByProjection
import checks.PositiveTransform
import checks.GridMaxima
import checks.ArbitraryGridTolerance
import checks.TiltedGrid
import checks.GridDensityTail
import checks.GridMassLimit
import checks.ScreenByProjection
import checks.ScreenByMaxima
import checks.ReadFromSlices
import checks.BoxExpectation
import checks.ScreenAverage
import checks.AverageWeakLimit
import checks.OrderedScoreLimit
import checks.ScoreByConvergence
import checks.ProposalBalance
import checks.CoinHistory
import checks.SeenOffers
import checks.MarkedCosts
import checks.OfferFubini
import checks.WeightedRestart
import checks.SelectedCostBound
import checks.ArrivalRecord
import checks.EventAtRank
import checks.SingleOffer
import checks.AtOfferConditional
import checks.FutureOfferSum
import checks.OfferDecomposition
import checks.ConditionAtFirst
import checks.RejectedWeight
import checks.PreservedWeight
import checks.GaussianStatistic
import checks.HolderStatistic
import checks.GaussianDeficit
import checks.DeficitByHolder
import checks.DampedStatistic
import checks.HolderTransform
import checks.TestLossBound
import checks.SmoothedTestBound
import checks.DriftEnvelope
import checks.FiniteGap
import checks.UniformByHolder
import checks.SpatialRestartCost
import checks.TimeRestartCost
import checks.DisplacedCharge
import checks.UniformPrice
import checks.UniformAfterJump
import checks.ConditionalIntegral
import checks.PackingByConditioning
import checks.PackingByOffers
import checks.ConditionedGrowth
import checks.TrialGrowthByStopping
import checks.ConditionedEnvelope
import checks.ConditionedOrders
import checks.EnvelopeByStopping
import checks.OrdersByStopping
import checks.FifthProof
import checks.SixthProof
import checks.AllConditioned
import checks.AllStopped
import checks.LeftGapPower
import checks.IntegratedGapPower
import checks.FixedRegularization
import checks.FixedGapProof
import checks.ConcreteGapProof
import checks.GapIntegralOn
import checks.PowerOfCutGap
import checks.InputOnGivenRain
import checks.RecordedConvergence
import checks.PropositionByCounts
import checks.RemainingCoins
import checks.AfterOfferCounts
import checks.FreshNoiseCounts
import checks.FutureAtOffer
import checks.ConditionalTail
import checks.RevealedDecision
import checks.DecisionHistory
import checks.AcceptHistoryEvent
import checks.JointAtAcceptance
import checks.RankedRemoval
import checks.RemovedInput
import checks.RankCoupling
import checks.RankedSharedFuture
import checks.AcceptedInputs
import checks.ConditionAccepted
import checks.SameDataLower
import checks.SequenceGapProof
import checks.TailByInputPower
import checks.TailByOscillation
import checks.PowerTiltTail
import checks.ChooseThreshold
import checks.RankedTrials
import checks.UniformSeparation
import checks.AreaFatou
import checks.CauchySubsequence
import checks.SimultaneousCutoffs
import checks.EstimatesAndDeviation
import checks.SeparationAlongCutoffs
import checks.RowsAgainstLimit
import checks.AreaGapSequences
import checks.SeparationByCompactness
import checks.TiltedHistory
import checks.JointCouplingLaw
import checks.TiltedReadout
import checks.HeatAtAcceptance
import checks.SnapshotTests
import checks.RecenteredHeat
import checks.TransferByLimits
import checks.TransportAtAcceptance
import checks.TransportWithHistory
import checks.UndoSpatialCenter
import checks.CoupledSeparation
import checks.JointLimitProof
import checks.AllJointLimits
import checks.ManuscriptCheck
import checks.FixedTestProof
import checks.AllFixedTests
import checks.UniformCheck
import checks.FullCheck
import checks.Checked
import checks.Numbered
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts
import Lean.Compiler.Old

/-!
# Axiom audit of the full StableHeat import graph

This file is a separate checking tool. The mathematical library does not import it.
Check every declaration by its originating module, including generated and private
names. Compare Lean's cached axiom union against an independent traversal of terms
in the checked environment. Neither pass selects declarations by the name of a
particular theorem. No part of this script contributes a proof to the library.
-/

open Lean

namespace Audit

def allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]

/-- Traverse types, proof terms, definitions and the other declarations needed
by inductives. Compute a union, so that each reachable constant is visited once. -/
def traceDependencies (env : Lean.Environment) (roots : Array Name)
    (includingCompilerArtifacts : Bool := false)
    (required forbidden : Array Name := #[]) :
    IO (Nat × Array Name) := do
  let kernel := env.toKernelEnv
  let mut todo := roots
  let mut seen : Std.HashSet Name := {}
  let mut found : Array Name := #[]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then
      continue
    seen := seen.insert n
    let some c := kernel.find? n
      | throw (IO.userError s!"Missing declaration {n}")
    if c.isPartial && !includingCompilerArtifacts then
      throw (IO.userError s!"Partial dependency in the mathematical development {n}")
    if c.isUnsafe then
      throw (IO.userError s!"Unsafe dependency {n}")
    if let .axiomInfo _ := c then
      unless allowed.contains n do
        throw (IO.userError s!"Unexpected axiom {n}")
      found := found.push n
    if let .quotInfo _ := c then
      continue
    for dep in c.getUsedConstantsAsSet do
      if !seen.contains dep then
        todo := todo.push dep
  for n in required do
    unless seen.contains n do
      throw (IO.userError s!"{roots[0]!} is missing {n}")
  for n in forbidden do
    unless (kernel.find? n).isSome do
      throw (IO.userError s!"Unknown declaration in exclusion test {n}")
    if seen.contains n then
      throw (IO.userError s!"{roots[0]!} unexpectedly uses {n}")
  return (seen.size, found.qsort Name.lt)

set_option maxHeartbeats 64000000 in
run_cmd do
  let env ← getEnv
  let mut modules := 0
  let mut theorems := 0
  let mut names : Array Name := #[]
  let mut logical : Array Name := #[]
  let mut generated := 0
  let mut cached : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`StableHeat).isPrefixOf mod do
      continue
    modules := modules + 1
    for ci in data.constants do
      let n := ci.name
      if let .axiomInfo _ := ci then
        throwError "Axiom declared by {mod} ({n})"
      -- Lean also emits an execution-only companion for ordinary recursive
      -- definitions. Check these in the full scan and separately ensure that
      -- no mathematical declaration needs any such companion.
      if ci.isPartial then
        let some parent := Lean.Compiler.isUnsafeRecName? n
          | throwError "Partial declaration in {mod} ({n})"
        let some base := env.toKernelEnv.find? parent
          | throwError "No logical declaration for {n}"
        if base.isUnsafe || base.isPartial then
          throwError "Invalid recursive definition {parent}"
        generated := generated + 1
      else
        logical := logical.push n
      if ci.isUnsafe then
        throwError "Unsafe declaration in {mod} ({n})"
      if let .thmInfo _ := ci then
        theorems := theorems + 1
      names := names.push n
      for ax in ← collectAxioms n do
        unless allowed.contains ax do
          throwError "Unexpected axiom {ax} used by {n} in {mod}"
        cached := cached.insert ax
  unless modules == 938 && names.contains `StableHeat.Statement.main && names.contains `StableHeat.HalfLine.main do
    throwError "Missing main theorem"
  let (n, found) ← traceDependencies env names true
  let (k, used) ← traceDependencies env logical
  unless used == found && k + generated == n do
    throwError "Auxiliary declaration check failed"
  unless found == cached.toArray.qsort Name.lt && found == allowed.qsort Name.lt do
    throwError "Axiom sets differ ({found}) and ({cached.toArray})"
  IO.println s!"Project modules audited = {modules}"
  IO.println s!"Declarations in project module data = {names.size}"
  IO.println s!"Theorem declarations (including generated theorems) = {theorems}"
  IO.println s!"Distinct transitive dependencies including roots = {n}"
  IO.println s!"Compiler-generated recursion companions (also audited) = {generated}"
  IO.println s!"Non-companion declarations = {logical.size}"
  IO.println s!"Distinct dependencies of non-companions including roots = {k}"
  IO.println "Partial declarations required by non-companions = 0"
  IO.println s!"Lean.collectAxioms union = {cached.toArray.qsort Name.lt}"
  IO.println s!"Independent term traversal union = {found}"
  IO.println "Project axiom declarations = 0"
  IO.println "Unsafe declarations or dependencies = 0"
  IO.println "Unexpected axioms including sorryAx = 0"
  unless modules == 938 do
    throwError "Incomplete project audit"

set_option maxHeartbeats 64000000 in
run_cmd do
  let env ← getEnv
  let mut supplementary := 0
  let mut theorems := 0
  let mut names : Array Name := #[]
  let mut cached : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`checks).isPrefixOf mod do
      continue
    supplementary := supplementary + 1
    for ci in data.constants do
      let n := ci.name
      if let .axiomInfo _ := ci then
        throwError "Axiom declared by {mod} ({n})"
      if ci.isUnsafe || ci.isPartial then
        throwError "Unsafe or partial declaration in {mod} ({n})"
      if let .thmInfo _ := ci then
        theorems := theorems + 1
      names := names.push n
      for ax in ← collectAxioms n do
        unless allowed.contains ax do
          throwError "Unexpected axiom {ax} used by {n} in {mod}"
        cached := cached.insert ax
  unless supplementary == 2783 && names.contains `Manuscript.main &&
      names.contains `StableHeat.Smoothing.quotient_classical do
    throwError "Missing independent formulation or supplementary proof"
  let (n, found) ← traceDependencies env names
  unless found == cached.toArray.qsort Name.lt && found == allowed.qsort Name.lt do
    throwError "Axiom sets differ ({found}) and ({cached.toArray})"
  IO.println s!"Supplementary modules audited (including specification and contract) = {supplementary}"
  IO.println s!"Supplementary declarations = {names.size}"
  IO.println s!"Supplementary theorem declarations (including generated theorems) = {theorems}"
  IO.println s!"Supplementary transitive dependencies including roots = {n}"
  IO.println s!"Supplementary axiom union from both checks = {found}"
  IO.println "Unexpected axioms or unsafe/partial dependencies in supplements = 0"
  IO.println "AXIOM AUDIT PASSED"


/-- The two proofs should reach the same standalone proposition through
different supercritical arguments. Test real term dependencies, not imports. -/
def auditProof (env : Lean.Environment) (root : Name) (required forbidden : Array Name) :
    IO Unit := do
  let some (.thmInfo decl) := env.toKernelEnv.find? root
    | throw (IO.userError s!"Missing theorem {root}")
  unless decl.type.isConstOf `Manuscript.Theorem12 do
    throw (IO.userError s!"Unexpected target or extra premises on {root}")
  let (n, ax) ← traceDependencies env #[root] false required forbidden
  unless ax == allowed.qsort Name.lt do
    throw (IO.userError s!"Unexpected axioms on {root}")
  IO.println s!"Checked {root} : Manuscript.Theorem12 with no additional hypotheses"
  IO.println s!"  Transitive declarations including root = {n}"
  IO.println s!"  Required dependencies found = {required}"
  IO.println s!"  Excluded dependencies absent = {forbidden}"
  IO.println s!"  Kernel axioms = {ax}"

set_option maxHeartbeats 64000000 in
run_cmd do
  let common := #[`Manuscript.solution_iff, `StableHeat.critical_spec,
    `StableHeat.threshold, `StableHeat.Cert.certifiedLower, `StableHeat.Cert.certifiedUpper,
    `StableHeat.SPDE.pathwise_unique, `StableHeat.SPDE.zero_solves, `StableHeat.SPDE.Solution.zero_path,
    `StableHeat.Growth.surge, `StableHeat.Growth.grid_gain, `StableHeat.Cut.growth]
  let point := #[`StableHeat.Statement.main, `StableHeat.HalfLine.main, `StableHeat.main,
    `StableHeat.Joint.separation, `StableHeat.Selection.non_cauchy, `StableHeat.Selection.Ready.second_moment]
  let area := #[`StableHeat.Selection.Randomized.growth,
    `StableHeat.Cut.Concentration.accepted_single, `StableHeat.Cut.Concentration.on_success,
    `StableHeat.Cut.Concentration.two_paths, `StableHeat.Cut.Concentration.observed_past,
    `StableHeat.Cut.Concentration.tested_joint, `StableHeat.Cut.Concentration.transfer_end,
    `StableHeat.Cut.Concentration.charge_pairs, `StableHeat.Cut.Concentration.second_moment,
    `StableHeat.Cut.Concentration.rank_invariant, `StableHeat.Cut.Concentration.area_branches,
    `StableHeat.Cut.Concentration.coarse_L1, `StableHeat.Cut.Concentration.gap_runs,
    `StableHeat.Cut.Concentration.positive_duration, `StableHeat.Cut.Concentration.separation]
  let env ← getEnv
  auditProof env `Manuscript.main (common ++ point) area
  auditProof env `StableHeat.Cut.Concentration.main_by_area (common ++ area)
    (point ++ #[`Manuscript.main, `Manuscript.separation, `StableHeat.Statement.separation])
  IO.println "BOTH PROOF ROUTES PASSED"


/- Separate check for the sampling proof of Lemma 4.1.
It must use the actual window estimates and must be independent of the
unconditional proof through Growth.surge. -/
set_option maxHeartbeats 64000000 in
run_cmd do
  let required := #[`StableHeat.Growth.Sampling.CanChange,
    `StableHeat.Growth.Sampling.TiltInput, `StableHeat.Growth.Sampling.DriftInput,
    `StableHeat.Growth.Sampling.ProductInput, `StableHeat.Growth.Sampling.MomentInput,
    `StableHeat.Growth.Sampling.gstopprob, `StableHeat.Growth.Sampling.gaverage,
    `StableHeat.Growth.Sampling.gs, `StableHeat.Growth.Sampling.finite_lower,
    `StableHeat.Growth.Sampling.glower_numeric, `StableHeat.Growth.Sampling.ratio_holder,
    `StableHeat.Growth.Sampling.Confining.cost_on_small,
    `StableHeat.Growth.Sampling.actual_retention, `StableHeat.Growth.Sampling.tails_small,
    `StableHeat.Growth.Sampling.cost_diverges, `StableHeat.Growth.Sampling.no_small_scales,
    `StableHeat.Growth.Sampling.interval_via_sampling,
    `StableHeat.Growth.Sampling.CanChange.verified,
    `StableHeat.Growth.Sampling.Quadratic.verified_tilt,
    `StableHeat.Growth.Sampling.Quadratic.centered_means,
    `StableHeat.Growth.Sampling.Quadratic.verified_reward,
    `StableHeat.Growth.Sampling.Quadratic.verified_discount,
    `StableHeat.Growth.Sampling.Quadratic.GatedSpan.reward,
    `StableHeat.Growth.Sampling.Quadratic.GatedSpan.discount,
    `StableHeat.Growth.Sampling.Quadratic.WindowDay.safe_stream,
    `StableHeat.Growth.Sampling.Quadratic.StoppedLaw.center,
    `StableHeat.Growth.Sampling.one_interval_verified]
  let forbidden := #[`StableHeat.Growth.surge, `StableHeat.Growth.one_interval,
    `StableHeat.Statement.gain, `StableHeat.Growth.grid_gain, `StableHeat.Cut.growth,
    `StableHeat.Statement.main, `Manuscript.main, `StableHeat.Cut.Concentration.main_by_area]
  let (n, ax) ← traceDependencies (← getEnv) #[`StableHeat.Statement.gain_by_sampling]
    false required forbidden
  unless ax == allowed.qsort Name.lt do
    throwError "Unexpected axiom union on the window calculation"
  IO.println "Checked the sampling proof of Lemma 4.1 including the four stopped-process inputs"
  IO.println s!"  Transitive declarations including root = {n}"
  IO.println s!"  Required dependencies found = {required}"
  IO.println s!"  Excluded dependencies absent = {forbidden}"
  IO.println s!"  Kernel axioms = {ax}"
  IO.println "SAMPLING ROUTE PASSED"

  let env ← getEnv
  let grid := required ++ #[`StableHeat.Restart.interval_rule,
    `StableHeat.Restart.RandomTwin.split, `StableHeat.Restart.RandomTwin.on_key,
    `StableHeat.Restart.RandomTwin.lower, `StableHeat.Restart.branch_good,
    `StableHeat.Restart.Law.noise, `StableHeat.Restart.Evolution.branches,
    `StableHeat.Restart.all_tests, `StableHeat.Restart.all_times,
    `StableHeat.Restart.record_integral, `StableHeat.Restart.readField_pred,
    `StableHeat.Restart.Zoom.map_small, `StableHeat.Restart.Zoom.noise,
    `StableHeat.Restart.Zoom.integral, `StableHeat.Restart.Zoom.randomTwin,
    `StableHeat.Restart.Zoom.lower, `StableHeat.Restart.Zoom.mean,
    `StableHeat.Growth.Share.exceptional_count, `StableHeat.Restart.last_crossing,
    `StableHeat.Restart.six_delta, `StableHeat.Restart.climb,
    `StableHeat.Restart.grid_gain_by_sampling]
  let skip := forbidden ++ #[`StableHeat.Growth.strategy, `StableHeat.Growth.Share.mean_rise,
    `StableHeat.Growth.Share.climb, `StableHeat.Statement.multi, `StableHeat.Growth.multi,
    `StableHeat.Selection.Randomized.growth, `StableHeat.Cut.Concentration.trials,
    `StableHeat.Cut.Concentration.cutoff_gap, `StableHeat.Cut.Concentration.gap_runs,
    `StableHeat.Cut.Concentration.separation, `Manuscript.separation,
    `StableHeat.Joint.separation, `StableHeat.Statement.separation,
    `StableHeat.Selection.non_cauchy, `StableHeat.HalfLine.main, `StableHeat.main]
  let envelope := grid ++ #[`StableHeat.Cut.growth_by_sampling,
    `StableHeat.Selection.Randomized.growth_by_sampling]
  let (nm, am) ← traceDependencies env #[`StableHeat.Statement.multi_by_sampling]
    false (grid ++ #[`StableHeat.Growth.multi_by_sampling, `StableHeat.Growth.Backed.interpolate]) skip
  let (ng, ag) ← traceDependencies env #[`StableHeat.Selection.Randomized.uniform_envelope_by_sampling]
    false (envelope ++ #[`StableHeat.Selection.Randomized.accepted_prefixes]) skip
  unless am == allowed.qsort Name.lt && ag == allowed.qsort Name.lt do
    throwError "Unexpected axiom union on sampled multiple scales or accepted histories"
  IO.println s!"Checked Statement.multi_by_sampling (Lemma 4.2), closure = {nm}"
  IO.println s!"Checked Selection.Randomized.uniform_envelope_by_sampling (Proposition 4.3), closure = {ng}"
  let endgame := #[`Manuscript.solution_iff, `StableHeat.critical_spec, `StableHeat.threshold,
    `StableHeat.Cert.certifiedLower, `StableHeat.Cert.certifiedUpper,
    `StableHeat.SPDE.pathwise_unique, `StableHeat.SPDE.zero_solves, `StableHeat.SPDE.Solution.zero_path,
    `StableHeat.Cut.Concentration.trials_by_sampling,
    `StableHeat.Cut.Concentration.accepted_single, `StableHeat.Cut.Concentration.on_success,
    `StableHeat.Cut.Concentration.two_paths, `StableHeat.Cut.Concentration.observed_past,
    `StableHeat.Cut.Concentration.tested_joint, `StableHeat.Cut.Concentration.transfer_end,
    `StableHeat.Cut.Concentration.charge_pairs, `StableHeat.Cut.Concentration.second_moment,
    `StableHeat.Cut.Concentration.rank_invariant, `StableHeat.Cut.Concentration.area_branches,
    `StableHeat.Cut.Concentration.coarse_L1, `StableHeat.Cut.Concentration.cutoff_gap_by_sampling,
    `StableHeat.Cut.Concentration.gap_runs_by_sampling,
    `StableHeat.Cut.Concentration.positive_duration, `StableHeat.Cut.Concentration.separation_by_sampling]
  auditProof env `StableHeat.Restart.main_by_sampling (envelope ++ endgame) skip
  IO.println "THIRD PROOF ROUTE PASSED"

/-- Check exact types, including the level parameters. Reject extra assumptions.
The statement source tree is checked separately by scan.py. -/
def articleTargets : Array (Name × Name) := #[
  (`Manuscript.InitialValue, `Manuscript.initial_value),
  (`Manuscript.Theorem12, `Manuscript.main),
  (`Manuscript.Lemma21, `Manuscript.lemma21),
  (`Manuscript.Proposition22, `Manuscript.proposition22),
  (`Manuscript.Proposition23, `Manuscript.proposition23),
  (`Manuscript.Lemma24, `Manuscript.lemma24),
  (`Manuscript.Lemma25, `Manuscript.lemma25),
  (`Manuscript.Lemma26, `Manuscript.lemma26),
  (`Manuscript.Proposition27, `Manuscript.proposition27),
  (`Manuscript.Lemma28, `Manuscript.lemma28),
  (`Manuscript.Lemma29, `Manuscript.lemma29),
  (`Manuscript.Lemma210, `Manuscript.lemma210),
  (`Manuscript.Lemma211, `Manuscript.lemma211),
  (`Manuscript.Lemma212, `Manuscript.lemma212),
  (`Manuscript.Lemma213, `Manuscript.lemma213),
  (`Manuscript.Proposition214, `Manuscript.proposition214),
  (`Manuscript.Proposition31, `Manuscript.proposition31),
  (`Manuscript.Proposition32, `Manuscript.proposition32),
  (`Manuscript.Lemma33, `Manuscript.lemma33),
  (`Manuscript.Proposition34, `Manuscript.proposition34),
  (`Manuscript.Lemma35, `Manuscript.lemma35),
  (`Manuscript.Lemma41, `Manuscript.lemma41),
  (`Manuscript.Lemma42, `Manuscript.lemma42),
  (`Manuscript.Proposition43, `Manuscript.proposition43),
  (`Manuscript.Proposition44, `Manuscript.proposition44),
  (`Manuscript.Results, `Manuscript.all_results),
  (`Manuscript.Results, `Manuscript.all_by_tests),
  (`Manuscript.Results, `Manuscript.all_by_area),
  (`Manuscript.Results, `Manuscript.all_by_sampling),
  (`Manuscript.Lemma41, `Manuscript.lemma41_alternate),
  (`Manuscript.Lemma42, `Manuscript.lemma42_alternate),
  (`Manuscript.Proposition43, `Manuscript.proposition43_alternate),
  (`Manuscript.Proposition44, `Manuscript.proposition44_area),
  (`Manuscript.Proposition44, `Manuscript.proposition44_sampling),
  (`Manuscript.Results, `Manuscript.all_by_conditioning),
  (`Manuscript.Results, `Manuscript.all_by_joint_limit),
  (`Manuscript.Results, `Manuscript.all_by_ordered_limits),
  (`Manuscript.Results, `Manuscript.all_by_stopping),
  (`Manuscript.Proposition43, `Manuscript.proposition43_by_conditioning),
  (`Manuscript.Proposition43, `Manuscript.proposition43_by_stopping),
  (`Manuscript.Proposition44, `Manuscript.proposition44_by_conditioning),
  (`Manuscript.Theorem12, `Manuscript.main_by_conditioning),
  (`Manuscript.Proposition27, `Manuscript.proposition27_by_ordered_limits),
  (`Manuscript.Theorem12, `Manuscript.main_by_ordered_limits),
  (`Manuscript.Lemma28, `Manuscript.lemma28_by_jumps),
  (`Manuscript.Lemma29, `Manuscript.lemma29_by_continuation),
  (`Manuscript.Proposition44, `Manuscript.proposition44_by_joint_limit),
  (`Manuscript.Theorem12, `Manuscript.main_by_joint_limit),
  (`Manuscript.Lemma211, `Manuscript.lemma211_by_layers),
  (`Manuscript.Lemma212, `Manuscript.lemma212_by_ordered_limits),
  (`Manuscript.Verified, `Manuscript.verified),
  (`Manuscript.CheckManuscript, `Manuscript.check_manuscript),
  (`Manuscript.Lemma35, `Manuscript.lemma35_by_conditioning),
  (`Manuscript.Lemma33, `Manuscript.lemma33_by_maxima),
  (`Manuscript.Proposition31, `Manuscript.proposition31_by_compactness),
  (`Manuscript.Proposition32, `Manuscript.proposition32_by_projection),
  (`Manuscript.Proposition34, `Manuscript.proposition34_by_maxima),
  (`Manuscript.Proposition44, `Manuscript.proposition44_by_stopping),
  (`Manuscript.Theorem12, `Manuscript.main_by_stopping),
  (`Manuscript.Lemma41, `Manuscript.lemma41_by_stopping),
  (`Manuscript.Lemma42, `Manuscript.lemma42_by_stopping),
  (`Manuscript.Replacement.Counterexample, `Manuscript.Replacement.counterexample),
  (`Manuscript.Replacement.IsometryFactor, `Manuscript.Replacement.identity),
  (`Manuscript.Replacement.CorrectedEstimate, `Manuscript.Replacement.corrected),
  (`Manuscript.Replacement.EveryEquation, `Manuscript.Replacement.every_equation),
  (`Manuscript.Replacement.EverySequenceFails, `Manuscript.Replacement.every_sequence_fails),
  (`Manuscript.Replacement.ExplicitGap, `Manuscript.Replacement.explicit_gap),
  (`Manuscript.Replacement.FixedTest, `Manuscript.Replacement.fixed_test),
  (`Manuscript.Replacement.NecessaryFactor, `Manuscript.Replacement.necessary_factor),
  (`Manuscript.Replacement.SimultaneousFailure, `Manuscript.Replacement.simultaneous_failure),
  (`Manuscript.Replacement.VaryingSpaces, `Manuscript.Replacement.varying_spaces),
  (`Manuscript.Results, `Manuscript.all_by_fixed_tests),
  (`Manuscript.Checked, `Manuscript.checked),
  (`Manuscript.UniformCheck, `Manuscript.full_check),
  (`Manuscript.Lemma210, `Manuscript.lemma210_by_calculus),
  (`Manuscript.Lemma213, `Manuscript.lemma213_by_fixed_tests),
  (`Manuscript.Lemma213, `Manuscript.lemma213_by_integration),
  (`Manuscript.Lemma24, `Manuscript.lemma24_by_comparison),
  (`Manuscript.Lemma24, `Manuscript.lemma24_by_energy),
  (`Manuscript.Lemma25, `Manuscript.lemma25_by_gap),
  (`Manuscript.Lemma26, `Manuscript.lemma26_by_comparison),
  (`Manuscript.Lemma41, `Manuscript.lemma41_by_integers),
  (`Manuscript.Theorem12, `StableHeat.Cut.Concentration.main_by_area),
  (`Manuscript.Theorem12, `Manuscript.main_by_fixed_tests),
  (`Manuscript.Theorem12, `StableHeat.Restart.main_by_sampling),
  (`Manuscript.Proposition214, `Manuscript.proposition214_by_pairing),
  (`Manuscript.Proposition22, `Manuscript.proposition22_by_approximation),
  (`Manuscript.Proposition23, `Manuscript.proposition23_by_energy),
  (`Manuscript.Proposition27, `Manuscript.proposition27_by_fixed_tests),
  (`Manuscript.Proposition31, `Manuscript.proposition31_by_counts),
  (`Manuscript.Proposition32, `Manuscript.proposition32_by_limits),
  (`Manuscript.Proposition34, `Manuscript.proposition34_by_limits),
  (`Manuscript.UniformCheck, `Manuscript.uniform_check),
  (`Manuscript.Verified, `Manuscript.verified_by_fixed_tests)]

def checkResult (env : Lean.Environment) (root : Name) (required forbidden : Array Name) :
    IO Unit := do
  let (n, ax) ← traceDependencies env #[root] false required forbidden
  unless ax == allowed.qsort Name.lt do
    throw (IO.userError s!"Unexpected axioms on {root}")
  IO.println s!"Verified {root} : Manuscript.Results, closure = {n}"
  IO.println s!"  Required declarations found = {required.size}, excluded declarations absent = {forbidden.size}"

set_option maxHeartbeats 24000000 in
run_cmd do
  let env ← getEnv
  for (spec, proof) in articleTargets do
    let some (.thmInfo decl) := env.toKernelEnv.find? proof
      | throwError "Missing theorem {proof}"
    unless decl.type == mkConst spec (decl.levelParams.map Level.param) do
      throwError "Incorrect target, extra assumption or specialized universe on {proof}"
    IO.println s!"Exact type checked {proof} : {spec}"
  IO.println s!"Proof types checked against independent targets = {articleTargets.size}"
  let common := #[`Manuscript.lemma21, `Manuscript.proposition22, `Manuscript.proposition23,
    `Manuscript.lemma24, `Manuscript.lemma25, `Manuscript.lemma26,
    `Manuscript.proposition27, `Manuscript.lemma28, `Manuscript.lemma29,
    `Manuscript.lemma210, `Manuscript.lemma211, `Manuscript.lemma212,
    `Manuscript.lemma213, `Manuscript.proposition214, `Manuscript.proposition31,
    `Manuscript.proposition32, `Manuscript.lemma33, `Manuscript.proposition34,
    `Manuscript.lemma35, `Manuscript.initial_value, `Manuscript.solution_iff,
    `Manuscript.Marks.quantile_spec, `Manuscript.Marks.greedy_unique, `Manuscript.Marks.expected_mass,
    `Manuscript.Marks.envelope, `Manuscript.Marks.future, `Manuscript.Marks.all_accepted,
    `Manuscript.Scales.tilted_state, `Manuscript.point_distribution, `Manuscript.Scales.spectrum_eq,
    `Manuscript.Ordered.moment_bound, `Manuscript.Remainders.flux_eq]
  let exp := #[`Manuscript.lemma41_alternate, `Manuscript.lemma42_alternate,
    `Manuscript.proposition43_alternate, `StableHeat.Growth.surge, `StableHeat.Cut.growth]
  let point := #[`Manuscript.main, `Manuscript.proposition44, `StableHeat.Statement.main]
  let area := #[`StableHeat.Cut.Concentration.main_by_area, `Manuscript.proposition44_area,
    `StableHeat.Cut.Concentration.separation]
  let sample := #[`StableHeat.Restart.main_by_sampling, `Manuscript.lemma41, `Manuscript.lemma42,
    `Manuscript.proposition43, `Manuscript.proposition44_sampling,
    `StableHeat.Statement.gain_by_sampling, `StableHeat.Cut.growth_by_sampling,
    `StableHeat.Cut.Concentration.separation_by_sampling]
  checkResult env `Manuscript.all_by_tests (common ++ exp ++ point) (area ++ sample)
  checkResult env `Manuscript.all_by_area (common ++ exp ++ area) (point ++ sample)
  checkResult env `Manuscript.all_results (common ++ sample ++ #[`Manuscript.all_by_sampling])
    (point ++ area ++ exp)
  IO.println "NUMBERED RESULTS AND ROUTES PASSED"

/- Audit the four paths that use the ordered-limits argument. The tests
inspect constants in proof terms, including transitive dependencies. -/
set_option maxHeartbeats 36000000 in
run_cmd do
  let env ← getEnv
  let common := #[`Manuscript.solution_iff, `Manuscript.dynamics_iff,
    `StableHeat.critical_spec, `StableHeat.threshold,
    `StableHeat.Cert.certifiedLower, `StableHeat.Cert.certifiedUpper,
    `StableHeat.SPDE.zero_solves, `StableHeat.SPDE.Solution.zero_path,
    `Manuscript.Details.ordered_unique, `Manuscript.Details.source_by_layers,
    `Manuscript.Details.ordered_mesh, `Manuscript.Details.weak_terminal,
    `Manuscript.Details.fatou_jumps, `Manuscript.Details.strict_limit,
    `Manuscript.Details.thin_average]
  let conditioning := #[`Manuscript.lemma33_by_maxima, `StableHeat.Mix.Weak.prefix_by_maxima,
    `StableHeat.Mix.mix_by_projection, `StableHeat.Mix.screen_by_projection,
    `StableHeat.Selection.Randomized.packing_by_conditioning, `Manuscript.Mesh.compact_uniform,
    `Manuscript.Mesh.two_replacements]
  let stopping := #[`StableHeat.Growth.Sampling.Quadratic.pi_supermartingale, `StableHeat.Growth.Sampling.under_second_law,
    `StableHeat.Growth.Sampling.interval_by_stopping, `StableHeat.Growth.Sampling.one_interval_by_stopping,
    `StableHeat.Growth.multi_by_stopping, `StableHeat.Cut.growth_by_stopping,
    `StableHeat.Restart.interval_rule_by_stopping, `StableHeat.Restart.path_by_stopping,
    `StableHeat.Selection.Randomized.growth_by_stopping]
  let skip := #[`Manuscript.main, `StableHeat.Statement.main,
    `StableHeat.Cut.Concentration.main_by_area, `StableHeat.Restart.main_by_sampling,
    `StableHeat.SPDE.pathwise_unique, `StableHeat.Growth.surge,
    `StableHeat.Cut.growth, `StableHeat.Cut.Concentration.separation]
  let yes0 := common ++ #[`StableHeat.Cut.Concentration.separation_by_sampling, `StableHeat.Cut.growth_by_sampling,
    `StableHeat.Growth.Sampling.one_interval_verified]
  let no0 := skip ++ #[`Manuscript.main_by_conditioning, `StableHeat.Cut.Concentration.separation_by_conditioning,
    `Manuscript.main_by_stopping, `StableHeat.Cut.Concentration.separation_by_stopping,
    `Manuscript.main_by_joint_limit, `Manuscript.Mesh.Coupled.separation,
    `StableHeat.Growth.Sampling.one_interval_by_stopping, `StableHeat.Cut.growth_by_stopping]
  auditProof env `Manuscript.main_by_ordered_limits yes0 no0
  checkResult env `Manuscript.all_by_ordered_limits (yes0 ++ #[`Manuscript.initial_value, `Manuscript.main_by_ordered_limits,
    `Manuscript.lemma21, `Manuscript.proposition22,
    `Manuscript.proposition23, `Manuscript.lemma24,
    `Manuscript.lemma25, `Manuscript.lemma26,
    `Manuscript.proposition27_by_ordered_limits, `Manuscript.lemma28_by_jumps,
    `Manuscript.lemma29_by_continuation, `Manuscript.lemma210,
    `Manuscript.lemma211_by_layers, `Manuscript.lemma212_by_ordered_limits,
    `Manuscript.lemma213, `Manuscript.proposition214,
    `Manuscript.proposition31, `Manuscript.proposition32,
    `Manuscript.lemma33, `Manuscript.proposition34,
    `Manuscript.lemma35, `Manuscript.lemma41,
    `Manuscript.lemma42, `Manuscript.proposition43,
    `Manuscript.proposition44_sampling]) no0
  let yes1 := common ++ conditioning ++ #[`StableHeat.Cut.Concentration.separation_by_conditioning, `StableHeat.Cut.growth_by_sampling,
    `StableHeat.Growth.Sampling.one_interval_verified]
  let no1 := skip ++ #[`Manuscript.main_by_ordered_limits, `StableHeat.Cut.Concentration.separation_by_sampling,
    `Manuscript.main_by_stopping, `StableHeat.Cut.Concentration.separation_by_stopping,
    `Manuscript.main_by_joint_limit, `Manuscript.Mesh.Coupled.separation,
    `StableHeat.Growth.Sampling.one_interval_by_stopping, `StableHeat.Cut.growth_by_stopping]
  auditProof env `Manuscript.main_by_conditioning yes1 no1
  checkResult env `Manuscript.all_by_conditioning (yes1 ++ #[`Manuscript.initial_value, `Manuscript.main_by_conditioning,
    `Manuscript.lemma21, `Manuscript.proposition22,
    `Manuscript.proposition23, `Manuscript.lemma24,
    `Manuscript.lemma25, `Manuscript.lemma26,
    `Manuscript.proposition27_by_ordered_limits, `Manuscript.lemma28_by_jumps,
    `Manuscript.lemma29_by_continuation, `Manuscript.lemma210,
    `Manuscript.lemma211_by_layers, `Manuscript.lemma212_by_ordered_limits,
    `Manuscript.lemma213, `Manuscript.proposition214,
    `Manuscript.proposition31_by_compactness, `Manuscript.proposition32_by_projection,
    `Manuscript.lemma33_by_maxima, `Manuscript.proposition34_by_maxima,
    `Manuscript.lemma35_by_conditioning, `Manuscript.lemma41,
    `Manuscript.lemma42, `Manuscript.proposition43_by_conditioning,
    `Manuscript.proposition44_by_conditioning]) no1
  let yes2 := common ++ conditioning ++ stopping ++ #[`StableHeat.Cut.Concentration.separation_by_stopping]
  let no2 := skip ++ #[`Manuscript.main_by_ordered_limits, `StableHeat.Cut.Concentration.separation_by_sampling,
    `Manuscript.main_by_conditioning, `StableHeat.Cut.Concentration.separation_by_conditioning,
    `Manuscript.main_by_joint_limit, `Manuscript.Mesh.Coupled.separation,
    `StableHeat.Growth.Sampling.one_interval_verified, `StableHeat.Cut.growth_by_sampling]
  auditProof env `Manuscript.main_by_stopping yes2 no2
  checkResult env `Manuscript.all_by_stopping (yes2 ++ #[`Manuscript.initial_value, `Manuscript.main_by_stopping,
    `Manuscript.lemma21, `Manuscript.proposition22,
    `Manuscript.proposition23, `Manuscript.lemma24,
    `Manuscript.lemma25, `Manuscript.lemma26,
    `Manuscript.proposition27_by_ordered_limits, `Manuscript.lemma28_by_jumps,
    `Manuscript.lemma29_by_continuation, `Manuscript.lemma210,
    `Manuscript.lemma211_by_layers, `Manuscript.lemma212_by_ordered_limits,
    `Manuscript.lemma213, `Manuscript.proposition214,
    `Manuscript.proposition31_by_compactness, `Manuscript.proposition32_by_projection,
    `Manuscript.lemma33_by_maxima, `Manuscript.proposition34_by_maxima,
    `Manuscript.lemma35_by_conditioning, `Manuscript.lemma41_by_stopping,
    `Manuscript.lemma42_by_stopping, `Manuscript.proposition43_by_stopping,
    `Manuscript.proposition44_by_stopping]) no2
  let yes3 := common ++ conditioning ++ stopping ++ #[`StableHeat.Cut.Ranked.separated_subsequences, `StableHeat.Cut.Ranked.no_limit_by_rows,
    `StableHeat.Cut.Ranked.area_fatou, `StableHeat.Cut.Ranked.paid_mean_by_conditioning,
    `StableHeat.Cut.Ranked.single_conditional, `StableHeat.Cut.Ranked.weighted_sum,
    `StableHeat.Cut.Ranked.second_by_ranks, `StableHeat.Cut.Ranked.optional_chain,
    `Manuscript.Mesh.Coupled.coupled_extract, `Manuscript.Mesh.Coupled.CoupledLaw.independent,
    `Manuscript.Mesh.Coupled.CoupledLaw.solutions, `Manuscript.Mesh.Coupled.CoupledLaw.closed_gap,
    `Manuscript.Mesh.Coupled.separation]
  let no3 := skip ++ #[`Manuscript.main_by_ordered_limits, `StableHeat.Cut.Concentration.separation_by_sampling,
    `Manuscript.main_by_conditioning, `StableHeat.Cut.Concentration.separation_by_conditioning,
    `Manuscript.main_by_stopping, `StableHeat.Cut.Concentration.separation_by_stopping,
    `StableHeat.Growth.Sampling.one_interval_verified, `StableHeat.Cut.growth_by_sampling]
  auditProof env `Manuscript.main_by_joint_limit yes3 no3
  checkResult env `Manuscript.all_by_joint_limit (yes3 ++ #[`Manuscript.initial_value, `Manuscript.main_by_joint_limit,
    `Manuscript.lemma21, `Manuscript.proposition22,
    `Manuscript.proposition23, `Manuscript.lemma24,
    `Manuscript.lemma25, `Manuscript.lemma26,
    `Manuscript.proposition27_by_ordered_limits, `Manuscript.lemma28_by_jumps,
    `Manuscript.lemma29_by_continuation, `Manuscript.lemma210,
    `Manuscript.lemma211_by_layers, `Manuscript.lemma212_by_ordered_limits,
    `Manuscript.lemma213, `Manuscript.proposition214,
    `Manuscript.proposition31_by_compactness, `Manuscript.proposition32_by_projection,
    `Manuscript.lemma33_by_maxima, `Manuscript.proposition34_by_maxima,
    `Manuscript.lemma35_by_conditioning, `Manuscript.lemma41_by_stopping,
    `Manuscript.lemma42_by_stopping, `Manuscript.proposition43_by_stopping,
    `Manuscript.proposition44_by_joint_limit]) no3
  IO.println "SEVEN MAIN AND NUMBERED ROUTES PASSED"
  let required := #[`Manuscript.verified, `Manuscript.refutation,
    `Manuscript.all_by_joint_limit, `Manuscript.Replacement.identity,
    `Manuscript.Replacement.corrected, `Manuscript.Replacement.counterexample,
    `Manuscript.Replacement.pair_iff, `Manuscript.Replacement.upper,
    `Manuscript.Replacement.strict, `Manuscript.Mesh.strict_window_excess,
    `Manuscript.Mesh.no_peak_saving, `Manuscript.Mesh.two_clock_fatou,
    `Manuscript.Mesh.win_converges, `Manuscript.Mesh.remainder_zero,
    `Manuscript.Mesh.variance_drop, `Manuscript.Mesh.unmoved,
    `Manuscript.Mesh.start_positive, `Manuscript.Mesh.future_mark,
    `Manuscript.Mesh.barrier, `Manuscript.Mesh.bare_condition,
    `Manuscript.Mesh.bare_jumps, `Manuscript.Mesh.positive_flow,
    `Manuscript.Mesh.bare_variance, `Manuscript.Mesh.sample_cutoff_bound,
    `Manuscript.Mesh.exact_noise_error]
  let (n, ax) ← traceDependencies env #[`Manuscript.check_manuscript] false required
  unless ax == allowed.qsort Name.lt do
    throwError "Unexpected axioms for the combined check"
  IO.println s!"Combined check, transitive dependencies including root = {n}"
  IO.println s!"Verified dependencies of correction and refutation = {required.size}"
  IO.println "CORRECTED ESTIMATE AND COUNTEREXAMPLE PASSED"

/- Check individual replacements, the eight numbered routes, and the
fixed-test obstruction including the eventual, sequence-wise reading. -/
set_option maxHeartbeats 20000000 in
run_cmd do
  let env ← getEnv
  let root := `Manuscript.proposition22_by_approximation
  let some (.thmInfo decl) := env.toKernelEnv.find? root | throwError "Missing target"
  unless decl.type.isConstOf `Manuscript.Proposition22 do throwError "Target type mismatch"
  let needed := #[`Manuscript.Details.backward_laplace_law,
    `Manuscript.Details.uniform_response,
    `Manuscript.Details.mean_before_borel,
    `Manuscript.Details.mean_borel_set,
    `Manuscript.Details.smooth_approximation,
    `Manuscript.Details.both_limits,
    `Manuscript.Details.laplace_via_smooth,
    `Manuscript.Details.smooth_same_history,
    `Manuscript.Details.smooth_same_law]
  let excluded := #[`Manuscript.proposition22, `StableHeat.SPDE.Segment.mean_set,
    `StableHeat.SPDE.Segment.laplace_set, `StableHeat.SPDE.Solution.same_law,
    `StableHeat.SPDE.Solution.conditional_mean, `StableHeat.SPDE.Solution.conditional_laplace]
  let (n, ax) ← traceDependencies env #[root] false needed excluded
  unless ax == allowed.qsort Name.lt do throwError "Unexpected axioms"
  IO.println s!"Checked {root} : Manuscript.Proposition22, closure = {n}"
  IO.println s!"  Required dependencies found = {needed}"
  IO.println s!"  Excluded dependencies absent = {excluded}"


set_option maxHeartbeats 20000000 in
run_cmd do
  let env ← getEnv
  let root := `Manuscript.proposition23_by_energy
  let some (.thmInfo decl) := env.toKernelEnv.find? root | throwError "Missing target"
  unless decl.type.isConstOf `Manuscript.Proposition23 do throwError "Target type mismatch"
  let needed := #[`StableHeat.Entrance.tendsto_U,
    `StableHeat.Entrance.U_flow,
    `StableHeat.Entrance.U_regular,
    `StableHeat.Entrance.identify,
    `StableHeat.Rigidity.positive_unique,
    `Manuscript.Details.explicit_profile_lower,
    `Manuscript.Details.explicit_profile_upper,
    `Manuscript.Sobolev.K_core,
    `Manuscript.Sobolev.K_positive,
    `Manuscript.Projection.strong_evolution,
    `Manuscript.Projection.state_in_domain,
    `Manuscript.Projection.operator_equation,
    `Manuscript.Projection.compact_decay,
    `Manuscript.Projection.uniform_decay,
    `Manuscript.Projection.max_limit,
    `Manuscript.Projection.spectral_dissipation,
    `Manuscript.Projection.energy_interval,
    `Manuscript.Projection.L1_energy,
    `Manuscript.Projection.half_rate,
    `Manuscript.Projection.unit_decay,
    `Manuscript.Projection.integrable_error,
    `Manuscript.Projection.full_rate,
    `Manuscript.Projection.free_kernel,
    `Manuscript.Projection.kernel_norm,
    `Manuscript.Projection.lag_decay,
    `Manuscript.Projection.gaussian_decay,
    `Manuscript.Projection.point_gap,
    `Manuscript.Projection.strict_by_trial,
    `Manuscript.Projection.continuous_by_trial,
    `Manuscript.Details.compare_potentials]
  let excluded := #[`StableHeat.point_deficit,
    `StableHeat.Profile.deficit,
    `StableHeat.Profile.preliminary_decay,
    `StableHeat.Profile.sharp_decay,
    `StableHeat.spectral,
    `Manuscript.Details.deficit_decay,
    `Manuscript.Details.norm_decay,
    `Manuscript.Details.uniform_error,
    `Manuscript.proposition23,
    `Manuscript.Details.fixed_lag,
    `Manuscript.Details.gronwall_bounds,
    `StableHeat.Lambda_strict, `StableHeat.Lambda_continuous]
  let (n, ax) ← traceDependencies env #[root] false needed excluded
  unless ax == allowed.qsort Name.lt do throwError "Unexpected axioms"
  IO.println s!"Checked {root} : Manuscript.Proposition23, closure = {n}"
  IO.println s!"  Required dependencies found = {needed}"
  IO.println s!"  Excluded dependencies absent = {excluded}"


set_option maxHeartbeats 20000000 in
run_cmd do
  let env ← getEnv
  let root := `Manuscript.lemma24_by_energy
  let some (.thmInfo decl) := env.toKernelEnv.find? root | throwError "Missing target"
  unless decl.type.isConstOf `Manuscript.Lemma24 do throwError "Target type mismatch"
  let needed := #[`Manuscript.Projection.strong_evolution,
    `Manuscript.Projection.point_gap,
    `StableHeat.Gap.heat_energy,
    `Manuscript.LinearEstimate.weighted_envelope,
    `Manuscript.LinearEstimate.Subheat.free,
    `Manuscript.LinearEstimate.Subheat.local_sink,
    `Manuscript.LinearEstimate.fatou_right,
    `Manuscript.LinearEstimate.Subheat.loss_lower,
    `Manuscript.LinearEstimate.Subheat.sandwiched,
    `Manuscript.LinearEstimate.Subheat.sink_energy,
    `Manuscript.LinearEstimate.sink_integral,
    `Manuscript.LinearEstimate.Killed.sink_slope,
    `Manuscript.LinearEstimate.Subheat.gradient_loss,
    `Manuscript.LinearEstimate.Killed.energy_slope,
    `Manuscript.LinearEstimate.Subheat.gaussian,
    `Manuscript.LinearEstimate.Subheat.energy_cont,
    `Manuscript.LinearEstimate.Subheat.slope_limit,
    `Manuscript.LinearEstimate.Killed.energy_decay,
    `Manuscript.LinearEstimate.Killed.norm_decay,
    `Manuscript.LinearEstimate.norm_dilation,
    `Manuscript.LinearEstimate.mean_bound,
    `Manuscript.LinearEstimate.mass_eq,
    `Manuscript.LinearEstimate.smooth_mass,
    `Manuscript.LinearEstimate.Killed.last_unit,
    `Manuscript.LinearEstimate.Killed.late,
    `Manuscript.LinearEstimate.Subheat.early,
    `Manuscript.LinearEstimate.Killed.uniform,
    `Manuscript.LinearEstimate.log_error,
    `Manuscript.LinearEstimate.scaled_error,
    `Manuscript.LinearEstimate.potential_bound,
    `Manuscript.LinearEstimate.factor_derivative,
    `Manuscript.LinearEstimate.Perturbed.absorption,
    `Manuscript.LinearEstimate.Perturbed.remove,
    `Manuscript.LinearEstimate.Perturbed.point_bound,
    `Manuscript.LinearEstimate.uniform_estimate,
    `Manuscript.LinearEstimate.physical]
  let excluded := #[`StableHeat.point_deficit,
    `StableHeat.Profile.deficit,
    `StableHeat.Profile.preliminary_decay,
    `StableHeat.Profile.sharp_decay,
    `StableHeat.spectral,
    `Manuscript.Details.deficit_decay,
    `Manuscript.Details.norm_decay,
    `Manuscript.Details.uniform_error,
    `Manuscript.proposition23,
    `Manuscript.Details.fixed_lag,
    `Manuscript.Details.gronwall_bounds,
    `StableHeat.Lambda_strict, `StableHeat.Lambda_continuous,
    `StableHeat.linear, `StableHeat.Linear.normalized,
    `StableHeat.Linear.kill_error, `Manuscript.lemma24, `Manuscript.Details.linear_error]
  let (n, ax) ← traceDependencies env #[root] false needed excluded
  unless ax == allowed.qsort Name.lt do throwError "Unexpected axioms"
  IO.println s!"Checked {root} : Manuscript.Lemma24, closure = {n}"
  IO.println s!"  Required dependencies found = {needed}"
  IO.println s!"  Excluded dependencies absent = {excluded}"


set_option maxHeartbeats 20000000 in
run_cmd do
  let env ← getEnv
  let root := `Manuscript.lemma24_by_comparison
  let some (.thmInfo decl) := env.toKernelEnv.find? root | throwError "Missing target"
  unless decl.type.isConstOf `Manuscript.Lemma24 do throwError "Target type mismatch"
  let needed := #[`Manuscript.Projection.strong_evolution,
    `Manuscript.Projection.point_gap,
    `StableHeat.Gap.heat_energy,
    `Manuscript.LinearEstimate.weighted_envelope,
    `Manuscript.LinearEstimate.Subheat.free,
    `Manuscript.LinearEstimate.Subheat.local_sink,
    `Manuscript.LinearEstimate.fatou_right,
    `Manuscript.LinearEstimate.Subheat.loss_lower,
    `Manuscript.LinearEstimate.Subheat.sandwiched,
    `Manuscript.LinearEstimate.Subheat.sink_energy,
    `Manuscript.LinearEstimate.sink_integral,
    `Manuscript.LinearEstimate.Killed.sink_slope,
    `Manuscript.LinearEstimate.Subheat.gradient_loss,
    `Manuscript.LinearEstimate.Killed.energy_slope,
    `Manuscript.LinearEstimate.Subheat.gaussian,
    `Manuscript.LinearEstimate.Subheat.energy_cont,
    `Manuscript.LinearEstimate.Subheat.slope_limit,
    `Manuscript.LinearEstimate.Killed.energy_decay,
    `Manuscript.LinearEstimate.Killed.norm_decay,
    `Manuscript.LinearEstimate.norm_dilation,
    `Manuscript.LinearEstimate.mean_bound,
    `Manuscript.LinearEstimate.mass_eq,
    `Manuscript.LinearEstimate.smooth_mass,
    `Manuscript.LinearEstimate.Subheat.early,
    `Manuscript.LinearEstimate.log_error,
    `Manuscript.LinearEstimate.scaled_error,
    `Manuscript.LinearEstimate.factor_derivative,
    `Manuscript.LinearEstimate.Perturbed.absorption,
    `Manuscript.LinearEstimate.Perturbed.remove,
    `StableHeat.Mix.Linear.Clip.solution,
    `Manuscript.LinearEstimate.continuous_J,
    `Manuscript.LinearEstimate.Setup.clip,
    `Manuscript.LinearEstimate.extend_clock,
    `Manuscript.LinearEstimate.Setup.evolve,
    `Manuscript.LinearEstimate.Evolution.cont,
    `Manuscript.LinearEstimate.Evolution.gaussian,
    `Manuscript.LinearEstimate.first_by_value,
    `Manuscript.LinearEstimate.Setup.lap_bound,
    `Manuscript.LinearEstimate.Setup.deriv_bound,
    `Manuscript.LinearEstimate.Setup.kernel_below,
    `Manuscript.LinearEstimate.Evolution.below_root,
    `Manuscript.LinearEstimate.Evolution.contact,
    `Manuscript.LinearEstimate.Evolution.restart,
    `Manuscript.LinearEstimate.guarded,
    `Manuscript.LinearEstimate.Evolution.source_derivative,
    `Manuscript.LinearEstimate.Evolution.classical,
    `Manuscript.LinearEstimate.Evolution.gradient,
    `Manuscript.LinearEstimate.Evolution.compare,
    `Manuscript.LinearEstimate.Evolution.orbit,
    `Manuscript.LinearEstimate.Evolution.generator,
    `Manuscript.LinearEstimate.uniform_correction,
    `Manuscript.LinearEstimate.Setup.integrable,
    `Manuscript.LinearEstimate.Perturbed.gaussian_decay,
    `Manuscript.LinearEstimate.Subheat.final_smoothing,
    `Manuscript.LinearEstimate.Subheat.close_late,
    `Manuscript.LinearEstimate.Perturbed.comparison,
    `Manuscript.LinearEstimate.Comparison.bound,
    `Manuscript.LinearEstimate.via_maximum,
    `Manuscript.LinearEstimate.by_comparison,
    `Manuscript.LinearEstimate.transported]
  let excluded := #[`StableHeat.point_deficit,
    `StableHeat.Profile.deficit,
    `StableHeat.Profile.preliminary_decay,
    `StableHeat.Profile.sharp_decay,
    `StableHeat.spectral,
    `Manuscript.Details.deficit_decay,
    `Manuscript.Details.norm_decay,
    `Manuscript.Details.uniform_error,
    `Manuscript.proposition23,
    `Manuscript.Details.fixed_lag,
    `Manuscript.Details.gronwall_bounds,
    `StableHeat.Lambda_strict, `StableHeat.Lambda_continuous,
    `StableHeat.linear, `StableHeat.Linear.normalized,
    `StableHeat.Linear.kill_error, `Manuscript.lemma24, `Manuscript.Details.linear_error,
    `Manuscript.lemma24_by_energy,
    `Manuscript.LinearEstimate.Killed.last_unit,
    `Manuscript.LinearEstimate.Killed.late,
    `Manuscript.LinearEstimate.Killed.uniform,
    `Manuscript.LinearEstimate.potential_bound,
    `Manuscript.LinearEstimate.Perturbed.point_bound,
    `Manuscript.LinearEstimate.uniform_estimate,
    `Manuscript.LinearEstimate.physical]
  let (n, ax) ← traceDependencies env #[root] false needed excluded
  unless ax == allowed.qsort Name.lt do throwError "Unexpected axioms"
  IO.println s!"Checked {root} : Manuscript.Lemma24, closure = {n}"
  IO.println s!"  Required dependencies found = {needed}"
  IO.println s!"  Excluded dependencies absent = {excluded}"


set_option maxHeartbeats 20000000 in
run_cmd do
  let env ← getEnv
  let root := `Manuscript.lemma25_by_gap
  let some (.thmInfo decl) := env.toKernelEnv.find? root | throwError "Missing target"
  unless decl.type.isConstOf `Manuscript.Lemma25 do throwError "Target type mismatch"
  let needed := #[`Manuscript.Details.low_chain,
    `Manuscript.Details.gap_dominates,
    `Manuscript.Details.gap_scale,
    `Manuscript.Projection.point_gap,
    `Manuscript.Details.laplace_above_zero,
    `Manuscript.Details.atom_limit,
    `Manuscript.Details.top_data,
    `Manuscript.Details.laplace_tends,
    `Manuscript.Details.source_tends,
    `StableHeat.SPDE.Solution.density_point,
    `StableHeat.SPDE.Solution.point_laplace]
  let excluded := #[`Manuscript.lemma25,
    `Manuscript.point_distribution,
    `Manuscript.existence,
    `StableHeat.Statement.small_density,
    `StableHeat.SPDE.Solution.small_density,
    `StableHeat.SPDE.Solution.density_atom,
    `StableHeat.SPDE.Solution.positive_laplace,
    `StableHeat.SPDE.infinite_data,
    `StableHeat.point_deficit,
    `StableHeat.SPDE.strip_deficit,
    `StableHeat.spectral]
  let (n, ax) ← traceDependencies env #[root] false needed excluded
  unless ax == allowed.qsort Name.lt do throwError "Unexpected axioms"
  IO.println s!"Checked {root} : Manuscript.Lemma25, closure = {n}"
  IO.println s!"  Required dependencies found = {needed}"
  IO.println s!"  Excluded dependencies absent = {excluded}"


set_option maxHeartbeats 20000000 in
run_cmd do
  let env ← getEnv
  let root := `Manuscript.lemma26_by_comparison
  let some (.thmInfo decl) := env.toKernelEnv.find? root | throwError "Missing target"
  unless decl.type.isConstOf `Manuscript.Lemma26 do throwError "Target type mismatch"
  let needed := #[`Manuscript.Details.window_uniform,
    `Manuscript.Details.joint_positive,
    `Manuscript.Details.window_propagate,
    `Manuscript.Details.joint_propagate,
    `Manuscript.Details.transported_at,
    `Manuscript.Details.joint_initial,
    `Manuscript.Details.window_initial,
    `Manuscript.Details.weighted_limit,
    `Manuscript.Details.avg_limit,
    `Manuscript.Details.increment_monotone,
    `Manuscript.Details.increment_limit,
    `Manuscript.Details.integral_quotient,
    `Manuscript.Details.time_floor,
    `Manuscript.Details.early_bound,
    `Manuscript.Details.window_cost,
    `Manuscript.Details.window_late,
    `Manuscript.Details.early_probability,
    `StableHeat.SPDE.Solution.window_chain,
    `StableHeat.SPDE.Solution.laplace_quotient,
    `StableHeat.SPDE.Solution.heat_first_moment,
    `StableHeat.SPDE.all_times,
    `Manuscript.LinearEstimate.transported,
    `Manuscript.LinearEstimate.Perturbed.comparison,
    `Manuscript.LinearEstimate.Evolution.generator,
    `Manuscript.Projection.point_gap]
  let excluded := #[`Manuscript.lemma26,
    `Manuscript.uniform_small,
    `Manuscript.point_distribution,
    `Manuscript.existence,
    `StableHeat.Statement.joint,
    `StableHeat.Statement.very_small,
    `StableHeat.SPDE.Solution.joint,
    `StableHeat.SPDE.Solution.very_small,
    `StableHeat.SPDE.joint_estimate,
    `StableHeat.SPDE.wide_estimate,
    `StableHeat.SPDE.Solution.weighted,
    `Manuscript.Details.linear_at,
    `StableHeat.linear,
    `StableHeat.Linear.weak_linear,
    `StableHeat.point_deficit,
    `StableHeat.spectral]
  let (n, ax) ← traceDependencies env #[root] false needed excluded
  unless ax == allowed.qsort Name.lt do throwError "Unexpected axioms"
  IO.println s!"Checked {root} : Manuscript.Lemma26, closure = {n}"
  IO.println s!"  Required dependencies found = {needed}"
  IO.println s!"  Excluded dependencies absent = {excluded}"


set_option maxHeartbeats 40000000 in
run_cmd do
  let env ← getEnv
  let root := `Manuscript.proposition27_by_ordered_limits
  let some (.thmInfo decl) := env.toKernelEnv.find? root | throwError "Missing target"
  unless decl.type.isConstOf `Manuscript.Proposition27 do throwError "Target type mismatch"
  let needed := #[`Manuscript.Details.jump_quadratic,
    `Manuscript.Details.grad_along,
    `Manuscript.Details.shift_segment,
    `Manuscript.Details.gradient_upper,
    `Manuscript.Details.shift_grad_change,
    `Manuscript.Details.shift_hessian,
    `Manuscript.Details.gradient_change,
    `Manuscript.Details.shift_smooth,
    `StableHeat.Physical.priced_control_hessian,
    `StableHeat.Physical.rate_control_hessian,
    `StableHeat.Physical.J_control_hessian,
    `StableHeat.Physical.J_time_hessian,
    `StableHeat.Physical.charge_envelope_hessian,
    `StableHeat.Jump.Tune.rem_cost_hessian,
    `StableHeat.Physical.setup_hessian,
    `StableHeat.Physical.transport_hessian,
    `StableHeat.Physical.characteristic_hessian,
    `StableHeat.Physical.carry_eq_hessian,
    `StableHeat.Physical.full_law_hessian,
    `StableHeat.Physical.remove_hessian,
    `StableHeat.Physical.major_bound_hessian,
    `StableHeat.Physical.shifted_law_hessian,
    `StableHeat.Physical.bounded_rem_hessian,
    `StableHeat.Physical.transport_int_hessian,
    `StableHeat.Physical.increments_by_integration,
    `StableHeat.Physical.deficit_L1,
    `StableHeat.Physical.av_L1,
    `StableHeat.Physical.smoothed_L1,
    `StableHeat.Physical.both_norms,
    `StableHeat.Physical.jensen_formula,
    `StableHeat.Physical.derivative_by_drift,
    `StableHeat.Physical.heat_increment,
    `StableHeat.Physical.deficit_on_closed,
    `Manuscript.Details.score_integral_deriv,
    `Manuscript.Details.subinterval_drift,
    `Manuscript.Details.smoothed_state,
    `Manuscript.Details.resolve_mark,
    `Manuscript.Details.linearized_width,
    `Manuscript.Details.tangent_error,
    `Manuscript.Details.mark_by_calculus,
    `Manuscript.Details.vertical_charge,
    `Manuscript.Details.scalar_estimate,
    `Manuscript.Details.compensator_calculus,
    `Manuscript.Details.split_calculus,
    `Manuscript.Details.bias_low,
    `Manuscript.Details.bias_high,
    `Manuscript.Details.high_by_slope,
    `Manuscript.Details.small_difference_exact,
    `Manuscript.Details.large_remainder,
    `Manuscript.Details.normal_fraction,
    `Manuscript.Details.coefficient_one,
    `Manuscript.Details.chord_convex,
    `StableHeat.Jump.Tune.flux_integral_calculus,
    `StableHeat.Jump.Tune.weighted_bound_calculus,
    `StableHeat.Jump.Tune.J_int_calculus,
    `Manuscript.Projection.raw_lambda,
    `Manuscript.Details.ordered_unique,
    `Manuscript.Details.ordered_state,
    `Manuscript.Details.ordered_mesh,
    `Manuscript.Details.strict_average,
    `Manuscript.Details.tonelli_bound,
    `Manuscript.Details.log_integral_finite,
    `Manuscript.Details.strict_control,
    `Manuscript.Details.minor_wj,
    `Manuscript.Details.left_minor,
    `Manuscript.Details.right_minor,
    `Manuscript.Details.central_minor,
    `Manuscript.Details.sharpened_ray,
    `Manuscript.Details.separated_levy,
    `Manuscript.Details.analytic_minimum,
    `Manuscript.Details.extend_affine,
    `Manuscript.Details.layer_absorption,
    `Manuscript.Details.source_by_layers,
    `Manuscript.Details.gap_average,
    `Manuscript.Details.exact_residual,
    `Manuscript.Details.cost_average,
    `Manuscript.Details.three_windows,
    `Manuscript.Details.small_windows,
    `Manuscript.Details.low_series_bound,
    `Manuscript.Details.high_series_bound,
    `Manuscript.Details.lower_chain,
    `Manuscript.Details.upper_chain,
    `StableHeat.Bands.windows_direct,
    `StableHeat.Bands.lower_moment_direct,
    `StableHeat.Bands.upper_moment_direct,
    `StableHeat.Bands.neighbor_direct,
    `StableHeat.SPDE.Solution.joint_direct,
    `StableHeat.SPDE.Solution.very_small_direct,
    `StableHeat.SPDE.Solution.small_density_direct,
    `Manuscript.Details.joint_positive,
    `Manuscript.Details.zero_average,
    `Manuscript.Details.window_uniform,
    `Manuscript.Details.low_chain,
    `Manuscript.Details.laplace_tends,
    `Manuscript.Details.gap_scale,
    `Manuscript.LinearEstimate.transported,
    `Manuscript.LinearEstimate.Perturbed.comparison,
    `Manuscript.Projection.point_gap,
    `Manuscript.Projection.strong_evolution,
    `Manuscript.Projection.continuous_by_trial,
    `Manuscript.Projection.strict_by_trial,
    `StableHeat.spectral_by_energy,
    `StableHeat.Balance.Increment.weighted_between,
    `StableHeat.Balance.Increment.weighted_by_limit,
    `StableHeat.Balance.lower_endpoint,
    `Manuscript.Details.terminal_short,
    `Manuscript.Details.ordered_scales,
    `Manuscript.Details.strict_limit,
    `Manuscript.Details.equality_limit,
    `Manuscript.Details.normalize,
    `Manuscript.Details.damping_range,
    `Manuscript.Details.terminal_comparison,
    `Manuscript.Details.pulse_bound,
    `Manuscript.Details.pulse_noise,
    `Manuscript.Details.pulse_input,
    `Manuscript.Details.weak_terminal,
    `Manuscript.Details.uniform_short_time,
    `Manuscript.Details.first_moment,
    `Manuscript.Details.heat_power_mass,
    `Manuscript.Details.weighted_holder,
    `StableHeat.SPDE.of_fixed_times]
  let excluded := #[`StableHeat.Physical.priced_control,
    `StableHeat.Physical.rate_control,
    `StableHeat.Physical.J_control,
    `StableHeat.Physical.J_time,
    `StableHeat.Physical.charge_envelope,
    `StableHeat.Jump.Tune.rem_cost,
    `StableHeat.Physical.setup,
    `StableHeat.Physical.transport,
    `StableHeat.Physical.characteristic,
    `StableHeat.Physical.carry_eq,
    `StableHeat.Physical.full_law,
    `StableHeat.Physical.remove,
    `StableHeat.Physical.major_bound,
    `StableHeat.Physical.shifted_law,
    `StableHeat.Physical.bounded_rem,
    `StableHeat.Physical.transport_int,
    `StableHeat.Physical.increments,
    `StableHeat.Physical.deficit_limit,
    `StableHeat.Physical.smooth_limit,
    `StableHeat.Physical.physical_pointwise,
    `StableHeat.Jump.Tune.compensator,
    `StableHeat.Jump.Tune.mark_budget,
    `StableHeat.Jump.Tune.high_point,
    `StableHeat.Jump.Tune.weighted_bound,
    `StableHeat.Jump.Tune.flux_integral,
    `StableHeat.Jump.Tune.J_int,
    `Manuscript.proposition27,
    `Manuscript.lemma25,
    `Manuscript.lemma26,
    `Manuscript.lemma28,
    `Manuscript.lemma29,
    `Manuscript.lemma211,
    `Manuscript.lemma212,
    `StableHeat.Statement.eigenvalue_eq,
    `StableHeat.Statement.isProfile_iff,
    `StableHeat.SPDE.Solution.joint,
    `StableHeat.SPDE.Solution.very_small,
    `StableHeat.SPDE.Solution.small_density,
    `StableHeat.SPDE.joint_estimate,
    `StableHeat.SPDE.wide_estimate,
    `StableHeat.SPDE.Solution.weighted,
    `StableHeat.Linear.weak_linear,
    `StableHeat.linear,
    `StableHeat.point_deficit,
    `StableHeat.spectral,
    `StableHeat.Lambda_strict,
    `StableHeat.Lambda_continuous,
    `StableHeat.Bands.low_zone,
    `StableHeat.Bands.neighbor_zone,
    `StableHeat.Bands.upper_moment,
    `StableHeat.Bands.lower_moment,
    `StableHeat.Bands.windows,
    `StableHeat.Bands.heat_windows,
    `StableHeat.Jump.good_times,
    `StableHeat.Jump.Tune.R_budget,
    `StableHeat.Both.square_lower,
    `StableHeat.Both.Wj_minor,
    `StableHeat.Geometric.inputs,
    `StableHeat.Balance.Increment.weighted]
  let (n, ax) ← traceDependencies env #[root] false needed excluded
  unless ax == allowed.qsort Name.lt do throwError "Unexpected axioms"
  IO.println s!"Checked {root} : Manuscript.Proposition27, closure = {n}"
  IO.println s!"  Required dependencies found = {needed}"
  IO.println s!"  Excluded dependencies absent = {excluded}"


set_option maxHeartbeats 30000000 in
run_cmd do
  let env ← getEnv
  let root := `Manuscript.lemma210_by_calculus
  let some (.thmInfo decl) := env.toKernelEnv.find? root | throwError "Missing target"
  unless decl.type.isConstOf `Manuscript.Lemma210 do throwError "Target type mismatch"
  let needed := #[`Manuscript.pointwise_calculus,
    `Manuscript.Details.resolve_mark,
    `Manuscript.Details.tangent_error,
    `Manuscript.Details.linearized_width,
    `Manuscript.Details.vertical_charge,
    `Manuscript.Details.scalar_estimate,
    `Manuscript.Details.one_sided_integrated,
    `Manuscript.Details.split_powers,
    `Manuscript.Details.horizontal_price,
    `Manuscript.Details.vertical_price,
    `Manuscript.Details.mark_by_calculus,
    `Manuscript.Details.charge_calculus,
    `Manuscript.Details.compensator_calculus,
    `Manuscript.Details.cost_constant_le,
    `Manuscript.Details.bias_low,
    `Manuscript.Details.slope_tail,
    `Manuscript.Details.bias_high,
    `Manuscript.Details.split_calculus,
    `StableHeat.Jump.Tune.comp_average_calculus,
    `Manuscript.Details.high_series_bound,
    `Manuscript.Details.low_series_bound,
    `Manuscript.Details.window_uniform,
    `Manuscript.Details.joint_positive,
    `Manuscript.Projection.raw_rate]
  let excluded := #[`Manuscript.lemma210,
    `Manuscript.Remainders.pointwise_estimate,
    `StableHeat.Jump.Tune.charge_budget,
    `StableHeat.Jump.Tune.compensator,
    `StableHeat.Jump.Tune.mark_budget,
    `StableHeat.Jump.Tune.split_error,
    `StableHeat.Jump.Tune.comp_average,
    `StableHeat.Jump.Tune.bias_budget,
    `StableHeat.Jump.Tune.J_int,
    `StableHeat.SPDE.Solution.joint,
    `StableHeat.SPDE.Solution.very_small,
    `StableHeat.point_deficit,
    `StableHeat.spectral]
  let (n, ax) ← traceDependencies env #[root] false needed excluded
  unless ax == allowed.qsort Name.lt do throwError "Unexpected axioms"
  IO.println s!"Checked {root} : Manuscript.Lemma210, closure = {n}"
  IO.println s!"  Required dependencies found = {needed}"
  IO.println s!"  Excluded dependencies absent = {excluded}"


set_option maxHeartbeats 30000000 in
run_cmd do
  let env ← getEnv
  let root := `Manuscript.lemma211_by_layers
  let some (.thmInfo decl) := env.toKernelEnv.find? root | throwError "Missing target"
  unless decl.type.isConstOf `Manuscript.Lemma211 do throwError "Target type mismatch"
  let needed := #[`Manuscript.Details.high_by_slope,
    `Manuscript.Details.small_difference_exact,
    `Manuscript.Details.large_coefficient,
    `Manuscript.Details.large_remainder,
    `Manuscript.Details.normal_fraction,
    `Manuscript.Details.slope_bounds,
    `Manuscript.Details.coefficient_one,
    `Manuscript.Details.chord_convex,
    `Manuscript.Details.source_layer_budget,
    `Manuscript.Details.source_by_layers,
    `Manuscript.Details.layer_swap,
    `Manuscript.Details.tier_bound,
    `Manuscript.Details.thin_average,
    `StableHeat.Jump.good_times_direct,
    `StableHeat.SPDE.Solution.joint_direct,
    `StableHeat.SPDE.Solution.small_density_direct,
    `Manuscript.Projection.raw_rate]
  let excluded := #[`Manuscript.lemma211,
    `StableHeat.Jump.Tune.high_point,
    `StableHeat.Jump.Tune.source_budget,
    `StableHeat.Jump.good_at,
    `StableHeat.Jump.good_times,
    `StableHeat.SPDE.Solution.joint,
    `StableHeat.SPDE.Solution.small_density,
    `StableHeat.point_deficit,
    `StableHeat.spectral]
  let (n, ax) ← traceDependencies env #[root] false needed excluded
  unless ax == allowed.qsort Name.lt do throwError "Unexpected axioms"
  IO.println s!"Checked {root} : Manuscript.Lemma211, closure = {n}"
  IO.println s!"  Required dependencies found = {needed}"
  IO.println s!"  Excluded dependencies absent = {excluded}"


set_option maxHeartbeats 30000000 in
run_cmd do
  let env ← getEnv
  let root := `Manuscript.lemma213_by_integration
  let some (.thmInfo decl) := env.toKernelEnv.find? root | throwError "Missing target"
  unless decl.type.isConstOf `Manuscript.Lemma213 do throwError "Target type mismatch"
  let needed := #[`Manuscript.Details.jump_quadratic,
    `Manuscript.Details.grad_along,
    `Manuscript.Details.shift_segment,
    `Manuscript.Details.gradient_upper,
    `Manuscript.Details.shift_grad_change,
    `Manuscript.Details.shift_hessian,
    `Manuscript.Details.gradient_change,
    `Manuscript.Details.shift_smooth,
    `StableHeat.Physical.priced_control_hessian,
    `StableHeat.Physical.rate_control_hessian,
    `StableHeat.Physical.J_control_hessian,
    `StableHeat.Physical.J_time_hessian,
    `StableHeat.Physical.charge_envelope_hessian,
    `StableHeat.Jump.Tune.rem_cost_hessian,
    `StableHeat.Physical.setup_hessian,
    `StableHeat.Physical.transport_hessian,
    `StableHeat.Physical.characteristic_hessian,
    `StableHeat.Physical.carry_eq_hessian,
    `StableHeat.Physical.full_law_hessian,
    `StableHeat.Physical.remove_hessian,
    `StableHeat.Physical.major_bound_hessian,
    `StableHeat.Physical.shifted_law_hessian,
    `StableHeat.Physical.bounded_rem_hessian,
    `StableHeat.Physical.transport_int_hessian,
    `StableHeat.Physical.identity_by_integration,
    `StableHeat.Physical.increments_by_integration,
    `StableHeat.Physical.deficit_L1,
    `StableHeat.Physical.av_L1,
    `StableHeat.Physical.smoothed_L1,
    `StableHeat.Physical.both_norms,
    `StableHeat.Physical.jensen_formula,
    `StableHeat.Physical.derivative_by_drift,
    `StableHeat.Physical.heat_increment,
    `StableHeat.Physical.deficit_on_closed,
    `Manuscript.Details.score_integral_deriv,
    `Manuscript.Details.subinterval_drift,
    `StableHeat.Jump.Tune.flux_integral_calculus]
  let excluded := #[`StableHeat.Physical.priced_control,
    `StableHeat.Physical.rate_control,
    `StableHeat.Physical.J_control,
    `StableHeat.Physical.J_time,
    `StableHeat.Physical.charge_envelope,
    `StableHeat.Jump.Tune.rem_cost,
    `StableHeat.Physical.setup,
    `StableHeat.Physical.transport,
    `StableHeat.Physical.characteristic,
    `StableHeat.Physical.carry_eq,
    `StableHeat.Physical.full_law,
    `StableHeat.Physical.remove,
    `StableHeat.Physical.major_bound,
    `StableHeat.Physical.shifted_law,
    `StableHeat.Physical.bounded_rem,
    `StableHeat.Physical.transport_int,
    `Manuscript.lemma213,
    `StableHeat.Physical.increments,
    `StableHeat.Physical.deficit_limit,
    `StableHeat.Physical.smooth_limit,
    `StableHeat.Physical.physical_pointwise,
    `StableHeat.Jump.Tune.J_int,
    `StableHeat.Jump.Tune.mark_budget]
  let (n, ax) ← traceDependencies env #[root] false needed excluded
  unless ax == allowed.qsort Name.lt do throwError "Unexpected axioms"
  IO.println s!"Checked {root} : Manuscript.Lemma213, closure = {n}"
  IO.println s!"  Required dependencies found = {needed}"
  IO.println s!"  Excluded dependencies absent = {excluded}"


set_option maxHeartbeats 30000000 in
run_cmd do
  let env ← getEnv
  let root := `Manuscript.lemma213_by_fixed_tests
  let some (.thmInfo decl) := env.toKernelEnv.find? root | throwError "Missing target"
  unless decl.type.isConstOf `Manuscript.Lemma213 do throwError "Target type mismatch"
  let needed := #[`StableHeat.Physical.identity_by_fixed_tests,
    `StableHeat.Physical.increments_by_fixed_tests,
    `StableHeat.Physical.deficit_L1,
    `StableHeat.Physical.av_L1,
    `StableHeat.Physical.smoothed_L1,
    `StableHeat.Physical.both_norms,
    `StableHeat.Physical.jensen_formula,
    `StableHeat.Physical.derivative_from_fixed_tests,
    `StableHeat.Physical.heat_increment,
    `StableHeat.Physical.deficit_on_closed,
    `Manuscript.Details.score_integral_deriv,
    `Manuscript.Details.heat_laplacian,
    `Manuscript.Details.M_slope,
    `Manuscript.Details.heat_smooth_test,
    `Manuscript.Details.moving_derivatives,
    `StableHeat.Physical.flux_down_to_zero,
    `StableHeat.Physical.price_estimate,
    `StableHeat.Physical.jumpAt_bound,
    `StableHeat.Physical.chargeAt_bound,
    `Manuscript.Details.regularized_rate,
    `StableHeat.Physical.static_balance,
    `StableHeat.Physical.stationary_weighted,
    `StableHeat.Physical.static_subinterval,
    `StableHeat.Physical.weighted_primitive,
    `StableHeat.Physical.weightedPay_cap,
    `StableHeat.Physical.offset_deriv,
    `StableHeat.Physical.pay_diff,
    `StableHeat.Physical.stationary_law,
    `StableHeat.Physical.fixed_calculus,
    `StableHeat.Physical.fixed_drift_law,
    `StableHeat.Physical.shifted_law_drift,
    `StableHeat.Physical.remove_drift,
    `StableHeat.Physical.fixed_no_drift,
    `StableHeat.Physical.fixedFees_int,
    `StableHeat.Physical.major_bound_hessian,
    `StableHeat.Jump.Tune.rem_cost_hessian,
    `Manuscript.Details.shift_hessian,
    `Manuscript.Details.gradient_upper,
    `Manuscript.Details.jump_quadratic]
  let excluded := #[`Manuscript.lemma213,
    `Manuscript.lemma213_by_integration,
    `StableHeat.Physical.increments,
    `StableHeat.Physical.setup,
    `StableHeat.Physical.transport,
    `StableHeat.Physical.characteristic,
    `StableHeat.Physical.setup_hessian,
    `StableHeat.Physical.transport_hessian,
    `StableHeat.Physical.characteristic_hessian,
    `StableHeat.Physical.deficit_limit,
    `StableHeat.Physical.smooth_limit,
    `StableHeat.Physical.physical_pointwise,
    `StableHeat.Jump.Tune.J_int,
    `StableHeat.Jump.Tune.mark_budget,
    `StableHeat.Jump.Tune.rem_cost]
  let (n, ax) ← traceDependencies env #[root] false needed excluded
  unless ax == allowed.qsort Name.lt do throwError "Unexpected axioms"
  IO.println s!"Checked {root} : Manuscript.Lemma213, closure = {n}"
  IO.println s!"  Required dependencies found = {needed}"
  IO.println s!"  Excluded dependencies absent = {excluded}"


set_option maxHeartbeats 40000000 in
run_cmd do
  let env ← getEnv
  let root := `Manuscript.proposition27_by_fixed_tests
  let some (.thmInfo decl) := env.toKernelEnv.find? root | throwError "Missing target"
  unless decl.type.isConstOf `Manuscript.Proposition27 do throwError "Target type mismatch"
  let needed := #[`Manuscript.Details.jump_quadratic,
    `Manuscript.Details.grad_along,
    `Manuscript.Details.shift_segment,
    `Manuscript.Details.gradient_upper,
    `Manuscript.Details.shift_grad_change,
    `Manuscript.Details.shift_hessian,
    `Manuscript.Details.gradient_change,
    `Manuscript.Details.shift_smooth,
    `StableHeat.Jump.Tune.rem_cost_hessian,
    `StableHeat.Physical.major_bound_hessian,
    `StableHeat.Physical.bounded_rem_hessian,
    `StableHeat.Physical.deficit_L1,
    `StableHeat.Physical.av_L1,
    `StableHeat.Physical.smoothed_L1,
    `StableHeat.Physical.both_norms,
    `StableHeat.Physical.jensen_formula,
    `StableHeat.Physical.heat_increment,
    `StableHeat.Physical.deficit_on_closed,
    `Manuscript.Details.score_integral_deriv,
    `Manuscript.Details.smoothed_state,
    `Manuscript.Details.resolve_mark,
    `Manuscript.Details.linearized_width,
    `Manuscript.Details.tangent_error,
    `Manuscript.Details.mark_by_calculus,
    `Manuscript.Details.vertical_charge,
    `Manuscript.Details.scalar_estimate,
    `Manuscript.Details.compensator_calculus,
    `Manuscript.Details.split_calculus,
    `Manuscript.Details.bias_low,
    `Manuscript.Details.bias_high,
    `Manuscript.Details.high_by_slope,
    `Manuscript.Details.small_difference_exact,
    `Manuscript.Details.large_remainder,
    `Manuscript.Details.normal_fraction,
    `Manuscript.Details.coefficient_one,
    `Manuscript.Details.chord_convex,
    `StableHeat.Jump.Tune.flux_integral_calculus,
    `StableHeat.Jump.Tune.weighted_bound_calculus,
    `StableHeat.Jump.Tune.J_int_calculus,
    `Manuscript.Projection.raw_lambda,
    `Manuscript.Details.ordered_state,
    `Manuscript.Details.ordered_mesh,
    `Manuscript.Details.strict_average,
    `Manuscript.Details.tonelli_bound,
    `Manuscript.Details.log_integral_finite,
    `Manuscript.Details.strict_control,
    `Manuscript.Details.minor_wj,
    `Manuscript.Details.left_minor,
    `Manuscript.Details.right_minor,
    `Manuscript.Details.central_minor,
    `Manuscript.Details.sharpened_ray,
    `Manuscript.Details.separated_levy,
    `Manuscript.Details.analytic_minimum,
    `Manuscript.Details.extend_affine,
    `Manuscript.Details.layer_absorption,
    `Manuscript.Details.source_by_layers,
    `Manuscript.Details.gap_average,
    `Manuscript.Details.exact_residual,
    `Manuscript.Details.cost_average,
    `Manuscript.Details.three_windows,
    `Manuscript.Details.small_windows,
    `Manuscript.Details.low_series_bound,
    `Manuscript.Details.high_series_bound,
    `Manuscript.Details.lower_chain,
    `Manuscript.Details.upper_chain,
    `StableHeat.Bands.windows_direct,
    `StableHeat.Bands.lower_moment_direct,
    `StableHeat.Bands.upper_moment_direct,
    `StableHeat.Bands.neighbor_direct,
    `StableHeat.SPDE.Solution.joint_direct,
    `StableHeat.SPDE.Solution.very_small_direct,
    `StableHeat.SPDE.Solution.small_density_direct,
    `Manuscript.Details.joint_positive,
    `Manuscript.Details.zero_average,
    `Manuscript.Details.window_uniform,
    `Manuscript.Details.low_chain,
    `Manuscript.Details.laplace_tends,
    `Manuscript.Details.gap_scale,
    `Manuscript.LinearEstimate.transported,
    `Manuscript.LinearEstimate.Perturbed.comparison,
    `Manuscript.Projection.point_gap,
    `Manuscript.Projection.strong_evolution,
    `Manuscript.Projection.continuous_by_trial,
    `Manuscript.Projection.strict_by_trial,
    `StableHeat.spectral_by_energy,
    `StableHeat.Physical.increments_by_fixed_tests,
    `StableHeat.Physical.derivative_from_fixed_tests,
    `Manuscript.Details.heat_laplacian,
    `Manuscript.Details.M_slope,
    `Manuscript.Details.heat_smooth_test,
    `Manuscript.Details.moving_derivatives,
    `StableHeat.Physical.flux_down_to_zero,
    `StableHeat.Physical.price_estimate,
    `StableHeat.Physical.jumpAt_bound,
    `StableHeat.Physical.chargeAt_bound,
    `Manuscript.Details.regularized_rate,
    `StableHeat.Physical.static_balance,
    `StableHeat.Physical.stationary_weighted,
    `StableHeat.Physical.static_subinterval,
    `StableHeat.Physical.weighted_primitive,
    `StableHeat.Physical.weightedPay_cap,
    `StableHeat.Physical.offset_deriv,
    `StableHeat.Physical.pay_diff,
    `StableHeat.Physical.stationary_law,
    `StableHeat.Physical.fixed_calculus,
    `StableHeat.Physical.fixed_drift_law,
    `StableHeat.Physical.shifted_law_drift,
    `StableHeat.Physical.remove_drift,
    `StableHeat.Physical.fixed_no_drift,
    `StableHeat.Physical.fixedFees_int,
    `Manuscript.Details.fixed_unique,
    `Manuscript.Details.HasIncrements,
    `Manuscript.Details.layer_average,
    `Manuscript.Details.terminal_zero,
    `StableHeat.Balance.Increment.weighted_between,
    `StableHeat.Balance.Increment.weighted_by_limit,
    `StableHeat.Balance.lower_endpoint,
    `Manuscript.Details.terminal_short,
    `Manuscript.Details.ordered_scales,
    `Manuscript.Details.strict_limit,
    `Manuscript.Details.equality_limit,
    `Manuscript.Details.normalize,
    `Manuscript.Details.damping_range,
    `Manuscript.Details.terminal_comparison,
    `Manuscript.Details.pulse_bound,
    `Manuscript.Details.pulse_noise,
    `Manuscript.Details.pulse_input,
    `Manuscript.Details.weak_terminal,
    `Manuscript.Details.uniform_short_time,
    `Manuscript.Details.first_moment,
    `Manuscript.Details.heat_power_mass,
    `Manuscript.Details.weighted_holder,
    `StableHeat.SPDE.of_fixed_times]
  let excluded := #[`StableHeat.Physical.priced_control,
    `StableHeat.Physical.rate_control,
    `StableHeat.Physical.J_control,
    `StableHeat.Physical.J_time,
    `StableHeat.Physical.charge_envelope,
    `StableHeat.Jump.Tune.rem_cost,
    `StableHeat.Physical.setup,
    `StableHeat.Physical.transport,
    `StableHeat.Physical.characteristic,
    `StableHeat.Physical.carry_eq,
    `StableHeat.Physical.full_law,
    `StableHeat.Physical.remove,
    `StableHeat.Physical.major_bound,
    `StableHeat.Physical.shifted_law,
    `StableHeat.Physical.bounded_rem,
    `StableHeat.Physical.transport_int,
    `StableHeat.Physical.increments,
    `StableHeat.Physical.deficit_limit,
    `StableHeat.Physical.smooth_limit,
    `StableHeat.Physical.physical_pointwise,
    `StableHeat.Jump.Tune.compensator,
    `StableHeat.Jump.Tune.mark_budget,
    `StableHeat.Jump.Tune.high_point,
    `StableHeat.Jump.Tune.weighted_bound,
    `StableHeat.Jump.Tune.flux_integral,
    `StableHeat.Jump.Tune.J_int,
    `Manuscript.proposition27,
    `Manuscript.lemma25,
    `Manuscript.lemma26,
    `Manuscript.lemma28,
    `Manuscript.lemma29,
    `Manuscript.lemma211,
    `Manuscript.lemma212,
    `StableHeat.Statement.eigenvalue_eq,
    `StableHeat.Statement.isProfile_iff,
    `StableHeat.SPDE.Solution.joint,
    `StableHeat.SPDE.Solution.very_small,
    `StableHeat.SPDE.Solution.small_density,
    `StableHeat.SPDE.joint_estimate,
    `StableHeat.SPDE.wide_estimate,
    `StableHeat.SPDE.Solution.weighted,
    `StableHeat.Linear.weak_linear,
    `StableHeat.linear,
    `StableHeat.point_deficit,
    `StableHeat.spectral,
    `StableHeat.Lambda_strict,
    `StableHeat.Lambda_continuous,
    `StableHeat.Bands.low_zone,
    `StableHeat.Bands.neighbor_zone,
    `StableHeat.Bands.upper_moment,
    `StableHeat.Bands.lower_moment,
    `StableHeat.Bands.windows,
    `StableHeat.Bands.heat_windows,
    `StableHeat.Jump.good_times,
    `StableHeat.Jump.Tune.R_budget,
    `StableHeat.Both.square_lower,
    `StableHeat.Both.Wj_minor,
    `StableHeat.Geometric.inputs,
    `Manuscript.lemma213,
    `Manuscript.lemma213_by_integration,
    `StableHeat.Physical.setup_hessian,
    `StableHeat.Physical.transport_hessian,
    `StableHeat.Physical.characteristic_hessian,
    `Manuscript.proposition27_by_ordered_limits,
    `StableHeat.Physical.priced_control_hessian,
    `StableHeat.Physical.rate_control_hessian,
    `StableHeat.Physical.J_control_hessian,
    `StableHeat.Physical.J_time_hessian,
    `StableHeat.Physical.charge_envelope_hessian,
    `StableHeat.Physical.carry_eq_hessian,
    `StableHeat.Physical.full_law_hessian,
    `StableHeat.Physical.remove_hessian,
    `StableHeat.Physical.shifted_law_hessian,
    `StableHeat.Physical.transport_int_hessian,
    `StableHeat.Physical.increments_by_integration,
    `StableHeat.Physical.derivative_by_drift,
    `Manuscript.Details.subinterval_drift,
    `Manuscript.Details.ordered_unique,
    `StableHeat.Physical.identity_by_fixed_tests,
    `StableHeat.Balance.Increment.weighted]
  let (n, ax) ← traceDependencies env #[root] false needed excluded
  unless ax == allowed.qsort Name.lt do throwError "Unexpected axioms"
  IO.println s!"Checked {root} : Manuscript.Proposition27, closure = {n}"
  IO.println s!"  Required dependencies found = {needed}"
  IO.println s!"  Excluded dependencies absent = {excluded}"


set_option maxHeartbeats 20000000 in
run_cmd do
  let env ← getEnv
  let root := `Manuscript.proposition214_by_pairing
  let some (.thmInfo decl) := env.toKernelEnv.find? root | throwError "Missing target"
  unless decl.type.isConstOf `Manuscript.Proposition214 do throwError "Target type mismatch"
  let needed := #[`Manuscript.Projection.raw_lambda,
    `Manuscript.Enclosure.signs_by_pairing,
    `StableHeat.Cert.table_and_interiors,
    `StableHeat.Cert.slab_verified,
    `StableHeat.Cert.certifiedLower,
    `StableHeat.Cert.certifiedUpper,
    `StableHeat.Cert.Curve.whole_slab,
    `StableHeat.Cert.Curve.taylor,
    `StableHeat.Cert.Curve.nextBox_holds,
    `Manuscript.Enclosure.left_sign,
    `Manuscript.Enclosure.right_sign,
    `Manuscript.Enclosure.continued,
    `Manuscript.Enclosure.stopped,
    `Manuscript.Enclosure.continued_positive,
    `Manuscript.Enclosure.downward,
    `Manuscript.Enclosure.first_zero,
    `Manuscript.Enclosure.trial_lower,
    `Manuscript.Enclosure.trial_upper,
    `Manuscript.Enclosure.read_slope,
    `Manuscript.Enclosure.same_start,
    `Manuscript.Enclosure.strict_order,
    `Manuscript.Enclosure.strictly_larger,
    `Manuscript.Enclosure.slope_order,
    `Manuscript.Enclosure.variation_of_constants,
    `Manuscript.Enclosure.multiplier_deriv,
    `Manuscript.Enclosure.strip_by_sign,
    `Manuscript.Enclosure.flux_by_sign,
    `Manuscript.Enclosure.flux_endpoints,
    `Manuscript.Enclosure.sign_switch,
    `Manuscript.Enclosure.ten_by_decay,
    `Manuscript.Enclosure.lower_gaussian,
    `Manuscript.Enclosure.quarter_decay,
    `Manuscript.Enclosure.half_slope,
    `Manuscript.Enclosure.barrier_speed,
    `Manuscript.Enclosure.Patch.test_H1,
    `Manuscript.Enclosure.Patch.test_weak,
    `Manuscript.Enclosure.folded_integral,
    `Manuscript.Enclosure.Patch.finite,
    `Manuscript.Enclosure.Patch.charges,
    `Manuscript.Enclosure.Patch.d_inner,
    `Manuscript.Enclosure.Patch.d_outer,
    `Manuscript.Enclosure.Patch.no_charge_at_infinity,
    `Manuscript.Enclosure.Patch.cost_at_one,
    `Manuscript.Enclosure.Patch.trial_quotient,
    `Manuscript.Enclosure.Patch.true_quotient,
    `Manuscript.Enclosure.Patch.upper_by_rayleigh,
    `Manuscript.Enclosure.Patch.corrected_pairing,
    `Manuscript.Enclosure.Patch.positive_against,
    `Manuscript.Enclosure.Patch.strict_ground,
    `Manuscript.Enclosure.Patch.two_boundary_terms,
    `Manuscript.Enclosure.Patch.lower_by_pairing,
    `StableHeat.Gap.green,
    `Manuscript.Details.trial_differences]
  let excluded := #[`Manuscript.proposition214,
    `Manuscript.enclosure,
    `StableHeat.Statement.certificate,
    `StableHeat.certificate,
    `StableHeat.Mode.from_upper,
    `StableHeat.Mode.from_lower,
    `StableHeat.Shot.lower_sign,
    `StableHeat.Shot.upper_sign,
    `StableHeat.Shot.below,
    `StableHeat.Shot.above,
    `StableHeat.Shot.order,
    `StableHeat.Profile.U_ten_lt,
    `Manuscript.Details.trial_strict,
    `Manuscript.Details.trial_order]
  let (n, ax) ← traceDependencies env #[root] false needed excluded
  unless ax == allowed.qsort Name.lt do throwError "Unexpected axioms"
  IO.println s!"Checked {root} : Manuscript.Proposition214, closure = {n}"
  IO.println s!"  Required dependencies found = {needed}"
  IO.println s!"  Excluded dependencies absent = {excluded}"


set_option maxHeartbeats 117000000 in
run_cmd do
  let env ← getEnv
  let root := `Manuscript.main_by_fixed_tests
  let some (.thmInfo decl) := env.toKernelEnv.find? root | throwError "Missing target"
  unless decl.type.isConstOf `Manuscript.Theorem12 do throwError "Target type mismatch"
  let needed := #[`Manuscript.Projection.raw_lambda,
    `Manuscript.Enclosure.signs_by_pairing,
    `StableHeat.Cert.table_and_interiors,
    `StableHeat.Cert.slab_verified,
    `StableHeat.Cert.certifiedLower,
    `StableHeat.Cert.certifiedUpper,
    `StableHeat.Cert.Curve.whole_slab,
    `StableHeat.Cert.Curve.taylor,
    `StableHeat.Cert.Curve.nextBox_holds,
    `Manuscript.Enclosure.left_sign,
    `Manuscript.Enclosure.right_sign,
    `Manuscript.Enclosure.continued,
    `Manuscript.Enclosure.stopped,
    `Manuscript.Enclosure.continued_positive,
    `Manuscript.Enclosure.downward,
    `Manuscript.Enclosure.first_zero,
    `Manuscript.Enclosure.trial_lower,
    `Manuscript.Enclosure.trial_upper,
    `Manuscript.Enclosure.read_slope,
    `Manuscript.Enclosure.same_start,
    `Manuscript.Enclosure.strict_order,
    `Manuscript.Enclosure.strictly_larger,
    `Manuscript.Enclosure.slope_order,
    `Manuscript.Enclosure.variation_of_constants,
    `Manuscript.Enclosure.multiplier_deriv,
    `Manuscript.Enclosure.strip_by_sign,
    `Manuscript.Enclosure.flux_by_sign,
    `Manuscript.Enclosure.flux_endpoints,
    `Manuscript.Enclosure.sign_switch,
    `Manuscript.Enclosure.ten_by_decay,
    `Manuscript.Enclosure.lower_gaussian,
    `Manuscript.Enclosure.quarter_decay,
    `Manuscript.Enclosure.half_slope,
    `Manuscript.Enclosure.barrier_speed,
    `Manuscript.Enclosure.Patch.test_H1,
    `Manuscript.Enclosure.Patch.test_weak,
    `Manuscript.Enclosure.folded_integral,
    `Manuscript.Enclosure.Patch.finite,
    `Manuscript.Enclosure.Patch.charges,
    `Manuscript.Enclosure.Patch.d_inner,
    `Manuscript.Enclosure.Patch.d_outer,
    `Manuscript.Enclosure.Patch.no_charge_at_infinity,
    `Manuscript.Enclosure.Patch.cost_at_one,
    `Manuscript.Enclosure.Patch.trial_quotient,
    `Manuscript.Enclosure.Patch.true_quotient,
    `Manuscript.Enclosure.Patch.upper_by_rayleigh,
    `Manuscript.Enclosure.Patch.corrected_pairing,
    `Manuscript.Enclosure.Patch.positive_against,
    `Manuscript.Enclosure.Patch.strict_ground,
    `Manuscript.Enclosure.Patch.two_boundary_terms,
    `Manuscript.Enclosure.Patch.lower_by_pairing,
    `StableHeat.Gap.green,
    `Manuscript.Details.trial_differences,
    `Manuscript.crossing_by_pairing,
    `Manuscript.proposition214_by_pairing,
    `Manuscript.growth_range_by_pairing,
    `Manuscript.Projection.strict_by_trial,
    `Manuscript.Projection.continuous_by_trial,
    `Manuscript.Details.fixed_unique,
    `StableHeat.Physical.increments_by_fixed_tests,
    `StableHeat.Physical.fixed_calculus,
    `StableHeat.Physical.fixed_drift_law,
    `StableHeat.Physical.static_balance,
    `StableHeat.Physical.flux_down_to_zero,
    `Manuscript.Details.shift_hessian,
    `Manuscript.Details.jump_quadratic,
    `StableHeat.Balance.Increment.weighted_by_limit,
    `Manuscript.Details.ordered_scales,
    `Manuscript.Details.terminal_short,
    `Manuscript.Details.ordered_mesh,
    `Manuscript.Details.strict_limit,
    `Manuscript.Details.equality_limit,
    `Manuscript.Details.pulse_bound,
    `Manuscript.Details.strict_average,
    `Manuscript.solution_iff,
    `Manuscript.dynamics_iff,
    `StableHeat.SPDE.zero_solves,
    `Manuscript.zero_by_conditioning,
    `Manuscript.zero_from_conditional,
    `Manuscript.zero_on_rationals,
    `Manuscript.zero_by_transform,
    `Manuscript.zero_conditional,
    `Manuscript.proposition22_by_approximation,
    `Manuscript.Details.direct_marginal,
    `Manuscript.Details.via_marginal,
    `Manuscript.Details.laplace_via_smooth,
    `Manuscript.Details.conditional_mean_first,
    `Manuscript.proposition27_by_fixed_tests,
    `Manuscript.proposition44_by_joint_limit,
    `Manuscript.Mesh.Coupled.separation,
    `Manuscript.Mesh.Coupled.CoupledLaw.solutions,
    `Manuscript.Mesh.Coupled.CoupledLaw.closed_gap,
    `Manuscript.Mesh.Coupled.coupled_extract,
    `Manuscript.Mesh.Coupled.CoupledLaw.independent,
    `StableHeat.Cut.Ranked.second_by_ranks,
    `StableHeat.Cut.Ranked.optional_chain,
    `StableHeat.Cut.Ranked.no_limit_by_rows,
    `StableHeat.Cut.Ranked.estimates_at_scale,
    `StableHeat.Cut.Ranked.paid_mean_by_conditioning,
    `StableHeat.Cut.Ranked.gap_with_estimates,
    `StableHeat.Cut.Ranked.literal_second,
    `StableHeat.Cut.Ranked.literal_deviation,
    `StableHeat.Cut.Ranked.all_literal,
    `StableHeat.Cut.Concentration.stopped_pair,
    `StableHeat.Cut.Concentration.pure_jump_noise,
    `StableHeat.Cut.Concentration.net_integral_cond,
    `StableHeat.Spatial.move_solution,
    `StableHeat.Cut.Ranked.area_fatou,
    `StableHeat.Cut.Ranked.separate_rows,
    `StableHeat.Cut.Ranked.ranked_trials,
    `StableHeat.Selection.Randomized.growth_by_stopping,
    `StableHeat.Selection.Randomized.packing_by_conditioning,
    `StableHeat.Cut.growth_by_stopping,
    `StableHeat.Growth.multi_by_stopping,
    `StableHeat.Growth.Sampling.one_interval_by_stopping,
    `Manuscript.Mesh.compact_uniform,
    `Manuscript.Mesh.two_replacements,
    `StableHeat.Mix.screen_by_projection,
    `StableHeat.Mix.mix_by_projection,
    `Manuscript.lemma33_by_maxima]
  let excluded := #[`Manuscript.proposition214,
    `StableHeat.SPDE.Solution.zero_path,
    `StableHeat.SPDE.Solution.zero_fixed,
    `StableHeat.Cut.Ranked.no_probability_limit,
    `StableHeat.Cut.Ranked.uniform_avoidance,
    `StableHeat.Cut.Ranked.paid_mean,
    `Manuscript.proposition22,
    `Manuscript.proposition27,
    `Manuscript.proposition44,
    `Manuscript.enclosure,
    `StableHeat.Statement.certificate,
    `StableHeat.certificate,
    `StableHeat.Mode.from_upper,
    `StableHeat.Mode.from_lower,
    `StableHeat.Shot.lower_sign,
    `StableHeat.Shot.upper_sign,
    `StableHeat.Shot.below,
    `StableHeat.Shot.above,
    `StableHeat.Shot.order,
    `StableHeat.Profile.U_ten_lt,
    `Manuscript.Details.trial_strict,
    `Manuscript.Details.trial_order,
    `StableHeat.threshold,
    `StableHeat.critical_spec,
    `StableHeat.critical_exists,
    `StableHeat.Statement.eigenvalue_eq,
    `Manuscript.main,
    `Manuscript.main_by_ordered_limits,
    `StableHeat.Restart.main_by_sampling,
    `StableHeat.Cut.Concentration.main_by_area,
    `Manuscript.main_by_conditioning,
    `Manuscript.main_by_stopping,
    `Manuscript.main_by_joint_limit,
    `StableHeat.Statement.main,
    `StableHeat.SPDE.pathwise_unique,
    `Manuscript.Details.ordered_unique,
    `StableHeat.Physical.increments_by_integration,
    `StableHeat.Physical.increments,
    `StableHeat.Physical.setup_hessian,
    `StableHeat.Physical.transport_hessian,
    `StableHeat.Physical.characteristic_hessian,
    `StableHeat.Physical.characteristic,
    `StableHeat.Growth.surge,
    `StableHeat.Cut.Concentration.separation,
    `StableHeat.Cut.growth,
    `StableHeat.Cut.Concentration.separation_by_stopping,
    `StableHeat.Cut.Concentration.separation_by_conditioning,
    `StableHeat.Cut.Concentration.separation_by_sampling,
    `StableHeat.Cut.growth_by_sampling,
    `StableHeat.Growth.Sampling.one_interval_verified]
  let (n, ax) ← traceDependencies env #[root] false needed excluded
  unless ax == allowed.qsort Name.lt do throwError "Unexpected axioms"
  IO.println s!"Checked {root} : Manuscript.Theorem12, closure = {n}"
  IO.println s!"  Required dependencies found = {needed}"
  IO.println s!"  Excluded dependencies absent = {excluded}"


set_option maxHeartbeats 59000000 in
run_cmd do
  let env ← getEnv
  let root := `Manuscript.proposition31_by_counts
  let some (.thmInfo decl) := env.toKernelEnv.find? root | throwError "Missing target"
  unless decl.type.isConstOf `Manuscript.Proposition31 do throwError "Target type mismatch"
  let needed := #[`Manuscript.proposition31_with_band,
    `Manuscript.recordedBand_positive,
    `Manuscript.recordedBand_intensity,
    `StableHeat.Selection.Randomized.eligible_mass,
    `Manuscript.proposition31_with_records,
    `Manuscript.recordBuild,
    `Manuscript.record_convergence,
    `Manuscript.record_equation,
    `Manuscript.record_order,
    `Manuscript.record_L1,
    `Manuscript.cutoff_iff,
    `Manuscript.Mesh.compact_cutoff,
    `Manuscript.Mesh.compact_convergence,
    `Manuscript.Mesh.existence_by_compactness,
    `Manuscript.Mesh.compact_subsequence,
    `Manuscript.Mesh.compactSet_compact,
    `Manuscript.Mesh.compactSet_net,
    `Manuscript.Mesh.sampling_before,
    `Manuscript.Details.FindMark.count_agreement,
    `Manuscript.Details.FindMark.byCounts_adapted,
    `Manuscript.Details.FindMark.beforeCounts_pred,
    `Manuscript.Details.FindMark.byCounts_meas,
    `Manuscript.Details.FindMark.beforeCounts_meas,
    `Manuscript.Details.FindMark.equation_by_counts,
    `Manuscript.Details.FindMark.transfer_integral,
    `Manuscript.Details.FindMark.count_order,
    `Manuscript.Details.FindMark.merged_comparison,
    `Manuscript.Details.FindMark.Together.jump,
    `Manuscript.Details.FindMark.Together.induct,
    `Manuscript.Details.FindMark.Together.entries,
    `Manuscript.Details.FindMark.Together.clocks,
    `Manuscript.Details.FindMark.Together.state_order,
    `Manuscript.Details.FindMark.Together.density_order,
    `Manuscript.Details.FindMark.joint_stream,
    `Manuscript.Details.FindMark.ask_meas,
    `Manuscript.Details.FindMark.propose_meas,
    `Manuscript.Details.FindMark.nextPoint_meas,
    `Manuscript.Details.FindMark.scans_of,
    `Manuscript.Details.FindMark.Stream.scan_ne_zero,
    `Manuscript.Details.FindMark.Stream.isolate,
    `Manuscript.Details.FindMark.Stream.read,
    `Manuscript.Details.FindMark.code_embedding,
    `Manuscript.Details.FindMark.readPoint_meas,
    `Manuscript.Details.FindMark.Run.agrees,
    `Manuscript.Details.FindMark.Run.terminates,
    `Manuscript.Details.FindMark.Run.no_skip,
    `Manuscript.Details.FindMark.Run.state_eq,
    `Manuscript.Details.FindMark.Run.density_eq,
    `Manuscript.Details.FindMark.Run.segment,
    `Manuscript.Details.FindMark.Run.byCounts_eq,
    `Manuscript.Details.FindMark.Run.beforeCounts_eq,
    `Manuscript.Details.FindMark.lookup_meas,
    `Manuscript.Details.FindMark.raw_split,
    `Manuscript.Details.FindMark.update_exact,
    `Manuscript.Details.FindMark.next_cases,
    `Manuscript.Details.FindMark.first_proposed,
    `Manuscript.Details.FindMark.Clear.ask_eq,
    `Manuscript.Details.FindMark.response_at_first,
    `Manuscript.Details.FindMark.inclusive_adapted]
  let excluded := #[`Manuscript.proposition31,
    `Manuscript.proposition31_by_compactness,
    `Manuscript.build,
    `StableHeat.Statement.regularization,
    `StableHeat.Statement.convergence_in_law,
    `StableHeat.Statement.cutoff_order,
    `StableHeat.Statement.cutoff_equation,
    `StableHeat.Counting.regularization]
  let (n, ax) ← traceDependencies env #[root] false needed excluded
  unless ax == allowed.qsort Name.lt do throwError "Unexpected axioms"
  IO.println s!"Checked {root} : Manuscript.Proposition31, closure = {n}"
  IO.println s!"  Required dependencies found = {needed}"
  IO.println s!"  Excluded dependencies absent = {excluded}"


set_option maxHeartbeats 59000000 in
run_cmd do
  let env ← getEnv
  let root := `Manuscript.Details.FindMark.merged_comparison
  let some (.thmInfo _) := env.toKernelEnv.find? root | throwError "Missing target"
  let needed := #[`Manuscript.Details.FindMark.jointList,
    `Manuscript.Details.FindMark.joint_stream,
    `Manuscript.Details.FindMark.joined,
    `Manuscript.Details.FindMark.Together.clocks,
    `Manuscript.Details.FindMark.Together.entries,
    `Manuscript.Details.FindMark.Together.induct,
    `Manuscript.Details.FindMark.Together.jump,
    `Manuscript.Details.FindMark.Together.bills,
    `Manuscript.Details.FindMark.Together.state_order,
    `Manuscript.Details.FindMark.Together.density_order,
    `Manuscript.Details.FindMark.Clear.flow_eq,
    `Manuscript.Details.FindMark.Run.terminates,
    `StableHeat.Cut.seed_mono,
    `StableHeat.Cut.jump_mono,
    `StableHeat.Cut.diffuse_mono]
  let excluded := #[`StableHeat.Cut.comparison,
    `StableHeat.Cut.state_order,
    `StableHeat.Counting.Rain.order,
    `StableHeat.Statement.cutoff_order]
  let (n, ax) ← traceDependencies env #[root] false needed excluded
  unless ax == allowed.qsort Name.lt do throwError "Unexpected axioms"
  IO.println s!"Checked {root} : theorem, closure = {n}"
  IO.println s!"  Required dependencies found = {needed}"
  IO.println s!"  Excluded dependencies absent = {excluded}"


set_option maxHeartbeats 59000000 in
run_cmd do
  let env ← getEnv
  let root := `Manuscript.Details.no_explosion_limit
  let some (.thmInfo _) := env.toKernelEnv.find? root | throwError "Missing target"
  let needed := #[`Manuscript.Details.stopped_count_bound,
    `Manuscript.Details.stopped_probability,
    `Manuscript.Details.gated_identity,
    `Manuscript.Details.exposed_eq,
    `Manuscript.Details.exposed_cap,
    `Manuscript.Details.exposed_real,
    `Manuscript.Details.gated_left,
    `Manuscript.Details.preMass_budget,
    `StableHeat.Growth.Sampling.fatou_cap,
    `Manuscript.Details.levels_disappear,
    `Manuscript.Details.levels_localize,
    `Manuscript.Details.massLevel_limit,
    `Manuscript.Details.level_budget,
    `Manuscript.Details.level_by_compensation,
    `Manuscript.Details.levels_exact,
    `Manuscript.Details.held_by_compensation,
    `Manuscript.Details.held_set_direct,
    `Manuscript.Details.held_increment,
    `Manuscript.Details.held_integrable_direct,
    `Manuscript.Details.charge_times,
    `Manuscript.Details.charge_fixed,
    `Manuscript.Details.charge_right,
    `Manuscript.Details.charge_rational,
    `Manuscript.Details.charge_cap,
    `Manuscript.Details.through_aware,
    `Manuscript.Details.through_unchanged,
    `Manuscript.Details.charge_aware,
    `StableHeat.Cut.weak,
    `StableHeat.Cut.reward_aware,
    `StableHeat.Cloud.Aware.conditional,
    `StableHeat.Poisson.before_right]
  let excluded := #[`Manuscript.Details.gated_bound,
    `Manuscript.Details.held_martingale,
    `Manuscript.Details.held_expectation,
    `Manuscript.Details.sample_mass,
    `StableHeat.Cut.heat_set,
    `StableHeat.Cut.heat_mean,
    `StableHeat.Cut.mass_mean,
    `StableHeat.Cut.mass_moment,
    `StableHeat.Cut.martingale,
    `StableHeat.Cut.increment_int,
    `StableHeat.Cut.mild]
  let (n, ax) ← traceDependencies env #[root] false needed excluded
  unless ax == allowed.qsort Name.lt do throwError "Unexpected axioms"
  IO.println s!"Checked {root} : theorem, closure = {n}"
  IO.println s!"  Required dependencies found = {needed}"
  IO.println s!"  Excluded dependencies absent = {excluded}"


set_option maxHeartbeats 59000000 in
run_cmd do
  let env ← getEnv
  let root := `Manuscript.Details.true_mass_by_tail
  let some (.thmInfo _) := env.toKernelEnv.find? root | throwError "Missing target"
  let needed := #[`Manuscript.Details.mass_set_by_tail,
    `Manuscript.Details.remove_jump_stops,
    `Manuscript.Details.held_dominated,
    `Manuscript.Details.raw_peak_integrable,
    `Manuscript.Details.swing_back,
    `Manuscript.Details.swing_mean,
    `Manuscript.Details.raw_peak_meas,
    `Manuscript.Details.peak_by_fatou,
    `Manuscript.Details.power_by_fatou,
    `Manuscript.Details.cut_total_by_fatou,
    `Manuscript.Details.mass_by_fatou,
    `Manuscript.Details.held_by_compensation,
    `Manuscript.Details.jumps_leave,
    `Manuscript.Details.no_explosion_limit,
    `Manuscript.Details.preMass_budget,
    `Manuscript.Details.level_budget,
    `Manuscript.Details.levels_disappear,
    `Manuscript.Details.regular_mass_integral,
    `StableHeat.Poisson.IntegralOn.tail,
    `StableHeat.Poisson.tail_mean,
    `StableHeat.Growth.Sampling.fatou_cap]
  let excluded := #[`Manuscript.Details.uniform_mass_tail,
    `Manuscript.Details.field_power,
    `Manuscript.Details.cut_total_mean,
    `Manuscript.Details.field_total_mean,
    `Manuscript.Details.gated_bound,
    `Manuscript.Details.held_martingale,
    `Manuscript.Details.held_expectation,
    `Manuscript.Details.sample_mass,
    `StableHeat.Cut.heat_set,
    `StableHeat.Cut.heat_mean,
    `StableHeat.Cut.mass_mean,
    `StableHeat.Cut.mass_moment,
    `StableHeat.Cut.martingale,
    `StableHeat.Cut.increment_int,
    `StableHeat.Cut.mild]
  let (n, ax) ← traceDependencies env #[root] false needed excluded
  unless ax == allowed.qsort Name.lt do throwError "Unexpected axioms"
  IO.println s!"Checked {root} : theorem, closure = {n}"
  IO.println s!"  Required dependencies found = {needed}"
  IO.println s!"  Excluded dependencies absent = {excluded}"


set_option maxHeartbeats 59000000 in
run_cmd do
  let env ← getEnv
  let root := `Manuscript.Details.nth_local
  let some (.thmInfo _) := env.toKernelEnv.find? root | throwError "Missing target"
  let needed := #[`Manuscript.Details.levels_localize,
    `Manuscript.Details.massLevel_limit,
    `Manuscript.Details.level_martingale,
    `Manuscript.Details.levels_exact,
    `Manuscript.Details.held_martingale,
    `Manuscript.Details.held_set,
    `Manuscript.Details.held_waiting,
    `Manuscript.Details.expected_later,
    `Manuscript.Details.held_expectation,
    `Manuscript.Details.sample_mass,
    `Manuscript.Details.resume_joint,
    `Manuscript.Details.strong_restart,
    `Manuscript.Details.resume_law,
    `Manuscript.Details.resume_points,
    `Manuscript.Details.stopped_rain,
    `Manuscript.Details.random_recent,
    `StableHeat.Cut.mass_mean]
  let excluded := #[`Manuscript.Details.held_by_compensation,
    `Manuscript.Details.level_by_compensation]
  let (n, ax) ← traceDependencies env #[root] false needed excluded
  unless ax == allowed.qsort Name.lt do throwError "Unexpected axioms"
  IO.println s!"Checked {root} : theorem, closure = {n}"
  IO.println s!"  Required dependencies found = {needed}"
  IO.println s!"  Excluded dependencies absent = {excluded}"


set_option maxHeartbeats 59000000 in
run_cmd do
  let env ← getEnv
  let root := `Manuscript.Details.cutoff_conditional_by_stops
  let some (.thmInfo _) := env.toKernelEnv.find? root | throwError "Missing target"
  let needed := #[`Manuscript.Details.heat_after_stopping,
    `Manuscript.Details.cutoff_heat_data,
    `Manuscript.Details.cutoff_backward,
    `Manuscript.Details.cutoff_borel_limit,
    `Manuscript.Details.heat_eval_limit,
    `Manuscript.Details.evaluation_from_tail,
    `Manuscript.Details.true_mass_by_tail,
    `Manuscript.Details.charge_times,
    `Manuscript.Details.preMass_budget,
    `Manuscript.Details.levels_disappear,
    `Manuscript.Details.level_by_compensation,
    `Manuscript.Details.held_increment,
    `Manuscript.Details.jumps_leave,
    `Manuscript.Details.swing_mean,
    `StableHeat.Heat.Data.induction,
    `StableHeat.Heat.Approx.of_measurable,
    `StableHeat.Cut.moving_equation,
    `StableHeat.Cut.Moving.backward,
    `StableHeat.Cloud.Aware.conditional,
    `StableHeat.Poisson.IntegralOn.tail]
  let excluded := #[`StableHeat.Growth.cutoff_conditional,
    `StableHeat.Cut.heat_set,
    `StableHeat.Cut.heat_mean,
    `StableHeat.Cut.mass_mean,
    `StableHeat.Cut.mass_moment,
    `StableHeat.Cut.martingale,
    `StableHeat.Cut.mild,
    `StableHeat.Cut.eval_int,
    `StableHeat.Cut.increment_int,
    `Manuscript.Details.held_martingale,
    `Manuscript.Details.held_expectation]
  let (n, ax) ← traceDependencies env #[root] false needed excluded
  unless ax == allowed.qsort Name.lt do throwError "Unexpected axioms"
  IO.println s!"Checked {root} : theorem, closure = {n}"
  IO.println s!"  Required dependencies found = {needed}"
  IO.println s!"  Excluded dependencies absent = {excluded}"


set_option maxHeartbeats 59000000 in
run_cmd do
  let env ← getEnv
  let root := `Manuscript.Details.martingale_by_counts
  let some (.thmInfo _) := env.toKernelEnv.find? root | throwError "Missing target"
  let needed := #[`Manuscript.Details.heat_by_counts,
    `Manuscript.Details.heat_given,
    `Manuscript.Details.rain_heat_set,
    `Manuscript.Details.conditional_lift,
    `Manuscript.Details.average_zero,
    `Manuscript.Details.config_early_integral,
    `Manuscript.Details.average_set,
    `Manuscript.Details.rain_factor,
    `Manuscript.Details.early_adapted,
    `Manuscript.Details.heat_after_stopping,
    `Manuscript.Details.true_mass_by_tail,
    `Manuscript.Details.cutoff_borel_limit,
    `Manuscript.Details.cutoff_backward,
    `Manuscript.Details.held_by_compensation,
    `Manuscript.Details.jumps_leave,
    `Manuscript.Details.swing_mean,
    `Manuscript.Details.FindMark.count_agreement,
    `Manuscript.Details.FindMark.equation_by_counts,
    `Manuscript.Details.FindMark.Run.byCounts_eq,
    `Manuscript.Details.FindMark.Run.terminates,
    `Manuscript.Details.FindMark.Stream.isolate,
    `Manuscript.Details.FindMark.byCounts_adapted]
  let excluded := #[`StableHeat.Growth.cutoff_conditional,
    `StableHeat.Cut.heat_set,
    `StableHeat.Cut.heat_mean,
    `StableHeat.Cut.mass_mean,
    `StableHeat.Cut.mass_moment,
    `StableHeat.Cut.martingale,
    `StableHeat.Cut.mild,
    `StableHeat.Cut.increment_int,
    `StableHeat.Cut.eval_int,
    `Manuscript.Details.held_martingale,
    `Manuscript.Details.held_expectation]
  let (n, ax) ← traceDependencies env #[root] false needed excluded
  unless ax == allowed.qsort Name.lt do throwError "Unexpected axioms"
  IO.println s!"Checked {root} : theorem, closure = {n}"
  IO.println s!"  Required dependencies found = {needed}"
  IO.println s!"  Excluded dependencies absent = {excluded}"


set_option maxHeartbeats 59000000 in
run_cmd do
  let env ← getEnv
  let root := `Manuscript.Mesh.uniform_tight
  let some (.thmInfo _) := env.toKernelEnv.find? root | throwError "Missing target"
  let needed := #[`Manuscript.Mesh.mesh_probabilities,
    `Manuscript.Mesh.compactSet_net,
    `Manuscript.Mesh.compactSet_compact,
    `Manuscript.Mesh.failure_union,
    `Manuscript.Mesh.uniform_grid,
    `Manuscript.Mesh.operator_finite,
    `Manuscript.Mesh.common_modulus,
    `Manuscript.Mesh.mean_grid,
    `Manuscript.Mesh.whole_translation,
    `Manuscript.Details.translation_budget,
    `Manuscript.Details.power_after_stopping,
    `Manuscript.Details.strip_mass,
    `Manuscript.Details.mean_occupation,
    `Manuscript.Details.rain_density_mean,
    `Manuscript.Details.rain_heat_set,
    `Manuscript.Details.conditional_lift,
    `Manuscript.Details.true_mass_by_tail,
    `Manuscript.Details.level_by_compensation,
    `Manuscript.Details.charge_times,
    `Manuscript.Details.mass_by_fatou]
  let excluded := #[`Manuscript.Details.field_power,
    `Manuscript.Details.uniform_mass_tail,
    `StableHeat.Cut.heat_set,
    `StableHeat.Cut.mass_mean,
    `StableHeat.Growth.cutoff_conditional,
    `Manuscript.Details.held_martingale]
  let (n, ax) ← traceDependencies env #[root] false needed excluded
  unless ax == allowed.qsort Name.lt do throwError "Unexpected axioms"
  IO.println s!"Checked {root} : theorem, closure = {n}"
  IO.println s!"  Required dependencies found = {needed}"
  IO.println s!"  Excluded dependencies absent = {excluded}"


set_option maxHeartbeats 59000000 in
run_cmd do
  let env ← getEnv
  let root := `Manuscript.Mesh.sample_ui
  let some (.thmInfo _) := env.toKernelEnv.find? root | throwError "Missing target"
  let needed := #[`Manuscript.Mesh.norm_excess,
    `Manuscript.Mesh.sample_tail,
    `Manuscript.Mesh.sample_le_peak,
    `Manuscript.Details.tail_by_fatou,
    `Manuscript.Details.peak_by_fatou,
    `Manuscript.Details.power_by_fatou,
    `Manuscript.Details.no_explosion_limit,
    `Manuscript.Details.held_increment]
  let excluded := #[`Manuscript.Details.field_power,
    `Manuscript.Details.uniform_mass_tail,
    `StableHeat.Cut.mass_mean,
    `StableHeat.Cut.heat_set,
    `Manuscript.Details.held_martingale]
  let (n, ax) ← traceDependencies env #[root] false needed excluded
  unless ax == allowed.qsort Name.lt do throwError "Unexpected axioms"
  IO.println s!"Checked {root} : theorem, closure = {n}"
  IO.println s!"  Required dependencies found = {needed}"
  IO.println s!"  Excluded dependencies absent = {excluded}"


set_option maxHeartbeats 72000000 in
run_cmd do
  let env ← getEnv
  let root := `Manuscript.Mesh.RegularRecords.joint_limit
  let some (.thmInfo _) := env.toKernelEnv.find? root | throwError "Missing target"
  let needed := #[`Manuscript.Mesh.RegularRecords.readback,
    `Manuscript.Mesh.RegularRecords.laws,
    `Manuscript.Mesh.shared_readback,
    `Manuscript.Mesh.enclose_unpack,
    `Manuscript.Mesh.FamilyLaw.subsequence,
    `Manuscript.Mesh.FamilyLaw.compact,
    `Manuscript.Mesh.FamilyLaw.compact_coordinate,
    `Manuscript.Mesh.FamilyLaw.extract,
    `Manuscript.Mesh.FamilyLaw.coordinate,
    `Manuscript.Mesh.FamilyLaw.adjoin_cells,
    `Manuscript.Mesh.adjoin_cells,
    `Manuscript.Mesh.adjoin_all,
    `Manuscript.Mesh.FamilyLaw.recover,
    `Manuscript.Mesh.family_vague,
    `Manuscript.Mesh.fullHistory_meas,
    `Manuscript.Mesh.family_solution,
    `Manuscript.Mesh.LimitSamples.in_joint_history,
    `Manuscript.Mesh.HorizonLaws.solution,
    `Manuscript.Mesh.HorizonLaws.coherent,
    `Manuscript.Mesh.rainOfSplit,
    `Manuscript.Mesh.independent_augment,
    `Manuscript.Mesh.independent_right,
    `Manuscript.Mesh.coherent_solution,
    `Manuscript.Mesh.PairLaws.full_step,
    `Manuscript.Mesh.PairLaws.equation,
    `Manuscript.Mesh.PairLaws.path_limit,
    `Manuscript.Mesh.zero_residual,
    `Manuscript.Mesh.joined_rep,
    `Manuscript.Mesh.joined_pred,
    `Manuscript.Mesh.FullField.solution,
    `Manuscript.Mesh.FullField.cadlag,
    `Manuscript.Mesh.FullField.initial,
    `Manuscript.Mesh.FullField.adapted,
    `Manuscript.Mesh.determine_state,
    `Manuscript.Mesh.LimitField.uniform_windows,
    `Manuscript.Mesh.samples_compact,
    `Manuscript.Mesh.uniform_tight,
    `Manuscript.Mesh.norm_excess,
    `Manuscript.Mesh.sample_tail,
    `Manuscript.Details.tail_by_fatou,
    `Manuscript.Details.power_after_stopping]
  let excluded := #[`Manuscript.Mesh.LimitSamples.solution,
    `Manuscript.Mesh.LimitSamples.independent,
    `Manuscript.Mesh.compact_cutoff,
    `Manuscript.Mesh.existence_by_compactness,
    `StableHeat.Joint.existence,
    `StableHeat.HalfLine.existence,
    `StableHeat.Statement.regularization,
    `StableHeat.Statement.convergence_in_law,
    `Manuscript.Details.uniform_mass_tail]
  let (n, ax) ← traceDependencies env #[root] false needed excluded
  unless ax == allowed.qsort Name.lt do throwError "Unexpected axioms"
  IO.println s!"Checked {root} : theorem, closure = {n}"
  IO.println s!"  Required dependencies found = {needed}"
  IO.println s!"  Excluded dependencies absent = {excluded}"


set_option maxHeartbeats 59000000 in
run_cmd do
  let env ← getEnv
  let root := `Manuscript.Mesh.FullField.windows_everywhere
  let some (.thmInfo _) := env.toKernelEnv.find? root | throwError "Missing target"
  let needed := #[`Manuscript.Mesh.diagonal_peaks,
    `Manuscript.Mesh.FullField.total_test,
    `Manuscript.Mesh.FullField.test_process,
    `Manuscript.Mesh.FullField.all_window_control,
    `Manuscript.Mesh.FullField.diagonal,
    `Manuscript.Mesh.FullField.reads_windows,
    `Manuscript.Mesh.readsWindow.tails,
    `Manuscript.Mesh.FullField.uniform_in_probability,
    `Manuscript.Mesh.integer_agreement,
    `Manuscript.Mesh.stitched_common,
    `Manuscript.Mesh.stitched_on,
    `Manuscript.Details.integral_on_unique,
    `Manuscript.Mesh.LimitField.stochastic_limit,
    `Manuscript.Mesh.response_error,
    `Manuscript.Mesh.outside_support,
    `Manuscript.Mesh.outside_closed]
  let excluded := #[`Manuscript.Mesh.LimitField.uniform_tail,
    `Manuscript.Mesh.FullField.solution]
  let (n, ax) ← traceDependencies env #[root] false needed excluded
  unless ax == allowed.qsort Name.lt do throwError "Unexpected axioms"
  IO.println s!"Checked {root} : theorem, closure = {n}"
  IO.println s!"  Required dependencies found = {needed}"
  IO.println s!"  Excluded dependencies absent = {excluded}"


set_option maxHeartbeats 59000000 in
run_cmd do
  let env ← getEnv
  let root := `Manuscript.proposition31_by_counts
  let some (.thmInfo decl) := env.toKernelEnv.find? root | throwError "Missing target"
  unless decl.type.isConstOf `Manuscript.Proposition31 do throwError "Target type mismatch"
  let needed := #[`Manuscript.Mesh.LimitSamples.independent_by_tests,
    `Manuscript.Mesh.LimitSamples.solution_by_tests,
    `Manuscript.Mesh.Vague.split_by_tests,
    `Manuscript.Mesh.Vague.split_events,
    `Manuscript.Mesh.Vague.event_on_restriction,
    `Manuscript.Mesh.mapping_at_continuity,
    `Manuscript.Mesh.independent_at_continuity,
    `Manuscript.Mesh.Vague.time_tests,
    `Manuscript.Mesh.shared_diffuse,
    `Manuscript.Mesh.Vague.early_at,
    `Manuscript.Mesh.Vague.later_at,
    `Manuscript.Mesh.timeWeight_limit,
    `Manuscript.Mesh.timeWeight_bounds,
    `Manuscript.Mesh.timeRamp_limit,
    `Manuscript.Mesh.smooth_slice_bound,
    `Manuscript.Mesh.smooth_strip_integrable,
    `Manuscript.Mesh.smooth_strip_limit,
    `Manuscript.Mesh.heatedPanel_meas,
    `Manuscript.Mesh.heatedPath_meas,
    `Manuscript.Mesh.heatedPanel_eq,
    `Manuscript.Mesh.heatedPath_limit,
    `Manuscript.Mesh.smoothed_observations,
    `Manuscript.Mesh.density_by_smoothing,
    `Manuscript.Mesh.all_limit_laws,
    `Manuscript.Details.via_same_law,
    `Manuscript.Details.smooth_same_law,
    `Manuscript.Details.laplace_via_smooth,
    `StableHeat.Physical.av_L1]
  let excluded := #[`Manuscript.Mesh.LimitSamples.solution,
    `Manuscript.Mesh.LimitSamples.independent,
    `Manuscript.Mesh.Vague.split_limit,
    `Manuscript.Mesh.Vague.factor_limit,
    `StableHeat.Statement.density_law,
    `StableHeat.Statement.same_law,
    `StableHeat.Statement.densityL1_read]
  let (n, ax) ← traceDependencies env #[root] false needed excluded
  unless ax == allowed.qsort Name.lt do throwError "Unexpected axioms"
  IO.println s!"Checked {root} : Manuscript.Proposition31, closure = {n}"
  IO.println s!"  Required dependencies found = {needed}"
  IO.println s!"  Excluded dependencies absent = {excluded}"


set_option maxHeartbeats 59000000 in
run_cmd do
  let env ← getEnv
  let root := `Manuscript.proposition32_by_projection
  let some (.thmInfo decl) := env.toKernelEnv.find? root | throwError "Missing target"
  unless decl.type.isConstOf `Manuscript.Proposition32 do throwError "Target type mismatch"
  let needed := #[`StableHeat.Statement.projected_mixing,
    `StableHeat.Mix.mix_by_projection,
    `StableHeat.Mix.tilt_by_derivative,
    `StableHeat.Mix.differentiate_joint,
    `StableHeat.Mix.Input.obs_derivative,
    `StableHeat.Mix.Input.differentiate_by_series,
    `StableHeat.Mix.Input.derivative_from_expansion,
    `StableHeat.Mix.signed_diff,
    `StableHeat.Mix.Input.duhamel_limit,
    `StableHeat.Mix.Input.secant_cost,
    `StableHeat.Mix.Input.source_budget,
    `StableHeat.Mix.slope_joint,
    `StableHeat.Mix.point_budget,
    `StableHeat.Mix.price_budget,
    `StableHeat.Mix.Input.secant_evolves,
    `StableHeat.Mix.Input.strength_lipschitz,
    `StableHeat.Mix.series_solution_limit,
    `StableHeat.Mix.series_limit,
    `StableHeat.Mix.insertion_limit,
    `StableHeat.Mix.Majorized.absolute,
    `StableHeat.Mix.Majorized.expansion,
    `StableHeat.Mix.Majorized.partial_expansion,
    `StableHeat.Mix.Majorized.split_term,
    `StableHeat.Mix.Majorized.each,
    `StableHeat.Mix.Budget.portion_integral,
    `StableHeat.Mix.Budget.portion_factor]
  let excluded := #[`StableHeat.Mix.Input.differentiate]
  let (n, ax) ← traceDependencies env #[root] false needed excluded
  unless ax == allowed.qsort Name.lt do throwError "Unexpected axioms"
  IO.println s!"Checked {root} : Manuscript.Proposition32, closure = {n}"
  IO.println s!"  Required dependencies found = {needed}"
  IO.println s!"  Excluded dependencies absent = {excluded}"


set_option maxHeartbeats 59000000 in
run_cmd do
  let env ← getEnv
  let root := `Manuscript.proposition32_by_projection
  let some (.thmInfo decl) := env.toKernelEnv.find? root | throwError "Missing target"
  unless decl.type.isConstOf `Manuscript.Proposition32 do throwError "Target type mismatch"
  let needed := #[`StableHeat.Mix.entrance_by_derivative,
    `StableHeat.Mix.small_test_pair,
    `StableHeat.Mix.obs_B_by_price,
    `StableHeat.Mix.B_by_price,
    `StableHeat.Mix.remove_on_times,
    `StableHeat.Mix.LocalizedChange.propagate,
    `StableHeat.Mix.LocalizedChange.propagate_from_zero,
    `StableHeat.Mix.LocalizedChange.compare,
    `StableHeat.Mix.localized_test,
    `StableHeat.Mix.potential_localization,
    `StableHeat.Mix.FromZero.compare_integrable,
    `StableHeat.Mix.FromZero.unique,
    `StableHeat.Mix.Linear.Clip.relative_error,
    `StableHeat.Mix.Killed.integrated_comparison,
    `StableHeat.Mix.Segment.ac_scale,
    `StableHeat.Mix.absolute_exp,
    `StableHeat.Mix.scalePrice_integral,
    `StableHeat.Mix.short_cost,
    `StableHeat.Mix.long_cost,
    `StableHeat.Mix.removedPrice_integral,
    `StableHeat.Mix.price_subset]
  let excluded := #[`StableHeat.Mix.Model.obs_B_change,
    `StableHeat.Mix.Model.B_whole]
  let (n, ax) ← traceDependencies env #[root] false needed excluded
  unless ax == allowed.qsort Name.lt do throwError "Unexpected axioms"
  IO.println s!"Checked {root} : Manuscript.Proposition32, closure = {n}"
  IO.println s!"  Required dependencies found = {needed}"
  IO.println s!"  Excluded dependencies absent = {excluded}"


set_option maxHeartbeats 59000000 in
run_cmd do
  let env ← getEnv
  let root := `Manuscript.proposition32_by_projection
  let some (.thmInfo decl) := env.toKernelEnv.find? root | throwError "Missing target"
  unless decl.type.isConstOf `Manuscript.Proposition32 do throwError "Target type mismatch"
  let needed := #[`StableHeat.Mix.Model.terminal_lower,
    `StableHeat.Mix.Model.endpoints_by_projection,
    `StableHeat.Gap.constant_floor,
    `StableHeat.Gap.ground_short,
    `StableHeat.Gap.ground_long,
    `StableHeat.Gap.ground_final_smoothing,
    `StableHeat.Gap.residual_meter,
    `StableHeat.Gap.projected_floor,
    `StableHeat.Gap.normalized_dominates,
    `StableHeat.Mix.initial_comparison,
    `StableHeat.Mix.pulse_cost,
    `StableHeat.Mix.FromZero.compare_integrable,
    `StableHeat.Gap.w_ceiling,
    `StableHeat.Gap.upper_mehler,
    `StableHeat.Gap.norm_from_operator,
    `StableHeat.Gap.initial_norm,
    `StableHeat.Gap.profile_action,
    `StableHeat.Gap.final_unit_estimate]
  let excluded := #[`StableHeat.Mix.Model.endpoints,
    `StableHeat.Mix.Model.lower,
    `StableHeat.Mix.Model.barrier,
    `StableHeat.Mix.Hit.initial_lower]
  let (n, ax) ← traceDependencies env #[root] false needed excluded
  unless ax == allowed.qsort Name.lt do throwError "Unexpected axioms"
  IO.println s!"Checked {root} : Manuscript.Proposition32, closure = {n}"
  IO.println s!"  Required dependencies found = {needed}"
  IO.println s!"  Excluded dependencies absent = {excluded}"


set_option maxHeartbeats 59000000 in
run_cmd do
  let env ← getEnv
  let root := `StableHeat.Statement.point_two_sided_by_projection
  let some (.thmInfo _) := env.toKernelEnv.find? root | throwError "Missing target"
  let needed := #[`StableHeat.Mix.point_on_box,
    `StableHeat.Mix.half_weight,
    `StableHeat.Mix.outlier_bound,
    `StableHeat.Mix.weighted_truncation,
    `StableHeat.Mix.weighted_box,
    `StableHeat.Mix.invert_pulse,
    `StableHeat.Mix.upper_on_points,
    `StableHeat.Mix.Model.total_on_box,
    `StableHeat.Mix.Model.terminal_ceiling,
    `StableHeat.Mix.Model.terminal_strip,
    `StableHeat.Mix.Model.endpoints_by_projection,
    `StableHeat.Gap.upper_mehler,
    `StableHeat.Gap.ground_final_smoothing,
    `StableHeat.Mix.total_terminal,
    `StableHeat.Mix.Input.obs_derivative]
  let excluded := #[`StableHeat.Mix.Model.score_on_box,
    `StableHeat.Mix.Model.lower,
    `StableHeat.Mix.band_on_box,
    `StableHeat.Mix.small_values,
    `StableHeat.SPDE.Solution.small_density,
    `StableHeat.Statement.small_values,
    `StableHeat.Statement.point_two_sided]
  let (n, ax) ← traceDependencies env #[root] false needed excluded
  unless ax == allowed.qsort Name.lt do throwError "Unexpected axioms"
  IO.println s!"Checked {root} : theorem, closure = {n}"
  IO.println s!"  Required dependencies found = {needed}"
  IO.println s!"  Excluded dependencies absent = {excluded}"


set_option maxHeartbeats 78000000 in
run_cmd do
  let env ← getEnv
  let root := `Manuscript.main_by_fixed_tests
  let some (.thmInfo decl) := env.toKernelEnv.find? root | throwError "Missing target"
  unless decl.type.isConstOf `Manuscript.Theorem12 do throwError "Target type mismatch"
  let needed := #[`StableHeat.Selection.Randomized.turn_by_conditioning,
    `StableHeat.Selection.Randomized.T_by_conditioning,
    `StableHeat.Selection.Randomized.conditional_turn,
    `StableHeat.Selection.Randomized.assemble_law,
    `StableHeat.Selection.Randomized.marked_product,
    `StableHeat.Selection.Randomized.recover_arrival,
    `StableHeat.Selection.Randomized.masked_factor,
    `StableHeat.Selection.Randomized.mark_factor,
    `StableHeat.Selection.Randomized.band_factor,
    `StableHeat.Selection.Randomized.halfPeriod_preserves,
    `StableHeat.Selection.Randomized.flip_quantile,
    `Manuscript.Marks.uniform_rank,
    `Manuscript.Marks.band_law]
  let excluded := #[`StableHeat.Selection.Randomized.T_preserving,
    `StableHeat.Selection.Randomized.turn_integral]
  let (n, ax) ← traceDependencies env #[root] false needed excluded
  unless ax == allowed.qsort Name.lt do throwError "Unexpected axioms"
  IO.println s!"Checked {root} : Manuscript.Theorem12, closure = {n}"
  IO.println s!"  Required dependencies found = {needed}"
  IO.println s!"  Excluded dependencies absent = {excluded}"


set_option maxHeartbeats 59000000 in
run_cmd do
  let env ← getEnv
  let root := `Manuscript.lemma35_by_conditioning
  let some (.thmInfo decl) := env.toKernelEnv.find? root | throwError "Missing target"
  unless decl.type.isConstOf `Manuscript.Lemma35 do throwError "Target type mismatch"
  let needed := #[`StableHeat.Selection.Randomized.packing_by_conditioning,
    `StableHeat.Selection.Randomized.before_compact,
    `StableHeat.Selection.Randomized.after_compact,
    `StableHeat.Selection.Randomized.boxAverage_cont,
    `StableHeat.Selection.Randomized.readings_in_measure,
    `StableHeat.Selection.Randomized.box_in_measure,
    `StableHeat.Selection.Randomized.fromFields_tendsto,
    `StableHeat.Selection.Randomized.prior_tendsto,
    `StableHeat.Selection.Randomized.proposedWeight_lower,
    `StableHeat.Selection.Randomized.by_conditioning,
    `StableHeat.Selection.Randomized.cost_conditional,
    `StableHeat.Selection.Randomized.rejection_chain,
    `StableHeat.Selection.Randomized.half_survive,
    `StableHeat.Cut.Laplace.uniform_by_holder,
    `StableHeat.Cut.Laplace.point_from_drift,
    `StableHeat.Cut.Laplace.test_drift,
    `StableHeat.Selection.statistic_lower,
    `StableHeat.Mix.floor_by_kernel,
    `StableHeat.Mix.unit_source_floor,
    `StableHeat.Mix.kernel_cost,
    `StableHeat.Mix.mild_as_killed,
    `StableHeat.Selection.holder_transform]
  let excluded := #[`StableHeat.Selection.Randomized.packing,
    `StableHeat.Selection.floor_test,
    `Manuscript.lemma35]
  let (n, ax) ← traceDependencies env #[root] false needed excluded
  unless ax == allowed.qsort Name.lt do throwError "Unexpected axioms"
  IO.println s!"Checked {root} : Manuscript.Lemma35, closure = {n}"
  IO.println s!"  Required dependencies found = {needed}"
  IO.println s!"  Excluded dependencies absent = {excluded}"


set_option maxHeartbeats 59000000 in
run_cmd do
  let env ← getEnv
  let root := `StableHeat.Selection.Randomized.future_conditional
  let some (.thmInfo _) := env.toKernelEnv.find? root | throwError "Missing target"
  let needed := #[`StableHeat.Selection.Randomized.fresh_at_offer,
    `StableHeat.Selection.Randomized.selected_future,
    `StableHeat.Selection.Randomized.number_fresh,
    `StableHeat.Selection.Randomized.Seen.future_factor,
    `StableHeat.Selection.Randomized.fresh_chance,
    `StableHeat.Selection.Randomized.coins_on_prefix,
    `StableHeat.Selection.Randomized.tail_law,
    `StableHeat.Selection.Randomized.iid_tail,
    `StableHeat.Selection.Randomized.selected_integral,
    `StableHeat.Selection.Randomized.markedAt_seen,
    `StableHeat.Selection.Randomized.future_weight]
  let excluded := #[`StableHeat.Selection.Randomized.iid_after]
  let (n, ax) ← traceDependencies env #[root] false needed excluded
  unless ax == allowed.qsort Name.lt do throwError "Unexpected axioms"
  IO.println s!"Checked {root} : theorem, closure = {n}"
  IO.println s!"  Required dependencies found = {needed}"
  IO.println s!"  Excluded dependencies absent = {excluded}"


set_option maxHeartbeats 59000000 in
run_cmd do
  let env ← getEnv
  let root := `StableHeat.Selection.Randomized.Conditions.transport
  let some (.thmInfo _) := env.toKernelEnv.find? root | throwError "Missing target"
  let needed := #[`StableHeat.Selection.Randomized.Conditions.integrate_on,
    `StableHeat.Selection.Randomized.Conditions.accepted_pair,
    `StableHeat.Selection.Randomized.Conditions.runs,
    `StableHeat.Selection.Randomized.shared_at_rank,
    `StableHeat.Selection.Randomized.coupledAt_curve,
    `StableHeat.Selection.Randomized.ranked_alternatives,
    `StableHeat.Selection.Randomized.removeRank_law,
    `StableHeat.Selection.Randomized.turn_by_conditioning,
    `StableHeat.Selection.Randomized.Conditions.starts,
    `StableHeat.Selection.Randomized.Conditions.tilt_equivalent,
    `StableHeat.Selection.Randomized.Conditions.unbiased_floor,
    `StableHeat.Selection.Randomized.tilt_conditional,
    `StableHeat.Selection.Randomized.fresh_at_acceptance,
    `StableHeat.Selection.Randomized.takeSnapshot_past,
    `StableHeat.Selection.Randomized.Candidates.accepted_prefix,
    `StableHeat.Selection.Randomized.iid_tail,
    `StableHeat.Selection.Randomized.Starts.transport,
    `StableHeat.Growth.cutoff_positive_heat,
    `StableHeat.Cut.Couple.exponential_lower]
  let excluded := #[`StableHeat.Selection.Randomized.T_preserving,
    `StableHeat.Selection.Randomized.turn_preserving]
  let (n, ax) ← traceDependencies env #[root] false needed excluded
  unless ax == allowed.qsort Name.lt do throwError "Unexpected axioms"
  IO.println s!"Checked {root} : theorem, closure = {n}"
  IO.println s!"  Required dependencies found = {needed}"
  IO.println s!"  Excluded dependencies absent = {excluded}"


set_option maxHeartbeats 59000000 in
run_cmd do
  let env ← getEnv
  let root := `StableHeat.Selection.Randomized.Conditions.from_origin
  let some (.thmInfo _) := env.toKernelEnv.find? root | throwError "Missing target"
  let needed := #[`StableHeat.Selection.Randomized.Conditions.random_test,
    `StableHeat.Selection.Randomized.Conditions.unchanged_history,
    `StableHeat.Selection.Randomized.tilt_conditional,
    `StableHeat.Selection.Randomized.Conditions.runs,
    `StableHeat.Selection.Randomized.shared_at_rank,
    `StableHeat.Selection.Randomized.fresh_at_acceptance,
    `StableHeat.Growth.cutoff_positive_origin,
    `StableHeat.Selection.Randomized.Starts.heat,
    `StableHeat.Selection.Randomized.Conditions.unbiased_floor]
  let excluded := #[`StableHeat.Selection.Randomized.T_preserving,
    `StableHeat.Selection.Randomized.turn_preserving]
  let (n, ax) ← traceDependencies env #[root] false needed excluded
  unless ax == allowed.qsort Name.lt do throwError "Unexpected axioms"
  IO.println s!"Checked {root} : theorem, closure = {n}"
  IO.println s!"  Required dependencies found = {needed}"
  IO.println s!"  Excluded dependencies absent = {excluded}"


set_option maxHeartbeats 74000000 in
run_cmd do
  let env ← getEnv
  let root := `StableHeat.Growth.Sampling.Quadratic.exceptional_maxima
  let some (.thmInfo _) := env.toKernelEnv.find? root | throwError "Missing target"
  let needed := #[`StableHeat.Growth.Sampling.Quadratic.joint_maxima,
    `StableHeat.Growth.Sampling.Quadratic.center_maxima,
    `StableHeat.Growth.Sampling.Quadratic.first_crossing_meas,
    `StableHeat.Growth.Sampling.Quadratic.second_crossing_meas,
    `StableHeat.Growth.Sampling.Quadratic.crosses_meas,
    `StableHeat.Growth.Sampling.Quadratic.log_before_stop,
    `StableHeat.Growth.Sampling.Quadratic.read_partial_gap,
    `StableHeat.Growth.Sampling.Quadratic.read_partial_acc,
    `StableHeat.Growth.Sampling.Quadratic.WeightedLaw.uniform_event,
    `StableHeat.Growth.Sampling.Quadratic.path_residual_at,
    `StableHeat.Growth.Sampling.Quadratic.FeeOn.shrink,
    `StableHeat.Growth.Sampling.Quadratic.GapModel.maximal_bound,
    `StableHeat.Growth.Sampling.Quadratic.GapModel.gap_until,
    `StableHeat.Growth.Sampling.Quadratic.GapModel.like_until,
    `StableHeat.Growth.Sampling.Quadratic.GapModel.right_mart,
    `StableHeat.Growth.Sampling.Quadratic.maximum_probability,
    `StableHeat.Growth.Sampling.Quadratic.maximum_price,
    `StableHeat.Growth.Sampling.Quadratic.hits_maximum,
    `StableHeat.Growth.Sampling.Quadratic.absStop_cut,
    `StableHeat.Growth.Sampling.Quadratic.drift_boxes]
  let excluded := #[`StableHeat.Growth.Sampling.Quadratic.GapModel.gap_norm,
    `StableHeat.Growth.Sampling.Quadratic.GapModel.like_norm]
  let (n, ax) ← traceDependencies env #[root] false needed excluded
  unless ax == allowed.qsort Name.lt do throwError "Unexpected axioms"
  IO.println s!"Checked {root} : theorem, closure = {n}"
  IO.println s!"  Required dependencies found = {needed}"
  IO.println s!"  Excluded dependencies absent = {excluded}"


set_option maxHeartbeats 74000000 in
run_cmd do
  let env ← getEnv
  let root := `StableHeat.Growth.Sampling.Quadratic.joint_cutoffs
  let some (.thmInfo _) := env.toKernelEnv.find? root | throwError "Missing target"
  let needed := #[`StableHeat.Growth.Sampling.Quadratic.cutoff_path,
    `StableHeat.Growth.Sampling.Quadratic.sites_on_path,
    `StableHeat.Growth.Sampling.spatial_bounds,
    `StableHeat.Growth.Sampling.spatial_cutoffs,
    `StableHeat.Growth.Sampling.Confining.pi_squares,
    `StableHeat.Growth.Sampling.background_square,
    `StableHeat.Growth.Sampling.under_tilt,
    `StableHeat.Growth.Sampling.spatial_l2,
    `StableHeat.Growth.Sampling.profile_all_orders,
    `StableHeat.Growth.Sampling.three_decays,
    `StableHeat.Growth.Sampling.profile_decays,
    `StableHeat.Growth.Sampling.decaysTwo.linear,
    `StableHeat.Growth.Sampling.screen_move,
    `StableHeat.Growth.Sampling.screen_limit,
    `StableHeat.Growth.Sampling.three_screen_limits,
    `StableHeat.Growth.Sampling.bell_decays,
    `StableHeat.Growth.Sampling.guard_square,
    `StableHeat.Growth.Sampling.guard_moment,
    `StableHeat.Growth.Sampling.MomentAt.physical]
  let excluded := #[]
  let (n, ax) ← traceDependencies env #[root] false needed excluded
  unless ax == allowed.qsort Name.lt do throwError "Unexpected axioms"
  IO.println s!"Checked {root} : theorem, closure = {n}"
  IO.println s!"  Required dependencies found = {needed}"
  IO.println s!"  Excluded dependencies absent = {excluded}"


set_option maxHeartbeats 74000000 in
run_cmd do
  let env ← getEnv
  let root := `StableHeat.Growth.Sampling.Quadratic.denominator_law
  let some (.thmInfo _) := env.toKernelEnv.find? root | throwError "Missing target"
  let needed := #[`StableHeat.Growth.Sampling.Quadratic.clockQuotient_eq,
    `StableHeat.Growth.Sampling.Quadratic.quotient_as_test,
    `StableHeat.Growth.Sampling.Quadratic.moving_martingale_clock,
    `StableHeat.Growth.Sampling.Quadratic.before_clock,
    `StableHeat.Growth.Sampling.Balance.on_clock,
    `StableHeat.Growth.Sampling.Balance.full,
    `StableHeat.Growth.Sampling.age_substitution,
    `StableHeat.Growth.Sampling.Quadratic.inside_clock,
    `StableHeat.Growth.Sampling.Quadratic.moving_martingale,
    `StableHeat.Growth.Sampling.Quadratic.normalize_laplace,
    `StableHeat.Growth.Sampling.Quadratic.Transit.ratio_law,
    `StableHeat.Growth.Sampling.Quadratic.Transit.exp_free,
    `StableHeat.Growth.Sampling.Quadratic.Transit.mark_shift,
    `StableHeat.Growth.Sampling.Quadratic.base_shift,
    `StableHeat.Growth.Sampling.Quadratic.quotient_martingale,
    `StableHeat.Growth.Sampling.Quadratic.ratio_integral_event,
    `StableHeat.Growth.Sampling.Quadratic.Process.setIntegral,
    `StableHeat.Growth.Sampling.Quadratic.stream_at,
    `StableHeat.Growth.Sampling.Quadratic.stream_transit,
    `StableHeat.Growth.Sampling.Quadratic.cone_transit,
    `StableHeat.Growth.Sampling.Quadratic.Balance.rescale]
  let excluded := #[]
  let (n, ax) ← traceDependencies env #[root] false needed excluded
  unless ax == allowed.qsort Name.lt do throwError "Unexpected axioms"
  IO.println s!"Checked {root} : theorem, closure = {n}"
  IO.println s!"  Required dependencies found = {needed}"
  IO.println s!"  Excluded dependencies absent = {excluded}"


set_option maxHeartbeats 74000000 in
run_cmd do
  let env ← getEnv
  let root := `Manuscript.lemma41_by_integers
  let some (.thmInfo decl) := env.toKernelEnv.find? root | throwError "Missing target"
  unless decl.type.isConstOf `Manuscript.Lemma41 do throwError "Target type mismatch"
  let needed := #[`Manuscript.lemma41_at_integers,
    `Manuscript.IntegerGain,
    `Manuscript.Ordered.moment_bound,
    `StableHeat.Statement.gain_at_each_integer,
    `StableHeat.Growth.Sampling.integer_gain,
    `StableHeat.Growth.Sampling.interval_by_stopping,
    `StableHeat.Growth.Sampling.depth_steps,
    `StableHeat.Growth.SourceStop.by_jensen,
    `StableHeat.Growth.SourceStop.conditional_jensen,
    `StableHeat.Growth.SourceStop.Endpoint.optional,
    `StableHeat.Growth.SourceStop.stopped_density,
    `StableHeat.Growth.SourceStop.stopped_exit,
    `StableHeat.Growth.Laplace.half_mass,
    `StableHeat.Growth.Laplace.compact_window,
    `StableHeat.Growth.Laplace.first_bounds,
    `StableHeat.Growth.Laplace.start_bounds,
    `StableHeat.Growth.Sampling.gap_martingale,
    `StableHeat.Growth.Laplace.localize,
    `StableHeat.Growth.Sampling.Quadratic.verified_tilt,
    `StableHeat.Growth.Sampling.Quadratic.process_limit,
    `StableHeat.Growth.Sampling.Quadratic.exponential_rule,
    `StableHeat.Growth.Sampling.Quadratic.signedLog_quiet,
    `StableHeat.Growth.Sampling.Quadratic.GapModel.likelihood,
    `StableHeat.Growth.Sampling.Quadratic.GapModel.shift,
    `StableHeat.Growth.Sampling.Quadratic.identify_tilt,
    `StableHeat.Growth.Sampling.fixed_cost_limit,
    `StableHeat.Growth.Sampling.last_diverges,
    `StableHeat.Growth.Sampling.scaled_quad,
    `StableHeat.Growth.Sampling.mark_pushforward,
    `StableHeat.Growth.Sampling.forward_scaled,
    `StableHeat.Growth.Sampling.slab_condition,
    `StableHeat.Growth.Sampling.slab_integral,
    `StableHeat.Growth.Sampling.reverse_one,
    `StableHeat.Growth.Sampling.tangentFactor,
    `StableHeat.Growth.Sampling.point,
    `StableHeat.Growth.Sampling.pi_bound,
    `StableHeat.Growth.Sampling.gcost,
    `StableHeat.Growth.Sampling.optional_stop,
    `StableHeat.Growth.Sampling.LogSample.premature_separate_bound,
    `StableHeat.Growth.Sampling.LogSample.contact_j,
    `StableHeat.Growth.Sampling.LogSample.contact_r,
    `StableHeat.Growth.Sampling.LogSample.separate,
    `StableHeat.Growth.Sampling.LogSample.boundary_lower,
    `StableHeat.Growth.Sampling.LogSample.SecondMoments.cost_boundary,
    `StableHeat.Growth.Sampling.LogSample.SecondMoments.likelihood_boundary,
    `StableHeat.Growth.Sampling.AtExit.first_bound,
    `StableHeat.Growth.Sampling.AtExit.second_bound,
    `StableHeat.Growth.Sampling.AtExit.rest_bound,
    `StableHeat.Growth.Sampling.AtExit.exit_bound,
    `StableHeat.Growth.Tangent.convex,
    `StableHeat.Growth.Tangent.lower,
    `StableHeat.Growth.Tangent.upper,
    `StableHeat.Growth.Sampling.Quadratic.GapModel.log_limits,
    `StableHeat.Growth.Sampling.Quadratic.GapModel.box_variances,
    `StableHeat.Growth.Sampling.Quadratic.GapModel.like_terminal,
    `StableHeat.Growth.Sampling.Quadratic.GapModel.gap_terminal,
    `StableHeat.Growth.Sampling.Quadratic.center_log_limits,
    `StableHeat.Growth.Sampling.Quadratic.LogLimits.same,
    `StableHeat.Growth.Sampling.Quadratic.isometry_via_boxes,
    `StableHeat.Growth.Sampling.Quadratic.box_bracket_limit,
    `StableHeat.Growth.Sampling.Quadratic.square_equality,
    `StableHeat.Growth.Sampling.Quadratic.TerminalIntegral.square_boxes,
    `StableHeat.Growth.Sampling.Quadratic.drift_boxes,
    `StableHeat.Growth.Sampling.Quadratic.signed_mark_integral,
    `StableHeat.Growth.Sampling.Quadratic.box_approximation,
    `StableHeat.Growth.Sampling.Quadratic.clipped_sum,
    `StableHeat.Growth.Sampling.Quadratic.box_price,
    `StableHeat.Growth.Sampling.Quadratic.oneBox_tally,
    `StableHeat.Growth.Sampling.Quadratic.markRegion_box,
    `StableHeat.Growth.Sampling.Quadratic.guarded_count,
    `StableHeat.Growth.Sampling.Quadratic.FiniteTotal.sumGuard_bound,
    `StableHeat.Growth.Sampling.Quadratic.Shift.combined_like,
    `StableHeat.Growth.Sampling.Quadratic.Shield.combined,
    `StableHeat.Growth.Sampling.Live.active,
    `StableHeat.Growth.Sampling.Live.slows,
    `StableHeat.Growth.Sampling.choose_tests,
    `StableHeat.Growth.Sampling.Quadratic.verified_drift,
    `StableHeat.Growth.Sampling.gaverage,
    `StableHeat.Growth.Sampling.stopped_fatou,
    `StableHeat.Growth.Sampling.Quadratic.sites_on_path,
    `StableHeat.Growth.Sampling.Quadratic.LocalTests.pi,
    `StableHeat.Growth.Sampling.Quadratic.LocalTests.logPi,
    `StableHeat.Growth.Sampling.Quadratic.AtSite.log_rate,
    `StableHeat.Growth.Sampling.Quadratic.AtSite.pi_rate,
    `StableHeat.Growth.Sampling.Confining.log_by_covariance,
    `StableHeat.Growth.Sampling.Confining.covariance_damping,
    `StableHeat.Growth.Sampling.gpi_by_covariance,
    `StableHeat.Growth.Sampling.error_via_covariance,
    `StableHeat.Growth.Sampling.weighted_entropy,
    `StableHeat.Growth.Sampling.restore_integral,
    `StableHeat.Growth.Sampling.restore_point,
    `StableHeat.Growth.Sampling.covariance_pair,
    `StableHeat.Growth.Sampling.covariance_identity,
    `StableHeat.Growth.Sampling.ry_range,
    `StableHeat.Growth.Sampling.linear_sites,
    `StableHeat.Growth.Sampling.linear_mean,
    `StableHeat.Growth.Sampling.half_site,
    `StableHeat.Growth.Sampling.TiltInput.starting,
    `StableHeat.Growth.Sampling.guard_killed,
    `StableHeat.Growth.Sampling.strictly_killed,
    `StableHeat.Growth.Sampling.y_damping,
    `StableHeat.Growth.Sampling.enlarged_ge,
    `StableHeat.Growth.Sampling.gw_tail,
    `StableHeat.Growth.Sampling.gw,
    `StableHeat.Growth.Sampling.enlarged_cap,
    `StableHeat.Growth.Sampling.relaxation_by_shift,
    `StableHeat.Growth.Sampling.normalized_wall,
    `StableHeat.Growth.Sampling.offset_limit,
    `StableHeat.Growth.Sampling.all_offsets,
    `StableHeat.Growth.Sampling.offsetWall_smooth,
    `StableHeat.Growth.Sampling.posSq_deriv,
    `StableHeat.Growth.Sampling.offsetWall_start,
    `StableHeat.Growth.Sampling.advance_initial,
    `StableHeat.Growth.Sampling.shifted_exterior,
    `StableHeat.Growth.Sampling.shifted_sum,
    `StableHeat.Growth.Sampling.shifted_super,
    `StableHeat.Growth.Sampling.offset_bound,
    `StableHeat.Growth.Sampling.width_ratio,
    `StableHeat.Growth.Sampling.radius_loss,
    `StableHeat.Growth.Sampling.loss_sq,
    `StableHeat.Growth.Sampling.log_cap,
    `StableHeat.Growth.Sampling.launch_tail,
    `StableHeat.Growth.Sampling.interval_distance,
    `StableHeat.Growth.Sampling.linear_surcharge_mean,
    `StableHeat.Growth.Sampling.linear_surcharge_site,
    `StableHeat.Growth.Sampling.difference_range,
    `StableHeat.Growth.Sampling.extra_major,
    `StableHeat.Growth.Sampling.hDrift_leak,
    `StableHeat.Growth.Sampling.gh,
    `StableHeat.Growth.Sampling.surcharge_bound,
    `StableHeat.Growth.Sampling.Quadratic.AtSite.relative_rate,
    `StableHeat.Growth.Sampling.Quadratic.stream_at,
    `StableHeat.Growth.Sampling.Quadratic.LocalTests.mobile,
    `StableHeat.Growth.Sampling.Quadratic.verified_reward,
    `StableHeat.Growth.Sampling.survival_eq,
    `StableHeat.Growth.Sampling.period_value,
    `StableHeat.Growth.Sampling.exp_range,
    `StableHeat.Growth.Sampling.survival_lower,
    `StableHeat.Growth.Sampling.survival_upper,
    `StableHeat.Growth.Sampling.decay_integral,
    `StableHeat.Growth.Sampling.weight_scalar,
    `StableHeat.Growth.Sampling.product_bound,
    `StableHeat.Growth.Sampling.Quadratic.WeightRule.lift,
    `StableHeat.Growth.Sampling.Quadratic.GatedSpan.reward,
    `StableHeat.Growth.Sampling.Quadratic.reward_joint,
    `StableHeat.Growth.Sampling.early_sampling,
    `StableHeat.Growth.Sampling.quotient_floor,
    `StableHeat.Growth.Sampling.translated_total,
    `StableHeat.Growth.Sampling.WindowControl.consumed,
    `StableHeat.Growth.Sampling.glower_numeric,
    `StableHeat.Growth.Sampling.price_growth,
    `StableHeat.Growth.Sampling.both_window_bounds,
    `StableHeat.Growth.Sampling.Quadratic.GatedSpan.falling,
    `StableHeat.Growth.Sampling.Quadratic.Falling.exhaust,
    `StableHeat.Growth.Sampling.Quadratic.killed_eq,
    `StableHeat.Growth.Sampling.Quadratic.pi_supermartingale,
    `StableHeat.Growth.Sampling.Quadratic.fiber_charge,
    `StableHeat.Growth.Sampling.Quadratic.moment_at_time,
    `StableHeat.Growth.Sampling.discarded_slice,
    `StableHeat.Growth.Sampling.Live.event_eq,
    `StableHeat.Growth.Sampling.Live.small_upper,
    `StableHeat.Growth.Sampling.relative_mass,
    `StableHeat.Growth.Sampling.ratio_zero,
    `StableHeat.Growth.Sampling.rn_real,
    `StableHeat.Growth.Sampling.under_second_law,
    `StableHeat.Growth.Sampling.density_chain,
    `StableHeat.Growth.Sampling.Confining.jensen_exact,
    `StableHeat.Growth.Sampling.Confining.density_result,
    `StableHeat.Growth.Sampling.Live.price_by_density,
    `StableHeat.Growth.Sampling.DensityResult.cost,
    `StableHeat.Growth.Sampling.lastPower,
    `StableHeat.Growth.Sampling.last_bound,
    `StableHeat.Growth.Sampling.choose_delta,
    `StableHeat.Growth.Sampling.weight_bounds,
    `StableHeat.Growth.Sampling.retention_by_density,
    `StableHeat.Growth.Sampling.finite_by_stopping,
    `StableHeat.Growth.Sampling.tails_small]
  let excluded := #[`Manuscript.lemma41,
    `Manuscript.lemma41_alternate,
    `StableHeat.Statement.gain,
    `StableHeat.Growth.surge,
    `StableHeat.Growth.price_lower,
    `StableHeat.Growth.Sampling.reverse,
    `StableHeat.Growth.Sampling.Quadratic.GapModel.gap_norm,
    `StableHeat.Growth.Sampling.Quadratic.GapModel.like_norm,
    `StableHeat.Growth.Sampling.gpi,
    `StableHeat.Growth.Sampling.Confining.log_drift,
    `StableHeat.Growth.Sampling.Confining.damping,
    `StableHeat.Growth.Sampling.diffusion_wall,
    `StableHeat.Growth.Sampling.relaxation,
    `StableHeat.Growth.Sampling.normalized_exterior,
    `StableHeat.Growth.Sampling.extra_site,
    `StableHeat.Growth.Sampling.surcharge_sites,
    `StableHeat.Growth.Sampling.Confining.cost_on_small,
    `StableHeat.Growth.Sampling.Live.price_on_event,
    `StableHeat.Growth.Sampling.CanChange,
    `StableHeat.Growth.Sampling.CanChange.verified,
    `StableHeat.Growth.Sampling.parameters,
    `StableHeat.Growth.Sampling.interval_via_sampling,
    `StableHeat.Growth.Sampling.no_small_scales,
    `StableHeat.Growth.Sampling.actual_retention]
  let (n, ax) ← traceDependencies env #[root] false needed excluded
  unless ax == allowed.qsort Name.lt do throwError "Unexpected axioms"
  IO.println s!"Checked {root} : Manuscript.Lemma41, closure = {n}"
  IO.println s!"  Required dependencies found = {needed}"
  IO.println s!"  Excluded dependencies absent = {excluded}"


set_option maxHeartbeats 84000000 in
run_cmd do
  let env ← getEnv
  let root := `Manuscript.lemma42_by_stopping
  let some (.thmInfo decl) := env.toKernelEnv.find? root | throwError "Missing target"
  unless decl.type.isConstOf `Manuscript.Lemma42 do throwError "Target type mismatch"
  let needed := #[`StableHeat.Statement.multi_by_stopping,
    `StableHeat.Growth.multi_by_stopping,
    `StableHeat.Growth.Sampling.interval_by_stopping,
    `StableHeat.Growth.Sampling.one_interval_by_stopping,
    `StableHeat.Growth.Sampling.integer_gain,
    `StableHeat.Growth.Sampling.depth_steps,
    `StableHeat.Growth.epoch_anti,
    `StableHeat.Growth.epoch_step,
    `StableHeat.Growth.epoch_mem,
    `StableHeat.Growth.epoch_last,
    `StableHeat.Growth.epoch_cover,
    `StableHeat.Growth.scaleBackground,
    `StableHeat.Growth.radiusRatio,
    `StableHeat.Growth.excessLaw,
    `StableHeat.Growth.Share.exceptional_by_bracket,
    `StableHeat.Growth.Fluct.variance,
    `StableHeat.Growth.Fluct.likely,
    `StableHeat.Growth.PinnedLaw.positive,
    `StableHeat.Growth.PinnedLaw.finite2,
    `StableHeat.Growth.PinnedLaw.mean2,
    `StableHeat.Growth.PinnedLaw.mean4,
    `StableHeat.Growth.PinnedLaw.transport2,
    `StableHeat.Growth.PinnedLaw.moments,
    `StableHeat.Growth.PinnedLaw.cross2,
    `StableHeat.Growth.PinnedLaw.centered,
    `StableHeat.Growth.PinnedLaw.array,
    `StableHeat.Growth.PinnedLaw.radius_prefix,
    `StableHeat.Growth.half_loss,
    `StableHeat.Growth.loss_pos,
    `StableHeat.Growth.deficit_slope,
    `StableHeat.Growth.deficit_large,
    `StableHeat.Growth.price_bad,
    `StableHeat.Growth.exact_count_bound,
    `StableHeat.Growth.exact_exception_cost,
    `StableHeat.Growth.Share.past,
    `StableHeat.Growth.Share.down_conditional,
    `StableHeat.Growth.logFall_gt,
    `StableHeat.Growth.Share.step_moment,
    `StableHeat.Growth.Dyadic.screen_start,
    `StableHeat.Growth.Dyadic.screen_terminal,
    `StableHeat.Growth.Dyadic.screen_left,
    `StableHeat.Growth.Dyadic.uniform_left,
    `StableHeat.Growth.Dyadic.terminal_formula,
    `StableHeat.Growth.Dyadic.mass_formula,
    `StableHeat.Growth.Dyadic.interaction,
    `StableHeat.Growth.Dyadic.rate_identity,
    `StableHeat.Growth.Dyadic.screen_rate,
    `StableHeat.Growth.Dyadic.screen_cap,
    `StableHeat.Growth.Dyadic.screen_bracket_bounds,
    `StableHeat.Growth.Dyadic.screen_martingale,
    `StableHeat.Growth.Dyadic.bracket_formula,
    `StableHeat.Growth.Dyadic.bracket_paths,
    `StableHeat.Growth.Dyadic.Signal.martingale,
    `StableHeat.Growth.Dyadic.Signal.square_martingale,
    `StableHeat.Growth.Dyadic.Signal.bracket_law,
    `StableHeat.Growth.Dyadic.second_on_clock,
    `StableHeat.Growth.Dyadic.wave_by_bracket,
    `StableHeat.Growth.Dyadic.Wave.cross,
    `StableHeat.Growth.Dyadic.cross_time,
    `StableHeat.Growth.Dyadic.noise_array,
    `StableHeat.Growth.Dyadic.lower_prefix,
    `StableHeat.Growth.Dyadic.screen_expense,
    `StableHeat.Growth.Dyadic.screen_prefix,
    `StableHeat.Restart.strict_slack,
    `StableHeat.Restart.branch_good,
    `StableHeat.Restart.Law.noise,
    `StableHeat.Restart.Law.shared,
    `StableHeat.Restart.factorized_ae,
    `StableHeat.Restart.split_conditional,
    `StableHeat.Restart.conditional_pair,
    `StableHeat.Restart.readField_pred,
    `StableHeat.Restart.readField_agrees,
    `StableHeat.Restart.readField_left,
    `StableHeat.Restart.finiteLimit_meas,
    `StableHeat.Restart.finiteLimit_of_tendsto,
    `StableHeat.Restart.finiteLimit_of_divergent,
    `StableHeat.Restart.finiteLimit_nn,
    `StableHeat.Restart.countable_jumps,
    `StableHeat.Restart.Matches.agrees,
    `StableHeat.Restart.pull_plan,
    `StableHeat.Restart.RecordLimit.lift,
    `StableHeat.Restart.Evolution.fixed,
    `StableHeat.Restart.one_subsequence,
    `StableHeat.Restart.record_law,
    `StableHeat.Restart.Side.converges,
    `StableHeat.Restart.common_probes,
    `StableHeat.Restart.RandomTwin.probes,
    `StableHeat.Restart.RandomTwin.split_by_bands,
    `StableHeat.Restart.Side.segment_from_probes,
    `StableHeat.Restart.noise_integrable,
    `StableHeat.Restart.payment_ae,
    `StableHeat.Restart.ae_total_small,
    `StableHeat.Restart.counting_limit,
    `StableHeat.Restart.intensity_limit,
    `StableHeat.Restart.small_ordinary_error,
    `StableHeat.Restart.ordinary_convergence,
    `StableHeat.Restart.boundedField_cap,
    `StableHeat.Restart.boundedField_int,
    `StableHeat.Restart.boundedField_full,
    `StableHeat.Restart.boundedField_charge,
    `StableHeat.Restart.boundedField_limit,
    `StableHeat.Restart.boundedField_identifies,
    `StableHeat.Restart.all_tests,
    `StableHeat.Restart.all_times,
    `StableHeat.Restart.ordered_map,
    `StableHeat.Restart.respects_encode,
    `StableHeat.Restart.recover_marks,
    `StableHeat.Restart.all_observations,
    `StableHeat.Restart.conditional_ratio,
    `StableHeat.Restart.conditional_capital,
    `StableHeat.Restart.observation_law,
    `StableHeat.Restart.past_encode,
    `StableHeat.Restart.conditional_lower,
    `StableHeat.Restart.step_units,
    `StableHeat.Restart.epoch_height,
    `StableHeat.Restart.mean_from_ratio,
    `StableHeat.Restart.mean_on_good,
    `StableHeat.Restart.interval_rule_by_stopping,
    `StableHeat.Restart.floor_at,
    `StableHeat.Restart.conditional_bounds,
    `StableHeat.Restart.drop_at,
    `StableHeat.Restart.drop_probability,
    `StableHeat.Restart.rewards_all,
    `StableHeat.Restart.drops_all,
    `StableHeat.Restart.both_bounds,
    `StableHeat.Restart.least_crossing,
    `StableHeat.Restart.FirstAbove.base,
    `StableHeat.Restart.FirstAbove.gain,
    `StableHeat.Restart.sum_height,
    `StableHeat.Restart.log_chain,
    `StableHeat.Restart.all_heights,
    `StableHeat.Restart.path_chain,
    `StableHeat.Restart.find_scale,
    `StableHeat.Restart.full_climb,
    `StableHeat.Restart.seven_delta,
    `StableHeat.Restart.path_by_stopping,
    `StableHeat.Restart.Zoom.state_mass,
    `StableHeat.Restart.Zoom.clock_volume,
    `StableHeat.Restart.Zoom.place_volume,
    `StableHeat.Restart.Zoom.jump_nu,
    `StableHeat.Restart.Zoom.jump_balance,
    `StableHeat.Restart.Zoom.cancel_units,
    `StableHeat.Restart.Zoom.intensity_eq,
    `StableHeat.Restart.Zoom.noise,
    `StableHeat.Restart.Zoom.map_small,
    `StableHeat.Restart.Zoom.field,
    `StableHeat.Restart.Zoom.integral,
    `StableHeat.Restart.Zoom.evolution,
    `StableHeat.Restart.Zoom.randomTwin,
    `StableHeat.Restart.Zoom.given_info,
    `StableHeat.Restart.Zoom.fragment_read,
    `StableHeat.Restart.Zoom.fragment_last,
    `StableHeat.Restart.Zoom.fragment_log,
    `StableHeat.Restart.Zoom.law_given_info,
    `StableHeat.Restart.Zoom.payout_on_record,
    `StableHeat.Restart.Zoom.payout_integral,
    `StableHeat.Restart.Zoom.gain_given_info,
    `StableHeat.Restart.Zoom.note_read,
    `StableHeat.Restart.Zoom.event_bound,
    `StableHeat.Restart.Zoom.criteria_by_ratio,
    `StableHeat.Restart.Zoom.mean_by_ratio,
    `StableHeat.Restart.Zoom.admissible,
    `StableHeat.Restart.Zoom.difference_scale]
  let excluded := #[`Manuscript.lemma42,
    `Manuscript.lemma42_alternate,
    `StableHeat.Statement.multi,
    `StableHeat.Statement.multi_by_sampling,
    `StableHeat.Growth.multi_by_sampling,
    `StableHeat.Growth.Sampling.one_interval_verified,
    `StableHeat.Growth.Dyadic.Signal.wave,
    `StableHeat.Growth.Dyadic.Signal.second_moment,
    `StableHeat.Growth.Dyadic.screen_wave,
    `StableHeat.Growth.Share.exceptional_count,
    `StableHeat.Growth.bad_scales,
    `StableHeat.Growth.surge,
    `StableHeat.Growth.grid_gain,
    `StableHeat.Restart.RandomTwin.split,
    `StableHeat.Restart.RandomTwin.lower,
    `StableHeat.Restart.RandomTwin.on_key,
    `StableHeat.Restart.Evolution.branches,
    `StableHeat.Restart.RecordLimit.condition,
    `StableHeat.Restart.Zoom.mean,
    `StableHeat.Restart.Zoom.lower,
    `StableHeat.Restart.mean_at_epoch,
    `StableHeat.Restart.climb,
    `StableHeat.Restart.interval_rule,
    `StableHeat.Restart.last_crossing,
    `StableHeat.Restart.six_delta,
    `StableHeat.Restart.valid_on_path,
    `StableHeat.Statement.main,
    `Manuscript.main]
  let (n, ax) ← traceDependencies env #[root] false needed excluded
  unless ax == allowed.qsort Name.lt do throwError "Unexpected axioms"
  IO.println s!"Checked {root} : Manuscript.Lemma42, closure = {n}"
  IO.println s!"  Required dependencies found = {needed}"
  IO.println s!"  Excluded dependencies absent = {excluded}"


set_option maxHeartbeats 45000000 in
run_cmd do
  let env ← getEnv
  let root := `StableHeat.Restart.RandomTwin.disintegration
  let some (.thmInfo _) := env.toKernelEnv.find? root | throwError "Missing target"
  let needed := #[`StableHeat.Restart.RandomTwin.split_by_bands,
    `StableHeat.Restart.RandomTwin.probes,
    `StableHeat.Restart.common_probes,
    `StableHeat.Restart.one_subsequence,
    `StableHeat.Restart.Side.probeLimit_meas,
    `StableHeat.Restart.Side.measurable_cutPayment,
    `StableHeat.Restart.raw_pay_meas,
    `StableHeat.Restart.sf_records,
    `StableHeat.Restart.sf_finite_layers,
    `StableHeat.Restart.record_law,
    `StableHeat.Restart.Conditioned.masses,
    `StableHeat.Restart.segment_mass_time,
    `StableHeat.Restart.Side.full_convergence,
    `StableHeat.Restart.Side.segment_from_probes,
    `StableHeat.Restart.boundedField_limit,
    `StableHeat.Restart.boundedField_identifies,
    `StableHeat.Restart.all_tests,
    `StableHeat.Restart.all_times,
    `StableHeat.Restart.ordered_iff,
    `StableHeat.Restart.readField_left,
    `StableHeat.Restart.readField_pred,
    `StableHeat.Restart.branch_good,
    `StableHeat.Restart.split_conditional,
    `StableHeat.Restart.factorized_ae,
    `StableHeat.SPDE.Dynkin.total_mean,
    `StableHeat.SPDE.Segment.total_integrable]
  let excluded := #[`StableHeat.Restart.RandomTwin.split,
    `StableHeat.Restart.RandomTwin.lower,
    `StableHeat.Restart.Evolution.branches,
    `StableHeat.Restart.RecordLimit.condition,
    `Manuscript.lemma42_by_stopping,
    `Manuscript.main]
  let (n, ax) ← traceDependencies env #[root] false needed excluded
  unless ax == allowed.qsort Name.lt do throwError "Unexpected axioms"
  IO.println s!"Checked {root} : theorem, closure = {n}"
  IO.println s!"  Required dependencies found = {needed}"
  IO.println s!"  Excluded dependencies absent = {excluded}"


set_option maxHeartbeats 99000000 in
run_cmd do
  let env ← getEnv
  let root := `Manuscript.proposition43_by_stopping
  let some (.thmInfo decl) := env.toKernelEnv.find? root | throwError "Missing target"
  unless decl.type.isConstOf `Manuscript.Proposition43 do throwError "Target type mismatch"
  let needed := #[`Manuscript.growth_range_by_pairing,
    `Manuscript.Marks.successful,
    `Manuscript.Marks.future,
    `Manuscript.Marks.continuation,
    `Manuscript.Marks.envelope,
    `Manuscript.Marks.levels,
    `StableHeat.Selection.Randomized.packing_by_conditioning,
    `StableHeat.Selection.Randomized.before_compact,
    `StableHeat.Growth.multi_by_stopping,
    `StableHeat.Growth.Sampling.one_interval_by_stopping,
    `StableHeat.Restart.RandomTwin.split_by_bands,
    `StableHeat.Cut.growth_by_stopping,
    `StableHeat.Cut.growth_from_windows,
    `StableHeat.Cut.uniform_path,
    `StableHeat.Cut.bill_place,
    `StableHeat.Cut.atom_charge,
    `StableHeat.Cut.atom_series,
    `StableHeat.Cut.compact_place,
    `StableHeat.Cut.failing_cutoffs,
    `StableHeat.Cut.centered_subseq,
    `StableHeat.Cut.state_seq,
    `StableHeat.Cut.compact_recenter,
    `StableHeat.Cut.continuous_recenter,
    `StableHeat.Cut.recenter_lim,
    `StableHeat.Cut.shift_prob,
    `StableHeat.Cut.recenter_ne,
    `StableHeat.Cut.recenter_mass,
    `StableHeat.Cut.recenter_place,
    `StableHeat.Cut.undo_limit,
    `StableHeat.Cut.undo_pair,
    `StableHeat.Cut.undo_recenter,
    `StableHeat.Cut.closed_centered_tests,
    `StableHeat.Cut.ledger_recenter,
    `StableHeat.Cut.recenter_eval,
    `StableHeat.Cut.ledger_lim,
    `StableHeat.Joint.mass_of_heat,
    `StableHeat.Joint.heat_l1,
    `StableHeat.Joint.initial_l1,
    `StableHeat.Joint.scheffe,
    `StableHeat.Joint.gap_cap,
    `StableHeat.Joint.spacetime_stability,
    `StableHeat.Joint.vanish_under_moving_bound,
    `StableHeat.Cut.density_stability,
    `StableHeat.Cut.eval_stability,
    `StableHeat.Joint.Run.strong,
    `StableHeat.Joint.Run.strong_varying,
    `StableHeat.Joint.tracks_noise,
    `StableHeat.Joint.Run.tracks_sequence,
    `StableHeat.Joint.tracks_two_fields,
    `StableHeat.Joint.changing_law,
    `StableHeat.Joint.changing_subseq,
    `StableHeat.Joint.closed_strip_order,
    `StableHeat.Joint.strip_order_before,
    `StableHeat.Joint.strip_order_limit,
    `StableHeat.Joint.order_on_strip,
    `StableHeat.Joint.closed_order,
    `StableHeat.Joint.moving_order,
    `StableHeat.Joint.moving_twin,
    `StableHeat.Joint.Run.solution,
    `Manuscript.Mesh.rightAE_le,
    `StableHeat.Cut.WindowLimit.project_cont,
    `StableHeat.Cut.WindowLimit.projectPair_cont,
    `StableHeat.Cut.WindowLimit.start_projection,
    `StableHeat.Cut.WindowLimit.end_projection,
    `StableHeat.Cut.WindowLimit.moving_path,
    `StableHeat.Cut.WindowLimit.cutMass_ae,
    `StableHeat.Cut.WindowLimit.limit_ae,
    `StableHeat.Cut.WindowLimit.averageMap_lipschitz,
    `StableHeat.Cut.WindowLimit.margin_attained,
    `StableHeat.Cut.WindowLimit.good_iff,
    `StableHeat.Cut.WindowLimit.good_open,
    `StableHeat.Cut.WindowLimit.good_past,
    `StableHeat.Cut.WindowLimit.terminal_price,
    `StableHeat.Cut.WindowLimit.average_identity,
    `StableHeat.Cut.WindowLimit.cut_identity,
    `StableHeat.Cut.WindowLimit.weighted_cut,
    `StableHeat.Cut.WindowLimit.law_identity,
    `StableHeat.Cut.WindowLimit.terminal_cont,
    `StableHeat.Cut.WindowLimit.terminal_eq,
    `StableHeat.Cut.WindowLimit.tail_portmanteau,
    `StableHeat.Cut.WindowLimit.remove_scale,
    `StableHeat.Cut.WindowLimit.open_at_half,
    `StableHeat.Cut.WindowLimit.eventual_good,
    `StableHeat.Cut.WindowLimit.limit_windows,
    `StableHeat.Cut.WindowLimit.probability_liminf,
    `StableHeat.Cut.ShortDip.entry_exact,
    `StableHeat.Cut.ShortDip.entry_touches,
    `StableHeat.Cut.ShortDip.dip_bounded,
    `StableHeat.Cut.ShortDip.dip_exact,
    `StableHeat.Cut.ShortDip.shifted_mean,
    `StableHeat.Cut.ShortDip.stopped_volume,
    `StableHeat.Cut.ShortDip.wage_stopped,
    `StableHeat.Cut.ShortDip.stopped_cost,
    `StableHeat.Cut.ShortDip.endpoint_estimate,
    `StableHeat.Cut.ShortDip.max_tail,
    `StableHeat.Cut.ShortDip.real_oscillation,
    `StableHeat.Cut.ShortDip.smallEnd_read,
    `StableHeat.Cut.ShortDip.price_at_dip,
    `StableHeat.Cut.ShortDip.short_dip,
    `StableHeat.Cut.ShortDip.debut_swing,
    `StableHeat.Cut.ShortDip.exact_short_price,
    `StableHeat.Cut.ShortDip.instant_price,
    `StableHeat.Cut.ShortDip.missed_dip,
    `StableHeat.Cut.ShortDip.detect_first_drop,
    `StableHeat.Cut.ShortDip.loss_bound,
    `StableHeat.Cut.ShortDip.balance,
    `StableHeat.Cut.ShortDip.penalty_bound,
    `StableHeat.Cut.ShortDip.survival,
    `StableHeat.Cut.ShortDip.fixed_radius,
    `StableHeat.Cut.ShortDip.penalty_limit,
    `StableHeat.Cut.ShortDip.vanishing_radius,
    `StableHeat.Cut.ShortDip.survives,
    `StableHeat.Cut.ShortDip.transfer]
  let excluded := #[`Manuscript.proposition43,
    `Manuscript.proposition43_by_conditioning,
    `Manuscript.lemma42,
    `Manuscript.main,
    `Manuscript.proposition44_by_joint_limit,
    `StableHeat.Statement.main,
    `StableHeat.Growth.grid_gain,
    `StableHeat.Growth.surge,
    `StableHeat.Growth.multi_by_sampling,
    `StableHeat.Cut.growth,
    `StableHeat.Cut.growth_by_sampling,
    `StableHeat.Joint.Run.twin,
    `StableHeat.Joint.Run.ordered,
    `StableHeat.Joint.Run.ordered_at,
    `StableHeat.Cut.WindowLimit.mass_path_stability,
    `StableHeat.Cut.WindowLimit.track_one,
    `StableHeat.Cut.WindowLimit.path_tendsto,
    `StableHeat.Cut.WindowLimit.path_subseq,
    `StableHeat.Cut.WindowLimit.open_lower,
    `StableHeat.Cut.ShortDip.dip_bound,
    `StableHeat.Cut.Laplace.cutoff_drift]
  let (n, ax) ← traceDependencies env #[root] false needed excluded
  unless ax == allowed.qsort Name.lt do throwError "Unexpected axioms"
  IO.println s!"Checked {root} : Manuscript.Proposition43, closure = {n}"
  IO.println s!"  Required dependencies found = {needed}"
  IO.println s!"  Excluded dependencies absent = {excluded}"


set_option maxHeartbeats 130000000 in
run_cmd do
  let env ← getEnv
  let root := `Manuscript.proposition44_by_joint_limit
  let some (.thmInfo decl) := env.toKernelEnv.find? root | throwError "Missing target"
  unless decl.type.isConstOf `Manuscript.Proposition44 do throwError "Target type mismatch"
  let needed := #[`Manuscript.Proposition44,
    `Manuscript.Mesh.Coupled.separation,
    `Manuscript.Mesh.Coupled.positive_duration,
    `Manuscript.Mesh.Coupled.signed_probability,
    `Manuscript.Mesh.Coupled.difference_area,
    `StableHeat.Paper.expected_duration,
    `StableHeat.Paper.duration_pos,
    `StableHeat.Area.area,
    `StableHeat.Area.cutoff,
    `StableHeat.Area.mcutoff,
    `StableHeat.Area.area_eq,
    `StableHeat.Area.area_field,
    `StableHeat.Cut.Ranked.no_cauchy_sequence,
    `StableHeat.Cut.Ranked.separated_subsequences,
    `StableHeat.Cut.Ranked.gap_with_estimates,
    `StableHeat.Selection.Randomized.growth_by_stopping,
    `StableHeat.Selection.Randomized.packing_by_conditioning,
    `StableHeat.Cut.Ranked.ranked_trials,
    `StableHeat.Cut.Ranked.row_eventually,
    `StableHeat.Cut.Ranked.prescribed_cutoffs,
    `StableHeat.Cut.Ranked.estimates_at_scale,
    `StableHeat.Selection.Randomized.flip_quantile,
    `StableHeat.Selection.Randomized.T_by_conditioning,
    `StableHeat.Selection.Randomized.accepted_replace,
    `StableHeat.Cut.Ranked.same_branches,
    `StableHeat.Cut.Ranked.exact_change,
    `StableHeat.Cut.Ranked.one_point_changed,
    `StableHeat.Cut.Ranked.unchanged_at_rank,
    `StableHeat.Cut.Ranked.literal_stable,
    `StableHeat.Cut.Ranked.stable_by_real_ages,
    `StableHeat.Cut.Ranked.read_coins,
    `StableHeat.Cut.Ranked.complete_history,
    `StableHeat.Cut.Ranked.right_history,
    `StableHeat.Cut.Ranked.candidate_stops,
    `StableHeat.Cut.Ranked.arrival_stops,
    `StableHeat.Cut.Ranked.all_arrival_times,
    `StableHeat.Cut.Ranked.trace_exists,
    `Manuscript.Details.stopped_rain,
    `StableHeat.Cut.Ranked.future_section,
    `StableHeat.Cut.Ranked.future_on_trace,
    `StableHeat.Cut.Ranked.future_after_history,
    `StableHeat.Cut.Ranked.conditional_future,
    `StableHeat.Cut.Ranked.future_at_actual_time,
    `StableHeat.Cut.Ranked.full_conditional,
    `StableHeat.Cut.Ranked.single_conditional,
    `StableHeat.Cut.Ranked.all_literal,
    `StableHeat.Cut.Ranked.estimates_for_one_row,
    `StableHeat.Cut.Ranked.choose_ranked,
    `StableHeat.Growth.PinnedLaw.moment_submartingale,
    `StableHeat.Growth.PinnedLaw.finite_max,
    `StableHeat.Growth.PinnedLaw.moment_maximal,
    `StableHeat.Growth.PinnedLaw.one_radius,
    `StableHeat.Growth.PinnedLaw.windows,
    `StableHeat.Cut.Concentration.center_limit,
    `StableHeat.Cut.Concentration.center_bound,
    `StableHeat.Cut.Concentration.outside_lower,
    `StableHeat.Cut.Concentration.fail_from_right,
    `StableHeat.Cut.Concentration.inside_by_rationals,
    `StableHeat.Cut.Concentration.recorded_iff,
    `StableHeat.Cut.Concentration.all_times_iff,
    `StableHeat.Cut.Ranked.order_at_ranks,
    `StableHeat.Cut.Ranked.regular_at_ranks,
    `StableHeat.Cut.Ranked.actual_at_ranks,
    `StableHeat.Cut.Couple.jump_bound,
    `StableHeat.Cut.Concentration.integrated_gap_power,
    `StableHeat.Cut.Concentration.gap_integral,
    `StableHeat.Cut.Concentration.cut_gap_power,
    `StableHeat.Cut.Concentration.cut_gap_maximal,
    `StableHeat.Cut.Concentration.centered_gap_value,
    `StableHeat.Cut.Concentration.rain_tail,
    `StableHeat.Cut.Concentration.ordinary_tail,
    `StableHeat.Cut.Concentration.integrate_tail,
    `StableHeat.Cut.Concentration.power_tail,
    `StableHeat.Cut.Concentration.threshold,
    `StableHeat.Cut.Concentration.tilted,
    `StableHeat.Cut.Concentration.single,
    `StableHeat.Cut.Ranked.conditional_actual,
    `StableHeat.Cut.Ranked.class_known,
    `StableHeat.Cut.Ranked.massNow_read,
    `StableHeat.Cut.Ranked.at_stop,
    `StableHeat.Cut.Ranked.late_known,
    `StableHeat.Cut.Ranked.late_level,
    `StableHeat.Cut.Ranked.conditional_required,
    `StableHeat.Cut.Ranked.late_at_rank,
    `StableHeat.Cut.Ranked.late_at_arrival,
    `StableHeat.Cut.Ranked.late_charge,
    `StableHeat.Cut.Ranked.rate_of_charge,
    `StableHeat.Cut.Ranked.two_cases_at_arrival,
    `StableHeat.Cut.Concentration.close_means_apart,
    `StableHeat.Cut.lenses,
    `StableHeat.Cut.lens_test,
    `StableHeat.Cut.Concentration.pair_exit_exact,
    `StableHeat.Cut.Concentration.immediate_exit,
    `StableHeat.Cut.Concentration.rates_before,
    `StableHeat.Cut.Concentration.simultaneous_rates,
    `StableHeat.Cut.Concentration.tested_martingale,
    `StableHeat.Cut.Concentration.noise_starts,
    `StableHeat.Cut.Concentration.noise_cadlag,
    `StableHeat.Cut.Concentration.bounded_path_variation,
    `StableHeat.Cut.Concentration.zero_with_continuous,
    `StableHeat.Cut.Concentration.pure_jump_noise,
    `StableHeat.Cut.Concentration.paired_components,
    `StableHeat.Cut.Concentration.all_ages_disjoint,
    `StableHeat.Cut.Concentration.full_cross_zero,
    `StableHeat.Cut.Concentration.shifted_components,
    `StableHeat.Cut.Concentration.net_integral_cond,
    `StableHeat.Cut.Concentration.clip_by_drift,
    `StableHeat.Cut.Concentration.bond_step_drift,
    `StableHeat.Cut.Concentration.shifted_limit,
    `StableHeat.Cut.Concentration.step_while_running,
    `StableHeat.Cut.Concentration.live_comparison,
    `StableHeat.Cut.Concentration.pair_supermartingale,
    `StableHeat.Cut.Concentration.stopped_pair,
    `StableHeat.Cut.Concentration.surviving_product,
    `StableHeat.Cut.Concentration.lenses_alive,
    `StableHeat.Cut.Concentration.two_curves_pause,
    `StableHeat.Cut.Ranked.product_bound,
    `StableHeat.Cut.Ranked.short_bound,
    `StableHeat.Cut.Ranked.early_at_arrival,
    `StableHeat.Cut.Ranked.short_literal,
    `StableHeat.Selection.Randomized.Conditions.path_bound,
    `StableHeat.Cut.Concentration.total_bounds,
    `StableHeat.Cut.Ranked.success_probability,
    `StableHeat.Cut.Ranked.first_by_rank,
    `StableHeat.Cut.Ranked.optional_indicator,
    `StableHeat.Cut.Ranked.optional_for_sum,
    `StableHeat.Cut.Ranked.one_class,
    `StableHeat.Cut.Ranked.weighted_sum,
    `StableHeat.Cut.Ranked.later_sum,
    `StableHeat.Cut.Ranked.one_dyadic_row,
    `StableHeat.Cut.Ranked.sum_classes,
    `StableHeat.Cut.Ranked.paid_mean_by_conditioning,
    `StableHeat.Cut.Ranked.paid_sum,
    `StableHeat.Cut.Ranked.ranked_second,
    `StableHeat.Cut.Ranked.second_by_ranks,
    `StableHeat.Cut.Ranked.literal_count_eq,
    `StableHeat.Cut.Ranked.literal_integrable,
    `StableHeat.Cut.Ranked.literal_second,
    `StableHeat.Cut.Concentration.interval_mass,
    `StableHeat.Cut.Concentration.area_branches,
    `StableHeat.Cut.Concentration.area_replace,
    `StableHeat.Cut.Ranked.displacement_eq,
    `StableHeat.Cut.Ranked.displacement_all,
    `StableHeat.Cut.Ranked.area_fatou,
    `StableHeat.Cut.Concentration.large_factor,
    `StableHeat.Cut.Concentration.large_known,
    `StableHeat.Cut.Concentration.large_L1,
    `StableHeat.Cut.Concentration.invisible,
    `StableHeat.Cut.Concentration.split_given_invariance,
    `StableHeat.Cut.Ranked.bad_cauchy,
    `StableHeat.Cut.Ranked.literal_deviation,
    `StableHeat.Cut.Ranked.separate_rows,
    `StableHeat.Cut.Ranked.no_limit_by_rows,
    `StableHeat.Cut.Ranked.gap_from_cauchy,
    `Manuscript.Mesh.Coupled.coupled_extract,
    `Manuscript.Mesh.Coupled.CoupledLaw.independent,
    `Manuscript.Mesh.Coupled.CoupledLaw.solutions,
    `Manuscript.Mesh.Coupled.amount_lip,
    `Manuscript.Mesh.Coupled.CoupledLaw.closed_gap,
    `Manuscript.Mesh.Coupled.CoupledLaw.area_gap,
    `Manuscript.Mesh.Coupled.signed_gap,
    `StableHeat.Spatial.positive_box,
    `StableHeat.Spatial.moveNoise,
    `StableHeat.Spatial.move_integral,
    `StableHeat.Spatial.move_solution,
    `StableHeat.Spatial.pair_spatial,
    `StableHeat.Spatial.integral_gap,
    `Manuscript.Mesh.Coupled.signed_gap_in_box,
    `Manuscript.Mesh.Coupled.signed_gap_translated,
    `StableHeat.Cut.Ranked.fineRow,
    `StableHeat.Cut.gapRoot,
    `StableHeat.Cut.Concentration.gap_power_cost,
    `StableHeat.Cut.Concentration.left_amount_ae,
    `StableHeat.Cut.Concentration.point_bound,
    `Manuscript.Mesh.excess_layer,
    `StableHeat.Cut.Ranked.exit_insert,
    `StableHeat.Cut.Ranked.tested_insert,
    `StableHeat.Cut.Ranked.short_conditional,
    `StableHeat.Cut.Concentration.pair_budget,
    `StableHeat.Cut.Ranked.condition_success,
    `StableHeat.Cut.Ranked.conditional_actual_pair,
    `StableHeat.Cut.Ranked.stop_known,
    `StableHeat.Cut.Ranked.optional_pair,
    `StableHeat.Cut.Ranked.finished_int,
    `StableHeat.Cut.Ranked.optional_chain,
    `StableHeat.Cut.Ranked.all_histories,
    `StableHeat.Cut.Ranked.all_arrivals,
    `StableHeat.Cut.Ranked.selected_near,
    `StableHeat.Cut.Ranked.row_bound,
    `StableHeat.Cut.Ranked.paid_conditional,
    `StableHeat.Cut.Concentration.rank_displaced,
    `StableHeat.Cut.Ranked.deviation_chain,
    `StableHeat.Cut.Concentration.coarse_L1,
    `StableHeat.Cut.Ranked.RowEstimates.lower,
    `StableHeat.Cut.Concentration.large_approx,
    `StableHeat.Growth.multi_by_stopping,
    `StableHeat.Restart.interval_rule_by_stopping,
    `StableHeat.Cut.growth_by_stopping,
    `StableHeat.Cut.Ranked.incoming_law,
    `StableHeat.Cut.Ranked.independent_incoming,
    `StableHeat.Cut.Ranked.joint_at_arrival,
    `StableHeat.Cut.Ranked.truncate_history,
    `StableHeat.Cut.Ranked.rank_moments,
    `StableHeat.Cut.Ranked.ranked_extraction,
    `StableHeat.Cut.Concentration.clip_decomposition,
    `StableHeat.Cut.Concentration.tested_increment,
    `StableHeat.Cut.Concentration.drift_by_net,
    `StableHeat.Cut.Concentration.forecast_with_noise,
    `StableHeat.Cut.Concentration.drift_increment,
    `StableHeat.Cut.Concentration.innovation_martingale,
    `StableHeat.Cut.Concentration.no_joint_jump,
    `StableHeat.Cut.Concentration.split_vanish,
    `StableHeat.Cut.Concentration.positive_jump,
    `StableHeat.Cut.Concentration.full_size,
    `StableHeat.Cut.Ranked.two_cases,
    `StableHeat.Cut.Ranked.charge_integral,
    `StableHeat.Cut.Ranked.square_tonelli,
    `StableHeat.Cut.Ranked.class_partition,
    `StableHeat.Cut.Ranked.all_pairs,
    `Manuscript.Mesh.Coupled.vague,
    `Manuscript.Mesh.Coupled.draw_meas,
    `Manuscript.Mesh.Coupled.law_measure,
    `Manuscript.Mesh.Coupled.draw_compact,
    `Manuscript.Mesh.Coupled.laws_compact,
    `Manuscript.Mesh.Coupled.extract,
    `Manuscript.Mesh.Coupled.first_law,
    `Manuscript.Mesh.Coupled.second_law,
    `Manuscript.Mesh.Coupled.CoupledLaw.left,
    `Manuscript.Mesh.Coupled.CoupledLaw.right,
    `Manuscript.Mesh.Coupled.both_cont,
    `Manuscript.Mesh.Coupled.sampled_past,
    `Manuscript.Mesh.Coupled.split_before,
    `Manuscript.Mesh.Coupled.CoupledLaw.noise,
    `Manuscript.Mesh.Coupled.shorten_pair,
    `Manuscript.Mesh.Coupled.history_eq,
    `Manuscript.Mesh.Coupled.visible_past,
    `Manuscript.Mesh.Coupled.CoupledLaw.free,
    `Manuscript.Mesh.Coupled.CoupledLaw.common,
    `Manuscript.Mesh.Coupled.left_past,
    `Manuscript.Mesh.Coupled.right_past,
    `Manuscript.Mesh.Coupled.CoupledLaw.recover,
    `Manuscript.Mesh.Coupled.shift_cont,
    `Manuscript.Mesh.Coupled.area_from_field,
    `Manuscript.Mesh.Coupled.amount_before,
    `Manuscript.Mesh.Coupled.shift_before,
    `Manuscript.Mesh.Coupled.separated_closed,
    `Manuscript.Mesh.Coupled.separated_before,
    `Manuscript.Mesh.Coupled.change_path,
    `Manuscript.Mesh.Coupled.joint_version]
  let excluded := #[`StableHeat.Cut.Concentration.positive_duration,
    `StableHeat.Cut.Concentration.separation_by_stopping,
    `Manuscript.proposition44_by_stopping,
    `StableHeat.Cut.Concentration.short_conditional,
    `StableHeat.Cut.Concentration.conditional_chain,
    `StableHeat.Cut.Concentration.tested_by_exit,
    `StableHeat.Cut.Ranked.all_simultaneous,
    `StableHeat.Cut.Ranked.paid_mean,
    `StableHeat.Cut.Concentration.rank_invariant,
    `StableHeat.Selection.Randomized.T_preserving,
    `StableHeat.Selection.Randomized.T_involution,
    `StableHeat.Cut.Concentration.split_rankwise,
    `StableHeat.Cut.Ranked.uniform_avoidance,
    `StableHeat.Cut.Ranked.no_probability_limit,
    `StableHeat.Cut.Concentration.first_mean,
    `StableHeat.Cut.Concentration.real_second_moment,
    `StableHeat.Cut.Concentration.separation_by_sampling,
    `StableHeat.Cut.Concentration.second_moment,
    `StableHeat.Cut.Concentration.trials_by_sampling,
    `StableHeat.Cut.clip_cond,
    `StableHeat.Cut.bond_step,
    `StableHeat.Cut.short_product,
    `StableHeat.Joint.Run.twin,
    `StableHeat.Joint.Run.ordered,
    `StableHeat.Joint.Run.ordered_at,
    `StableHeat.Growth.multi_by_sampling,
    `StableHeat.Growth.grid_gain,
    `StableHeat.Growth.surge,
    `StableHeat.Cut.growth_by_sampling,
    `StableHeat.Cut.growth,
    `StableHeat.Area.separation,
    `StableHeat.Area.non_cauchy,
    `Manuscript.proposition44,
    `Manuscript.main,
    `StableHeat.Statement.main]
  let (n, ax) ← traceDependencies env #[root] false needed excluded
  unless ax == allowed.qsort Name.lt do throwError "Unexpected axioms"
  IO.println s!"Checked {root} : Manuscript.Proposition44, closure = {n}"
  IO.println s!"  Required dependencies found = {needed}"
  IO.println s!"  Excluded dependencies absent = {excluded}"


set_option maxHeartbeats 109000000 in
run_cmd do
  let env ← getEnv
  let root := `Manuscript.all_by_fixed_tests
  let some (.thmInfo decl) := env.toKernelEnv.find? root | throwError "Missing target"
  unless decl.type.isConstOf `Manuscript.Results do throwError "Target type mismatch"
  let needed := #[`Manuscript.initial_value,
    `Manuscript.main_by_fixed_tests,
    `Manuscript.lemma21,
    `Manuscript.proposition22_by_approximation,
    `Manuscript.proposition23_by_energy,
    `Manuscript.lemma24_by_comparison,
    `Manuscript.lemma25_by_gap,
    `Manuscript.lemma26_by_comparison,
    `Manuscript.proposition27_by_fixed_tests,
    `Manuscript.lemma28_by_jumps,
    `Manuscript.lemma29_by_continuation,
    `Manuscript.lemma210_by_calculus,
    `Manuscript.lemma211_by_layers,
    `Manuscript.lemma212_by_ordered_limits,
    `Manuscript.lemma213_by_fixed_tests,
    `Manuscript.proposition214_by_pairing,
    `Manuscript.proposition31_by_counts,
    `Manuscript.proposition32_by_limits,
    `Manuscript.lemma33_by_maxima,
    `Manuscript.proposition34_by_limits,
    `Manuscript.lemma35_by_conditioning,
    `Manuscript.lemma41_by_integers,
    `Manuscript.lemma42_by_stopping,
    `Manuscript.proposition43_by_stopping,
    `Manuscript.proposition44_by_joint_limit,
    `Manuscript.proposition31_with_band,
    `Manuscript.recordedBand_positive,
    `Manuscript.state_law_by_limits,
    `Manuscript.point_law_by_limits,
    `Manuscript.zero_from_conditional,
    `Manuscript.zero_conditional,
    `StableHeat.Cut.Ranked.gap_with_estimates]
  let excluded := #[`Manuscript.all_results,
    `Manuscript.all_by_tests,
    `Manuscript.all_by_area,
    `Manuscript.all_by_sampling,
    `Manuscript.all_by_ordered_limits,
    `Manuscript.all_by_conditioning,
    `Manuscript.all_by_stopping,
    `Manuscript.all_by_joint_limit,
    `Manuscript.main,
    `StableHeat.Cut.Concentration.main_by_area,
    `StableHeat.Restart.main_by_sampling,
    `Manuscript.main_by_ordered_limits,
    `Manuscript.main_by_conditioning,
    `Manuscript.main_by_stopping,
    `Manuscript.main_by_joint_limit,
    `Manuscript.proposition22,
    `Manuscript.proposition23,
    `Manuscript.lemma24,
    `Manuscript.lemma25,
    `Manuscript.lemma26,
    `Manuscript.proposition27,
    `Manuscript.lemma28,
    `Manuscript.lemma29,
    `Manuscript.lemma210,
    `Manuscript.lemma211,
    `Manuscript.lemma212,
    `Manuscript.lemma213,
    `Manuscript.proposition214,
    `Manuscript.proposition31,
    `Manuscript.proposition31_by_compactness,
    `Manuscript.proposition32,
    `Manuscript.proposition32_by_projection,
    `Manuscript.lemma33,
    `Manuscript.proposition34,
    `Manuscript.proposition34_by_maxima,
    `Manuscript.lemma35,
    `Manuscript.lemma41,
    `Manuscript.lemma41_by_stopping,
    `Manuscript.lemma42,
    `Manuscript.proposition43,
    `Manuscript.proposition44,
    `Manuscript.proposition44_by_stopping,
    `Manuscript.point_distribution,
    `StableHeat.Statement.main,
    `StableHeat.SPDE.Solution.zero_path,
    `StableHeat.Cut.Ranked.paid_mean,
    `StableHeat.Cut.Ranked.no_probability_limit,
    `StableHeat.Cut.Concentration.separation_by_stopping]
  let (n, ax) ← traceDependencies env #[root] false needed excluded
  unless ax == allowed.qsort Name.lt do throwError "Unexpected axioms"
  IO.println s!"Checked {root} : Manuscript.Results, closure = {n}"
  IO.println s!"  Required dependencies found = {needed}"
  IO.println s!"  Excluded dependencies absent = {excluded}"


set_option maxHeartbeats 135000000 in
run_cmd do
  let env ← getEnv
  let root := `Manuscript.full_check
  let some (.thmInfo decl) := env.toKernelEnv.find? root | throwError "Missing target"
  unless decl.type.isConstOf `Manuscript.UniformCheck do throwError "Target type mismatch"
  let needed := #[`Manuscript.initial_value,
    `Manuscript.main_by_fixed_tests,
    `Manuscript.lemma21,
    `Manuscript.proposition22_by_approximation,
    `Manuscript.proposition23_by_energy,
    `Manuscript.lemma24_by_comparison,
    `Manuscript.lemma25_by_gap,
    `Manuscript.lemma26_by_comparison,
    `Manuscript.proposition27_by_fixed_tests,
    `Manuscript.lemma28_by_jumps,
    `Manuscript.lemma29_by_continuation,
    `Manuscript.lemma210_by_calculus,
    `Manuscript.lemma211_by_layers,
    `Manuscript.lemma212_by_ordered_limits,
    `Manuscript.lemma213_by_fixed_tests,
    `Manuscript.proposition214_by_pairing,
    `Manuscript.proposition31_by_counts,
    `Manuscript.proposition32_by_limits,
    `Manuscript.lemma33_by_maxima,
    `Manuscript.proposition34_by_limits,
    `Manuscript.lemma35_by_conditioning,
    `Manuscript.lemma41_by_integers,
    `Manuscript.lemma42_by_stopping,
    `Manuscript.proposition43_by_stopping,
    `Manuscript.proposition44_by_joint_limit,
    `Manuscript.all_by_fixed_tests,
    `Manuscript.verified_by_fixed_tests,
    `Manuscript.refutation,
    `Manuscript.Replacement.identity,
    `Manuscript.Replacement.corrected,
    `Manuscript.Replacement.counterexample,
    `Manuscript.Replacement.fixed_test,
    `Manuscript.Replacement.explicit_gap,
    `Manuscript.Replacement.simultaneous_failure,
    `Manuscript.Replacement.every_sequence_fails,
    `Manuscript.Replacement.no_sequence,
    `Manuscript.Replacement.fixed_window,
    `Manuscript.Replacement.point_window,
    `Manuscript.Replacement.printed_point,
    `Manuscript.Replacement.profile_facts,
    `Manuscript.Replacement.regularizes,
    `Manuscript.Replacement.pair_iff,
    `Manuscript.Mesh.bare_variance,
    `Manuscript.Mesh.variance_drop,
    `Manuscript.Mesh.future_mark,
    `Manuscript.Mesh.window_transfer,
    `Manuscript.Mesh.window_excess,
    `Manuscript.Mesh.window_lower,
    `Manuscript.Mesh.compact_pair_gap,
    `Manuscript.Mesh.pair_gap,
    `Manuscript.Mesh.price_bound,
    `Manuscript.Mesh.price_sharpen,
    `Manuscript.Mesh.pay_exception,
    `Manuscript.Mesh.downside_risk,
    `Manuscript.Mesh.stopped_estimates,
    `Manuscript.Mesh.stopped_rise_bound,
    `Manuscript.Mesh.early_variance,
    `Manuscript.Mesh.early_absolute,
    `Manuscript.Mesh.retained_absolute,
    `Manuscript.Mesh.absolute_interaction,
    `Manuscript.Mesh.window_two_squares,
    `Manuscript.Mesh.window_lp,
    `Manuscript.Mesh.point_covers,
    `Manuscript.Mesh.point_heat_tail,
    `Manuscript.Mesh.point_tail_small,
    `Manuscript.Mesh.point_fourth_budget,
    `Manuscript.Mesh.unit_remainder_budget,
    `Manuscript.Mesh.small_scale,
    `Manuscript.Mesh.eventually_short_window,
    `Manuscript.Mesh.eventually_small_scale,
    `Manuscript.Mesh.uniform_window_error,
    `Manuscript.Mesh.eventually_covers_both,
    `Manuscript.Mesh.half_error_one,
    `Manuscript.Mesh.half_power,
    `Manuscript.Mesh.bare_project,
    `Manuscript.Mesh.bare_second,
    `Manuscript.Mesh.against_past,
    `Manuscript.Mesh.event_isometry,
    `Manuscript.Mesh.balance_project,
    `Manuscript.Mesh.bare_jump_bound,
    `Manuscript.zero_by_conditioning,
    `Manuscript.proposition31_with_band,
    `Manuscript.recordedBand_positive,
    `Manuscript.point_law_by_limits,
    `StableHeat.Cut.Ranked.estimates_at_scale,
    `StableHeat.Cut.Ranked.gap_with_estimates,
    `StableHeat.Cut.Concentration.pure_jump_noise]
  let excluded := #[`Manuscript.uniform_check,
    `Manuscript.check_manuscript,
    `Manuscript.verified,
    `Manuscript.all_results,
    `Manuscript.all_by_tests,
    `Manuscript.all_by_area,
    `Manuscript.all_by_sampling,
    `Manuscript.all_by_ordered_limits,
    `Manuscript.all_by_conditioning,
    `Manuscript.all_by_stopping,
    `Manuscript.all_by_joint_limit,
    `Manuscript.main,
    `StableHeat.Cut.Concentration.main_by_area,
    `StableHeat.Restart.main_by_sampling,
    `Manuscript.main_by_ordered_limits,
    `Manuscript.main_by_conditioning,
    `Manuscript.main_by_stopping,
    `Manuscript.main_by_joint_limit,
    `Manuscript.proposition22,
    `Manuscript.proposition23,
    `Manuscript.lemma24,
    `Manuscript.lemma25,
    `Manuscript.lemma26,
    `Manuscript.proposition27,
    `Manuscript.lemma28,
    `Manuscript.lemma29,
    `Manuscript.lemma210,
    `Manuscript.lemma211,
    `Manuscript.lemma212,
    `Manuscript.lemma213,
    `Manuscript.proposition214,
    `Manuscript.proposition31,
    `Manuscript.proposition31_by_compactness,
    `Manuscript.proposition32,
    `Manuscript.proposition32_by_projection,
    `Manuscript.lemma33,
    `Manuscript.proposition34,
    `Manuscript.proposition34_by_maxima,
    `Manuscript.lemma35,
    `Manuscript.lemma41,
    `Manuscript.lemma41_by_stopping,
    `Manuscript.lemma42,
    `Manuscript.proposition43,
    `Manuscript.proposition44,
    `Manuscript.proposition44_by_stopping,
    `Manuscript.point_distribution,
    `StableHeat.Statement.main,
    `StableHeat.SPDE.Solution.zero_path,
    `StableHeat.Cut.Ranked.paid_mean,
    `StableHeat.Cut.Ranked.no_probability_limit,
    `StableHeat.Cut.Concentration.separation_by_stopping]
  let (n, ax) ← traceDependencies env #[root] false needed excluded
  unless ax == allowed.qsort Name.lt do throwError "Unexpected axioms"
  IO.println s!"Checked {root} : Manuscript.UniformCheck, closure = {n}"
  IO.println s!"  Required dependencies found = {needed}"
  IO.println s!"  Excluded dependencies absent = {excluded}"


set_option maxHeartbeats 51000000 in
run_cmd do
  let env ← getEnv
  let root := `Manuscript.zero_by_conditional_mean
  let some (.thmInfo _) := env.toKernelEnv.find? root | throwError "Missing target"
  let needed := #[`Manuscript.zero_from_conditional_mean,
    `Manuscript.zero_by_mean,
    `Manuscript.zero_conditional,
    `Manuscript.proposition22_by_approximation,
    `Manuscript.Details.conditional_mean_first,
    `Manuscript.initial,
    `StableHeat.SPDE.of_fixed_times,
    `StableHeat.SPDE.zero_solves]
  let excluded := #[`Manuscript.zero_by_conditioning,
    `Manuscript.zero_from_conditional,
    `Manuscript.zero_by_transform,
    `StableHeat.SPDE.Solution.zero_fixed,
    `StableHeat.SPDE.Solution.zero_path,
    `Manuscript.main,
    `Manuscript.proposition22]
  let (n, ax) ← traceDependencies env #[root] false needed excluded
  unless ax == allowed.qsort Name.lt do throwError "Unexpected axioms"
  IO.println s!"Checked {root} : theorem, closure = {n}"
  IO.println s!"  Required dependencies found = {needed}"
  IO.println s!"  Excluded dependencies absent = {excluded}"


set_option maxHeartbeats 59000000 in
run_cmd do
  let env ← getEnv
  let root := `Manuscript.Replacement.varying_spaces
  let some (.thmInfo decl) := env.toKernelEnv.find? root | throwError "Missing target"
  unless decl.type.isConstOf `Manuscript.Replacement.VaryingSpaces do throwError "Target type mismatch"
  let needed := #[`Manuscript.Replacement.every_equation,
    `Manuscript.Replacement.upper_of_equation,
    `Manuscript.Replacement.any_pair_iff,
    `Manuscript.Replacement.real_equation,
    `StableHeat.Truncated.Weak.reading,
    `StableHeat.Truncated.Weak.power,
    `StableHeat.Truncated.Weak.mass_bound,
    `StableHeat.Truncated.Weak.stopped_mass,
    `StableHeat.Truncated.Weak.stopped,
    `StableHeat.Truncated.Tested.stopped,
    `StableHeat.Truncated.Controlled.integrable,
    `StableHeat.Truncated.Controlled.stop,
    `StableHeat.Truncated.Controlled.segment,
    `StableHeat.Truncated.controlled,
    `StableHeat.Truncated.Tested.grid,
    `StableHeat.Truncated.Tested.step,
    `StableHeat.Truncated.rounded_limit,
    `StableHeat.Truncated.rounded_le,
    `StableHeat.Truncated.held_known,
    `StableHeat.Paper.Process.localization,
    `StableHeat.Paper.Process.stopped_integrable,
    `Manuscript.Mesh.first_replacement,
    `Manuscript.Mesh.missing_energy,
    `Manuscript.Mesh.bounded_square_maximal,
    `Manuscript.Mesh.doob_square,
    `Manuscript.Mesh.two_processes]
  let excluded := #[`Manuscript.build,
    `Manuscript.Replacement.upper,
    `Manuscript.Replacement.corrected,
    `Manuscript.Mesh.sample_cutoff_bound,
    `Manuscript.Mesh.sample_mass,
    `Manuscript.Mesh.reading_sample,
    `StableHeat.Statement.cutoff_equation,
    `StableHeat.Cut.mass_mean,
    `Manuscript.proposition31,
    `Manuscript.Replacement.counterexample,
    `Manuscript.Replacement.fixed_test,
    `Manuscript.Replacement.explicit_gap,
    `Manuscript.Replacement.simultaneous_failure,
    `Manuscript.main,
    `Manuscript.full_check]
  let (n, ax) ← traceDependencies env #[root] false needed excluded
  unless ax == allowed.qsort Name.lt do throwError "Unexpected axioms"
  IO.println s!"Checked {root} : Manuscript.Replacement.VaryingSpaces, closure = {n}"
  IO.println s!"  Required dependencies found = {needed}"
  IO.println s!"  Excluded dependencies absent = {excluded}"


set_option maxHeartbeats 59000000 in
run_cmd do
  let env ← getEnv
  let root := `Manuscript.Replacement.factor_four
  let some (.thmInfo _) := env.toKernelEnv.find? root | throwError "Missing target"
  let needed := #[`Manuscript.Replacement.every_equation,
    `Manuscript.Replacement.upper_of_equation,
    `Manuscript.Replacement.any_pair_iff,
    `Manuscript.Replacement.real_equation,
    `StableHeat.Truncated.Weak.reading,
    `StableHeat.Truncated.Weak.power,
    `StableHeat.Truncated.Weak.mass_bound,
    `StableHeat.Truncated.Weak.stopped_mass,
    `StableHeat.Truncated.Weak.stopped,
    `StableHeat.Truncated.Tested.stopped,
    `StableHeat.Truncated.Controlled.integrable,
    `StableHeat.Truncated.Controlled.stop,
    `StableHeat.Truncated.Controlled.segment,
    `StableHeat.Truncated.controlled,
    `StableHeat.Truncated.Tested.grid,
    `StableHeat.Truncated.Tested.step,
    `StableHeat.Truncated.rounded_limit,
    `StableHeat.Truncated.rounded_le,
    `StableHeat.Truncated.held_known,
    `StableHeat.Paper.Process.localization,
    `StableHeat.Paper.Process.stopped_integrable,
    `Manuscript.Mesh.first_replacement,
    `Manuscript.Mesh.missing_energy,
    `Manuscript.Mesh.bounded_square_maximal,
    `Manuscript.Mesh.doob_square,
    `Manuscript.Mesh.two_processes]
  let excluded := #[`Manuscript.build,
    `Manuscript.Replacement.upper,
    `Manuscript.Replacement.corrected,
    `Manuscript.Mesh.sample_cutoff_bound,
    `Manuscript.Mesh.sample_mass,
    `Manuscript.Mesh.reading_sample,
    `StableHeat.Statement.cutoff_equation,
    `StableHeat.Cut.mass_mean,
    `Manuscript.proposition31,
    `Manuscript.Replacement.counterexample,
    `Manuscript.Replacement.fixed_test,
    `Manuscript.Replacement.explicit_gap,
    `Manuscript.Replacement.simultaneous_failure,
    `Manuscript.main,
    `Manuscript.full_check]
  let (n, ax) ← traceDependencies env #[root] false needed excluded
  unless ax == allowed.qsort Name.lt do throwError "Unexpected axioms"
  IO.println s!"Checked {root} : theorem, closure = {n}"
  IO.println s!"  Required dependencies found = {needed}"
  IO.println s!"  Excluded dependencies absent = {excluded}"


set_option maxHeartbeats 125000000 in
run_cmd do
  let env ← getEnv
  let root := `Manuscript.checked
  let some (.thmInfo decl) := env.toKernelEnv.find? root | throwError "Missing target"
  unless decl.type.isConstOf `Manuscript.Checked do throwError "Target type mismatch"
  let needed := #[`Manuscript.full_check,
    `Manuscript.verified_by_fixed_tests,
    `Manuscript.all_by_fixed_tests,
    `Manuscript.main_by_fixed_tests,
    `Manuscript.Replacement.factor_one_iff,
    `Manuscript.Replacement.not_one,
    `Manuscript.Replacement.necessary_factor,
    `Manuscript.Replacement.factor_four,
    `Manuscript.Replacement.every_equation,
    `Manuscript.Replacement.varying_spaces,
    `Manuscript.Replacement.every_sequence_fails,
    `Manuscript.Replacement.no_sequence,
    `Manuscript.Replacement.simultaneous_failure,
    `Manuscript.Replacement.explicit_gap,
    `Manuscript.Replacement.fixed_test,
    `Manuscript.Replacement.corrected,
    `Manuscript.Replacement.counterexample,
    `Manuscript.Replacement.identity,
    `Manuscript.refutation,
    `Manuscript.Replacement.upper_of_equation,
    `Manuscript.Replacement.any_pair_iff,
    `Manuscript.Replacement.real_equation,
    `StableHeat.Truncated.Weak.reading,
    `StableHeat.Truncated.Weak.power,
    `StableHeat.Truncated.Weak.mass_bound,
    `StableHeat.Truncated.Weak.stopped_mass,
    `StableHeat.Truncated.Weak.stopped,
    `StableHeat.Truncated.Tested.stopped,
    `StableHeat.Truncated.Controlled.integrable,
    `StableHeat.Truncated.Controlled.stop,
    `StableHeat.Truncated.Controlled.segment,
    `StableHeat.Truncated.controlled,
    `StableHeat.Truncated.Tested.grid,
    `StableHeat.Truncated.Tested.step,
    `StableHeat.Truncated.rounded_limit,
    `StableHeat.Truncated.rounded_le,
    `StableHeat.Truncated.held_known,
    `StableHeat.Paper.Process.localization,
    `StableHeat.Paper.Process.stopped_integrable,
    `Manuscript.Mesh.first_replacement,
    `Manuscript.Mesh.missing_energy,
    `Manuscript.Mesh.bounded_square_maximal,
    `Manuscript.Mesh.doob_square,
    `Manuscript.Mesh.two_processes]
  let excluded := #[`Manuscript.check_manuscript,
    `Manuscript.verified,
    `Manuscript.uniform_check,
    `Manuscript.main,
    `StableHeat.Cut.Concentration.main_by_area,
    `StableHeat.Restart.main_by_sampling,
    `Manuscript.main_by_ordered_limits,
    `Manuscript.main_by_conditioning,
    `Manuscript.main_by_stopping,
    `Manuscript.main_by_joint_limit]
  let (n, ax) ← traceDependencies env #[root] false needed excluded
  unless ax == allowed.qsort Name.lt do throwError "Unexpected axioms"
  IO.println s!"Checked {root} : Manuscript.Checked, closure = {n}"
  IO.println s!"  Required dependencies found = {needed}"
  IO.println s!"  Excluded dependencies absent = {excluded}"
  IO.println "EIGHTH MAIN AND NUMBERED ROUTE PASSED"
  IO.println "FIXED TEST AND ARBITRARY SEQUENCES PASSED"
  IO.println "CORRECTION UNDER IDENTICAL HYPOTHESES PASSED"

/-- Export a project-only view of edges in checked types and values.
The earlier traversals include external library declarations as well. -/
def writeGraph (env : Lean.Environment) (out : IO.FS.Handle) : IO Unit := do
  let mut names : Std.HashSet Name := {}
  let mut modules := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`StableHeat).isPrefixOf mod || (`checks).isPrefixOf mod then
      modules := modules + 1
      for ci in data.constants do
        names := names.insert ci.name
  let kernel := env.toKernelEnv
  let mut lines := 0
  let mut edges := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`StableHeat).isPrefixOf mod || (`checks).isPrefixOf mod do
      continue
    out.putStrLn s!"M\t{mod}"
    for row in data.constants do
      let some ci := kernel.find? row.name
        | throw (IO.userError s!"Missing kernel declaration {row.name}")
      unless row.type == ci.type && row.levelParams == ci.levelParams do
        throw (IO.userError s!"Module type disagrees with kernel type at {row.name}")
      let kind := match ci with
        | .thmInfo _ => "theorem"
        | .defnInfo _ => if ci.isPartial then "companion" else "definition"
        | .inductInfo _ => "inductive"
        | .ctorInfo _ => "constructor"
        | .recInfo _ => "recursor"
        | .opaqueInfo _ => "opaque"
        | .quotInfo _ => "quotient"
        | .axiomInfo _ => "axiom"
      let ds := (ci.getUsedConstantsAsSet.toArray.filter (fun n => names.contains n)).qsort Name.lt
      let line := String.intercalate "\t" (kind :: (ci.name :: ds.toList).map Name.toString)
      out.putStrLn line
      edges := edges + ds.size
      lines := lines + 1
  IO.println s!"Project graph modules = {modules}, rows = {lines}, names = {names.size}, edges = {edges}"

set_option maxHeartbeats 200000000 in
run_cmd do
  let env ← getEnv
  IO.FS.createDirAll ".lake/verification"
  IO.FS.withFile ".lake/verification/dependencies.tsv" .write (writeGraph env)
  IO.println "KERNEL DEPENDENCY GRAPH EXPORTED"

end Audit
