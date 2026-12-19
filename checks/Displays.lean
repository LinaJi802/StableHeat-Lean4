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

/-! Unnumbered displays in source order. U identifiers are local to this index. -/

-- U1 [88-91] 定义
-- 正时间和正标记以外的强度延拓为零。常数按原稿的 Gamma 函数表达式给出，另证两条归一化积分。
#check Manuscript.intensity
#check StableHeat.nu
#check StableHeat.Levy.normalization

-- U2 [118-122] 直证
-- 以非负扩展实数积分表示。路径质量在紧时间区间有界。同一个满测集适用于所有时间上界和全部有界连续测试函数。
#check Manuscript.finite_maximum
#check Manuscript.local_budget

-- U3 [185-187] 直证
-- 两个过程共享空间、滤过、初值和噪声。时间积分使用原概率测度，区间为闭区间 [1,3]。
#check Manuscript.Separated
#check Manuscript.Theorem12
#check Manuscript.main
#check Manuscript.proposition44

-- U4 [275-278] 直证
-- 在任一远离零时刻的紧矩形上，对几乎处处的时空点给出一致双边界。下界仅使用较窄的密度带。另有对应的实际跳跃质量估计。
#check StableHeat.Mix.small_values
#check StableHeat.Mix.small_moment
#check StableHeat.Mix.moment_power
#check StableHeat.Statement.small_jump_mass

-- U5 [302-304] 直证
-- 取 δ 等于 H 的 γ 次幂，在 H 严格为正的条件下合并实数幂。
#check Manuscript.Details.smoothing_exponent
#check StableHeat.scaling_identities

-- U6 [330-334] 直证
-- 显式相乘标记和小密度带来的幂次，验证质量尺度。
#check Manuscript.Details.jump_exponent

-- U7 [340-342] 直证
-- 在谱值为任意实数的条件下计算区间宽度，证明存在严格内点等价于谱值小于 1。
#check Manuscript.Details.packing_exponent
#check StableHeat.packing_iff

-- U8 [382-386] 定义
-- 使用可预测被积函数与标记大小的乘积。补偿积分按每个终点定义，时间过程取右连续有左极限的版本。
#check StableHeat.Statement.linear
#check StableHeat.Statement.CompensatedOn
#check StableHeat.Statement.B_T
#check StableHeat.Statement.weakLp

-- U9 [404-406] 定义
-- 有限非负测度的热演化作为初始项。先写出温和方程，再证明各项有限和解的存在唯一性。
#check Manuscript.heatMeasure
#check Manuscript.Mild
#check Manuscript.FiniteTerms
#check Manuscript.Lemma21
#check Manuscript.lemma21

-- U10 [410-413] 直证
-- 有限测度初值满足半群恒等式、两侧比较及次可加性。
#check Manuscript.Lemma21
#check Manuscript.lemma21
#check StableHeat.Statement.comparison

-- U11 [438-440] 直证
-- 初始上界取任意正数。正的上确界可以直接代入，零初值使用比较不等式。
#check StableHeat.Heat.constantV
#check StableHeat.Heat.Data.constant_bound
#check StableHeat.Statement.comparison

-- U12 [480-484] 直证
-- 代入非负测试值与密度的乘积，包含零测试值和零密度。
#check StableHeat.Levy.cancels
#check StableHeat.Levy.normalization

-- U13 [499-503] 定义
-- 写出一维 Ornstein–Uhlenbeck 生成元和带势项的微分表达式。变分值使用标准高斯测度。
#check Manuscript.Details.generator
#check Manuscript.Details.killed
#check StableHeat.W
#check Manuscript.energies

-- U14 [508-511] 直证
-- 对第一个测试函数要求紧支撑，第二个只要求光滑。用高斯分部积分证明系数 1/2 以及负号。
#check Manuscript.Details.pairing
#check StableHeat.Heat.stein

-- U15 [557-561] 直证
-- 先以无符号积分和热半群保持质量的性质控制空间误差，再算出高斯核的 α 次幂积分。最后的正常数只依赖 α，界对所有 η > 0 一致。
#check Manuscript.Details.heat_mass
#check Manuscript.Details.loss_le
#check Manuscript.Details.kernel_norm
#check Manuscript.Details.heatIntegral
#check Manuscript.Details.lossConstant
#check Manuscript.Details.heat_integral
#check Manuscript.Details.point_loss

-- U16 [578-581] 直证
-- 把时间导数与二阶空间导数直接代入。归一化后得到原式。还证明当 0 < d < 1/2 时存在统一阈值，使残差非负，且能在全部充分小的时刻支配点源线性热流。
#check Manuscript.Details.parabolic
#check Manuscript.Details.upperTrial_formula
#check Manuscript.Details.gaussian_residual
#check Manuscript.Details.upper_residual
#check Manuscript.Details.point_supersolution

-- U17 [585-588] 直证
-- 从给定的幂次关系定义振幅，证明它为正、不超过 λ，且满足紧接此式的一阶微分方程。
#check Manuscript.Details.lowerBracket
#check Manuscript.Details.lowerAmplitude
#check Manuscript.Details.lower_identity
#check Manuscript.Details.lower_positive
#check Manuscript.Details.lower_le
#check Manuscript.Details.amplitude_derivative

-- U18 [590-593] 直证
-- 先对一般的时间振幅证明热核乘积法则。再代入特定振幅，得到等式与非正号两个结论。
#check Manuscript.Details.product_residual
#check Manuscript.Details.point_subsolution

-- U19 [602-604] 直证
-- 先由剖面常微分方程验证导数恒等式，再代入真实的点源极限。
#check Manuscript.Details.profile_derivative
#check Manuscript.Details.limit_derivative
#check StableHeat.F_eq
#check StableHeat.Gap.fast_D

-- U20 [624-626] 直证
-- 高斯变分值严格位于 γ 和 p 之间。主库也给出对应的奇特征函数及其方程。
#check StableHeat.Lambda_bounds
#check StableHeat.Gap.odd_stationary
#check Manuscript.Proposition23
#check Manuscript.proposition23

-- U21 [633-635] 直证
-- 利用温和方程重启，证明空间导数关于时间、空间联合连续。从实际点源解出发沿伸缩曲线求导，验证对数时间方程。
#check Manuscript.Details.gradient_mild
#check Manuscript.Details.curve_rule
#check Manuscript.Details.stepU
#check Manuscript.Details.step_rep
#check Manuscript.Details.step_dx
#check Manuscript.Details.step_dxx
#check Manuscript.Details.step_pow
#check Manuscript.Details.step_evolution
#check Manuscript.Projection.strong_evolution

-- U22 [639-643] 直证
-- 差商用幂函数导数沿线段的积分表示。对角线处误差为零。直接证明幂误差上界，系数为 1。对高斯权重相乘后的亏量使用带势生成元得到演化方程。
#check Manuscript.Details.deficit
#check Manuscript.Details.remainder
#check Manuscript.Details.remainder_formula
#check Manuscript.Details.chord_error
#check Manuscript.Details.remainder_estimate
#check Manuscript.Details.deficit_time
#check Manuscript.Details.conjugate
#check Manuscript.Details.conjugate_killed
#check Manuscript.Details.transformed_equation
#check Manuscript.Projection.operator_equation
#check Manuscript.Projection.variation_of_constants

-- U23 [655-659] 直证
-- 从强度导数建立高斯空间中的强导数。用算子核和对称性验证算子定义域与方程，投影到任意特征向量给出常数变易公式。紧集上用迪尼定理，外部用统一高斯上界。谱下界和积分因子推出能量估计，再以常函数为测试取得一范数的半速率。
#check Manuscript.Details.deficit_decay
#check Manuscript.Details.weight_square
#check Manuscript.Details.weighted_square
#check Manuscript.Details.squareNorm
#check Manuscript.Details.error_measurable
#check Manuscript.Details.error_integrable
#check Manuscript.Details.norm_decay
#check Manuscript.Details.gronwall_bounds
#check Manuscript.Projection.max_limit
#check Manuscript.Projection.spectral_dissipation
#check Manuscript.Projection.energy_from_zero
#check Manuscript.Projection.first_integral
#check Manuscript.Projection.half_rate
#check Manuscript.Projection.L1_half_rate
#check Manuscript.Projection.two_rates

-- U24 [667-670] 直证
-- 先放弃杀灭项，对有限强度解用正部比较并取极限。将一步传播和一范数半速率合并，推出余项上确界的可积指数界。第二次应用能量估计恢复完整速率。
#check Manuscript.Details.deficit_l1
#check Manuscript.Details.advance_profile
#check Manuscript.Details.heat_to_l1
#check Manuscript.Details.one_unit_bound
#check Manuscript.Details.uniform_error
#check Manuscript.Details.one_unit_error
#check Manuscript.Projection.explicit_kernel
#check Manuscript.Projection.unit_decay
#check Manuscript.Projection.unit_error
#check Manuscript.Projection.integrable_error
#check Manuscript.Projection.full_rate

-- U25 [678-681] 直证
-- 任意长度为正的时间段上用自由热核支配。核的平方恰化为半方差热核的倍数，再利用高斯卷积和柯西–施瓦茨不等式得到精确指数。选取末段长度并分别处理早晚两段，换回初始强度。另以依赖审计排除原有衰减估计。
#check StableHeat.point_deficit
#check Manuscript.Details.deficit_decay
#check Manuscript.Details.fixed_lag
#check Manuscript.Projection.weighted_CS
#check Manuscript.Projection.kernel_norm
#check Manuscript.Projection.final_interval
#check Manuscript.Projection.lag_decay
#check Manuscript.Projection.choose_lag
#check Manuscript.Projection.point_gap

-- U26 [690-692] 直证
-- 同时对两个可能不同的剖面使用方程，得到交叉导数恒等式。
#check Manuscript.Details.crossed

-- U27 [702-706] 定义
-- 非线性算子用实际一、二阶导数定义。对每个剖面的势函数，直接验证归一化表达式和方程右端为零。
#check Manuscript.Details.profileOperator
#check Manuscript.Details.potential_derivative
#check Manuscript.Details.potential_second
#check Manuscript.Details.normalized_operator
#check Manuscript.Details.stationary_operator

-- U28 [709-714] 直证
-- 先对任意在该点严格为正的函数验证两个算子之差及其符号，再取第二个参数的势函数。
#check Manuscript.Details.operator_delta
#check Manuscript.Details.operator_positive

-- U29 [719-723] 直证
-- 由对数比值取得最大值推出一阶相等和二阶不等式。在同一点分别得到严格正的下界和非正的条件上界，推出势函数的严格比较。
#check Manuscript.Details.log_maximum
#check Manuscript.Details.log_contact
#check Manuscript.Details.operator_at_max
#check Manuscript.Details.compare_potentials

-- U30 [737-740] 假设
-- 引理 2.4 对经典次解的微分假设，要求 t 严格大于 t₀。独立陈述用实际偏导数的极限定义表述，另有差商满足该假设的证明。
#check Manuscript.Lemma24
#check Manuscript.lemma24
#check StableHeat.Smoothing.quotient_killed

-- U31 [757-760] 直证
-- 准确计算以同一初值构造的等式解的共轭生成元。修正项上确界在对数时间上可测，满足指数上界且可积。
#check Manuscript.Details.perturbation
#check Manuscript.Details.linear_error
#check Manuscript.Details.linear_error_original
#check Manuscript.Details.error_majorant
#check Manuscript.LinearEstimate.Setup.evolve
#check Manuscript.LinearEstimate.Evolution.classical
#check Manuscript.LinearEstimate.Evolution.generator
#check Manuscript.LinearEstimate.Setup.log_shift
#check Manuscript.LinearEstimate.correction
#check Manuscript.LinearEstimate.maximum
#check Manuscript.LinearEstimate.uniform_correction
#check Manuscript.LinearEstimate.Setup.integrable

-- U32 [765-768] 直证
-- 对共轭解证明高斯范数衰减。对数时间的最后一个单位用热核平滑，短时用最大值原理。还原原变量后用实数幂与对数恒等式得到两种表达。
#check Manuscript.Lemma24
#check Manuscript.lemma24
#check Manuscript.Details.undo_log
#check Manuscript.LinearEstimate.Perturbed.gaussian_decay
#check Manuscript.LinearEstimate.Subheat.final_smoothing
#check Manuscript.LinearEstimate.Subheat.close_late
#check Manuscript.LinearEstimate.Subheat.early
#check Manuscript.LinearEstimate.Comparison.bound
#check Manuscript.LinearEstimate.transported
#check Manuscript.lemma24_by_comparison
#check Manuscript.lemma24_by_energy

-- U33 [799-802] 直证
-- 对同一初值的任意温和解代表和所有正时刻，证明实数参数趋向正无穷时的极限。
#check StableHeat.Statement.profile_limit
#check Manuscript.Details.source_tends

-- U34 [804-808] 直证
-- 用常数 1 控制被积函数，直接取实数拉普拉斯参数的极限，再与零密度事件概率、无限点源变换相联系。
#check Manuscript.Details.atom_limit
#check StableHeat.SPDE.Solution.density_atom
#check StableHeat.Statement.density_atom
#check Manuscript.Details.top_data
#check Manuscript.Details.laplace_tends

-- U35 [811-820] 直证
-- 核对事件 (0,b]、系数 exp(−1)、去掉零点质量后的两条等式及总质量乘上空间上确界的上界。
#check Manuscript.Details.low_chain
#check Manuscript.Details.gap_dominates
#check StableHeat.SPDE.Solution.positive_laplace
#check Manuscript.Details.laplace_above_zero
#check Manuscript.lemma25_by_gap

-- U36 [822-827] 直证
-- 以差的绝对值上确界写出两条估计。条件 s ≥ τ 已足够，不必指定上时间截点。
#check Manuscript.Details.gapNorm
#check Manuscript.Details.gap_scale
#check Manuscript.Projection.point_gap
#check Manuscript.lemma25_by_gap

-- U37 [867-869] 直证
-- 次可加性给出含 ε⁻¹V(εg) 的全部中间比较，卷积及核的偶性还原最终热核。
#check Manuscript.Details.quotient_split
#check Manuscript.Details.quotient_heat
#check StableHeat.Heat.P_K
#check StableHeat.Heat.subadd

-- U38 [871-876] 直证
-- 逐点证明幂函数切线界和代入 Z 后的精确等式，无需严格正的基点。
#check Manuscript.Details.quotient_tangent
#check StableHeat.Heat.slope_convex

-- U39 [895-900] 直证
-- 给出 P 和 V 在 y−· 反射下的相容性与有序初值的比较，逐项核对点源解在 η 处重启的等式。
#check Manuscript.Details.reflect_heat
#check Manuscript.Details.reflect_solution
#check Manuscript.Details.reflected_flow
#check Manuscript.Details.point_chain
#check StableHeat.Heat.point_flow
#check StableHeat.Statement.pointV_even

-- U40 [902-905] 直证
-- 用一阶时间导数及二阶空间导数证明每个正时间的不等式，空间参数为 y−z。另证任意正起点后条带有界。
#check Manuscript.Details.quotient_derivative
#check StableHeat.Smoothing.quotient_killed
#check StableHeat.Smoothing.quotient_classical

-- U41 [913-922] 直证
-- 逐项核对 t₀ 的幂次、两个尺度的比例、高斯归一化、中间两项及 3/10 的衰减系数。
#check Manuscript.Details.radiusTime
#check Manuscript.Details.radius_power
#check Manuscript.Details.scale_time
#check Manuscript.Details.curved
#check Manuscript.Details.curve_bound
#check Manuscript.Details.normalizer
#check Manuscript.Details.curve_decay
#check Manuscript.Details.joint_initial

-- U42 [926-929] 直证
-- 采用 c′=10/3 并取显式常数。用平移后的经典次解得到 bH^ρ，再换成 b^(1+q)。
#check Manuscript.Details.envelopeConst
#check Manuscript.Details.joint_initial
#check Manuscript.Details.linear_at
#check Manuscript.Details.joint_propagate
#check Manuscript.Details.power_width
#check Manuscript.Details.late_joint
#check Manuscript.Details.transported_at
#check Manuscript.Details.average_from_quotient
#check Manuscript.Details.joint_positive
#check Manuscript.lemma26_by_comparison

-- U43 [967-971] 直证
-- 保留精确常数和左开右闭指示函数。区间外由 λ≤1/b 给出非负性。
#check Manuscript.Details.window_indicator
#check StableHeat.SPDE.window_lower
#check StableHeat.SPDE.coeff_le

-- U44 [988-992] 直证
-- 差函数在非负时间的两侧界，以及正时间的实际偏导数不等式，对任意中心 x 均成立。
#check Manuscript.Details.diff
#check Manuscript.Details.diff_bounds
#check Manuscript.Details.classical_delta
#check Manuscript.Details.delta_derivative
#check StableHeat.SPDE.delta_killing

-- U45 [1003-1006] 直证
-- 取 t₀=8hL₀，σ²=t₀−h+2hL₀。另得 H≤9hL₀，用于消去 H。
#check Manuscript.Details.waitTime
#check Manuscript.Details.variance
#check Manuscript.Details.interval_geometry
#check StableHeat.SPDE.width_ge

-- U46 [1009-1018] 直证
-- 从差函数的重启估计开始，逐项核对 √(4πhL₀)、高斯卷积、方差比及 2/5 指数，末项取常数 heatCap·9^p。
#check Manuscript.Details.variance_sqrt
#check Manuscript.Details.gaussian_identity
#check Manuscript.Details.envelope_two_fifths
#check Manuscript.Details.window_power
#check Manuscript.Details.window_transport
#check Manuscript.Details.window_initial

-- U47 [1022-1027] 直证
-- 对 c′=5/2 应用引理 2.4，使用真正的空间上确界，保留每一步概率估计及 p+ρ=Λ+1/2。覆盖 s=t₀。
#check Manuscript.Details.windowNorm
#check Manuscript.Details.diff_bounded
#check Manuscript.Details.window_propagate
#check Manuscript.Details.window_cost
#check Manuscript.Details.window_late
#check Manuscript.Details.width_power_eq
#check Manuscript.Details.late_probability
#check StableHeat.SPDE.Solution.window_chain
#check Manuscript.Details.transported_at
#check Manuscript.Details.window_uniform

-- U48 [1029-1032] 直证
-- 在 τ≤s≤8hL₀ 时逐步证明，最后常数可取 (8/τ)^ρ。
#check Manuscript.Details.window_early
#check Manuscript.Details.early_probability
#check StableHeat.SPDE.Solution.very_small
#check Manuscript.Details.window_uniform
#check Manuscript.lemma26_by_comparison

-- U49 [1047-1050] 定义
-- 给出 ψ 与乘积测度，证明与原文依次取空间、时间、期望的顺序等价。非负与实值可积两种情形分开，时间端点相差零测集。
#check StableHeat.SPDE.ψ
#check StableHeat.SPDE.spatialWeight
#check Manuscript.weightMeasure
#check Manuscript.averageMeasure
#check Manuscript.Details.positive_order
#check Manuscript.Details.signed_order
#check Manuscript.Details.bracket_endpoints

-- U50 [1052-1055] 定义
-- 两分量共用同一时空点、尺度和幂次。证明 −γ=1/2−1/(α−1) 后与原式一致。
#check Manuscript.zoom
#check Manuscript.Details.zoom_pair
#check StableHeat.Geometric.profile

-- U51 [1057-1060] 定义
-- 显式证明交换积分内两个因子的顺序不改变所定义的配对。
#check Manuscript.against
#check Manuscript.Details.against_left
#check StableHeat.SPDE.pair

-- U52 [1062-1066] 定义
-- 比对正文与证明库的跳跃因子，得到逐点等式。
#check Manuscript.jumpFactor
#check StableHeat.Geometric.jumpRatio
#check Manuscript.Details.ratio_eq
#check Manuscript.Details.factor_measurable

-- U53 [1068-1074] 定义
-- 给出正乘积分支的二重积分及其余情形取零。非负扩展实数积分允许先定义再证有限性。
#check Manuscript.discrepancy
#check Manuscript.discrepancy_eq
#check StableHeat.Geometric.H_formula
#check StableHeat.Geometric.H_zero
#check Manuscript.Details.discrepancy_iterated
#check Manuscript.Details.discrepancy_zero
#check Manuscript.geometric_eq

-- U54 [1090-1092] 直证
-- 保留指数 3/8 的中间高斯函数，并在同一结论中给出两种热核的界。
#check Manuscript.Details.profile_38
#check StableHeat.Both.F_lower
#check StableHeat.Both.K_upper

-- U55 [1096-1098] 直证
-- 由已证的基态高斯上界得到 δ=1/8 的增长界，覆盖全实线。
#check Manuscript.Details.eigen_18
#check StableHeat.Geometric.G_gaussian
#check StableHeat.Shooting.Ground.gaussian
#check Manuscript.Details.potential_C0

-- U56 [1100-1102] 直证
-- 从前一步重新乘回高斯权，以精确系数 3/8 过渡到 p₂。
#check Manuscript.Details.density_38
#check Manuscript.Details.two_upper
#check StableHeat.Geometric.G

-- U57 [1104-1107] 直证
-- 用正规化特征函数的两阶导数及高斯加权可积性，证明 B、B′ 都属于 L¹，并证 B(+∞)=0。
#check Manuscript.Details.flux
#check Manuscript.Details.flux_actual
#check Manuscript.Details.flux_integrable
#check Manuscript.Details.fluxD
#check Manuscript.Details.flux_derivative
#check Manuscript.Details.fluxD_integrable
#check Manuscript.Details.flux_limit

-- U58 [1110-1113] 直证
-- 取 3(α−1)/8 的精确指数，利用其指数函数的极限得到统一起点 z₀。
#check Manuscript.Details.half_potential
#check StableHeat.W

-- U59 [1115-1119] 直证
-- 由通量的导数及无穷远极限得到尾积分恒等式，再证 Λ 乘尾积分的严格正下界和 φ′ 的符号。
#check Manuscript.Details.flux_tail
#check Manuscript.Details.density_tail_pos
#check Manuscript.Details.flux_lower

-- U60 [1121-1124] 直证
-- 给出更强结论，φ 在 0 取全局最小值，对任意 z₀≥0 成立。
#check Manuscript.Details.eigen_center
#check Manuscript.Details.ground_minimum
#check StableHeat.Both.G_lower

-- U61 [1126-1129] 直证
-- 核对 B 的奇性，逐点给出导数上界、双侧尾积分上界和保留 3/8 的高斯衰减。
#check Manuscript.Details.fluxD_bound
#check Manuscript.Details.flux_odd
#check Manuscript.Details.flux_abs
#check Manuscript.Details.gaussian_tail_integral
#check Manuscript.Details.flux_gaussian

-- U62 [1131-1133] 直证
-- 先计算 G′ 和 G″ 的实际导数，再把二次多项式吸收到 p₂ 中。
#check Manuscript.Details.density_derivatives
#check Manuscript.Details.first_two_abs
#check Manuscript.Details.poly_exp
#check Manuscript.Details.poly_heat
#check Manuscript.Details.density_gaussian_decay

-- U63 [1136-1139] 定义
-- 用 h=T′−s、中心 x 分别展开两个尺度核，显式化简两个幂次。
#check Manuscript.Details.kernel_pair
#check StableHeat.Geometric.kernel
#check StableHeat.Geometric.V
#check StableHeat.Geometric.U

-- U64 [1142-1145] 直证
-- 由平稳方程对 T′−s 和 y 直接求导，得到两条逐点反向热方程。
#check Manuscript.Details.kernel_gradient
#check Manuscript.Details.kernel_laplacian
#check Manuscript.Details.backward_kernel
#check Manuscript.Details.backward_pair
#check StableHeat.Geometric.V_trajectory
#check StableHeat.Geometric.U_trajectory
#check StableHeat.Geometric.U_trajectory_direct

-- U65 [1148-1151] 定义
-- 用扩展实数的 +∞ 表示未越界。有理时间版本在每条 càdlàg 路径上等于全时刻下确界。证停时性、单调性、几乎处处趋于无穷及截断恒等式。
#check Manuscript.Details.exceed
#check Manuscript.Details.massExit
#check Manuscript.Details.massTime
#check Manuscript.Details.exit_exact
#check Manuscript.Details.mass_stopping
#check Manuscript.Details.exit_mono
#check Manuscript.Details.capTime
#check Manuscript.Details.cap_exact
#check Manuscript.Details.cap_stopping
#check Manuscript.Details.cap_mono
#check Manuscript.Details.ae_mass_exit

-- U66 [1153-1156] 直证
-- 对 X、Y 都在 (0,σₙ] 上控制左极限。时间积分忽略停止端点，另证可积性和期望的两段上界。
#check Manuscript.Details.prior_bound
#check Manuscript.Details.either_prior
#check Manuscript.Details.cost_cap
#check Manuscript.Details.cost_integrable
#check Manuscript.Details.ae_prior_bound
#check Manuscript.Details.stopped_cost

-- U67 [1159-1166] 直证
-- 逐项抵消括号中的 Lévy 积分，并以条件 Dynkin 公式加差商证明整个 [0,T′) 上的鞅分解。给出含漂移积分与去掉漂移的两个等式。
#check Manuscript.Details.levyBalance
#check Manuscript.Details.levy_cancel
#check Manuscript.Details.levy_drift_zero
#check Manuscript.Details.conditional_remainder
#check Manuscript.Details.transform_direction
#check Manuscript.Details.mixed_conditional
#check Manuscript.Details.ray_martingale
#check Manuscript.Details.rayDrift
#check Manuscript.Details.drift_zero
#check Manuscript.Details.centered_martingale
#check Manuscript.Details.ray_decomposition
#check StableHeat.Geometric.inputs_direct

-- U68 [1170-1173] 直证
-- 给出对任意 M,L 的停时去除推理，并为 X 或 Y 构造 L，同时给出全部停止等式与未停止的等式。
#check Manuscript.Details.cap_eventually
#check Manuscript.Details.stoppedRelation
#check Manuscript.Details.remove_exit
#check Manuscript.Details.stopped_identity

-- U69 [1178-1182] 直证
-- 在两坐标严格为正时分别计算偏导数，展开得到精确余项，允许跳后任一坐标为零。
#check Manuscript.Details.psi
#check Manuscript.Details.psi_grad
#check Manuscript.Details.ratio_loss
#check Manuscript.Details.exact_loss
#check StableHeat.Geometric.gap_ratio

-- U70 [1186-1189] 定义
-- 逐个定义跳前向量与增量。证明所用跳前状态是移动核配对的左极限，并以真实 X、Y 实例化。
#check Manuscript.Details.beforePair
#check Manuscript.Details.jumpPair
#check Manuscript.Details.rayPrior
#check Manuscript.Details.ray_limit
#check Manuscript.Details.ray_left
#check Manuscript.Details.ray_right
#check Manuscript.Details.actual_loss

-- U71 [1191-1195] 直证
-- 直接定义含根号商的损失，证明非负及其与代数余项相等。对零分母取零，供后面的 Fatou 引理使用。
#check Manuscript.Details.jumpD
#check Manuscript.Details.jumpD_nn
#check Manuscript.Details.jumpD_gap
#check Manuscript.Details.jump_loss
#check Manuscript.Details.rayJump
#check Manuscript.Details.actual_loss

-- U72 [1201-1206] 直证
-- 从条件期望与四个指数测试过程的二次变差证明精确等号，排除连续损失。证明 Z 在半开区间上为真鞅，取确定性停时 θₙ↑T′，逐点还原可求和的跳跃级数及两个等号。
#check Manuscript.Details.expected_loss
#check Manuscript.Details.loss_fatou
#check Manuscript.Details.lower_loss
#check Manuscript.Details.excess_vanish
#check Manuscript.Details.accounted_loss
#check Manuscript.Details.four_squares
#check Manuscript.Details.edge_estimate
#check Manuscript.Details.actual_marks
#check Manuscript.Details.ray_balance
#check Manuscript.Details.all_times
#check Manuscript.Details.augmented_martingale
#check Manuscript.Details.theta_limit
#check Manuscript.Details.theta_stop
#check Manuscript.Details.stopped_augmented
#check Manuscript.Details.summable_jumps
#check Manuscript.Details.augmented_repr
#check Manuscript.Details.stopped_expectation

-- U73 [1208-1210] 直证
-- 先在每个闭子区间计算期望上界，再用单调收敛覆盖整个开区间。
#check Manuscript.Details.closed_bound
#check Manuscript.Details.exhaust_marks
#check Manuscript.Details.jump_sup
#check Manuscript.Details.jump_measurable
#check Manuscript.Details.open_bound

-- U74 [1213-1223] 直证
-- 分两次对无序跳时求和与概率积分取下极限。恢复两跳前值乘积严格为正的限制与外部系数 1/2，证明 ε 沿右邻域趋零时的完整不等式链。
#check Manuscript.Details.sum_jump_limit
#check Manuscript.Details.active_sum
#check Manuscript.Details.fatou_jumps
#check Manuscript.Details.start_continuous
#check Manuscript.Details.unshifted_loss
#check Manuscript.Details.zero_bound

-- U75 [1227-1230] 直证
-- 对任意非负可测被积函数验证空间与标记的联合换元，显式核对雅可比因子 h⁻¹。
#check StableHeat.Geometric.mark
#check StableHeat.Geometric.markScale
#check StableHeat.Geometric.jacobian
#check StableHeat.Geometric.change_mark

-- U76 [1232-1242] 直证
-- 按 h=T′−s 的缩放逐项核对根、核配对、M 的跳前值与实际相对跳幅。以可预测版本在时钟测度下的密度表示连接原解。
#check Manuscript.Details.scaled_root
#check Manuscript.Details.scaled_tests
#check Manuscript.Details.scaled_value
#check Manuscript.Details.scaled_prior
#check Manuscript.Details.shock_eq
#check Manuscript.Details.scaled_step
#check Manuscript.Details.scaled_jump
#check StableHeat.Growth.Sampling.Quadratic.clock_represents
#check Manuscript.Details.ratio_eq

-- U77 [1244-1248] 直证
-- 从实际跳跃级数计算补偿积分，保留两个初值的几何平均，再用同一初始测度推出一致核上界。
#check Manuscript.Details.marked_toll
#check Manuscript.Details.clock_charge
#check Manuscript.Details.ray_compensation
#check Manuscript.Details.sharpened_ray
#check Manuscript.Details.radial_eq
#check Manuscript.Details.first_inequality
#check Manuscript.Details.first_bound
#check Manuscript.Details.ray_chain
#check StableHeat.Geometric.mphysical_direct

-- U78 [1251-1259] 直证
-- 把 h、x、s、样本四重积分换成原文次序，证明经 T′=s+h 的中间上界，并逐项保留权重 L¹ 范数和有限的时间幂积分。由此另证引理 2.8。
#check Manuscript.Details.radial_tonelli
#check StableHeat.Geometric.rectangle
#check Manuscript.Details.tonelli_bound
#check Manuscript.Details.time_finite
#check Manuscript.Details.start_weight_bound
#check Manuscript.Details.weight_total
#check Manuscript.Details.log_expansion
#check Manuscript.Details.start_expansion
#check Manuscript.Details.log_chain
#check Manuscript.Details.geometric_from_jumps
#check Manuscript.lemma28_by_jumps
#check StableHeat.Geometric.I_eq_direct
#check StableHeat.Geometric.maverage_direct

-- U79 [1270-1273] 定义
-- 分别给出热平均和密度和差的记号。两个解可取同一个满测度的密度时刻集。
#check StableHeat.Bands.heat
#check StableHeat.Bands.av
#check StableHeat.SPDE.M
#check StableHeat.SPDE.heatTest
#check Manuscript.Details.signed_self
#check Manuscript.Details.heatDifference
#check Manuscript.Details.represents_ae
#check Manuscript.Details.density_values

-- U80 [1274-1277] 直证
-- 有符号测度积分保持加减法。利用可数个热核观测证明状态路径的不连续点至多可数，故左极限版本也在几乎处处等于相应的密度热平均。
#check Manuscript.Details.signedHeat
#check Manuscript.Details.signed_pair
#check Manuscript.Details.av_heat
#check Manuscript.Details.density_pair
#check Manuscript.Details.countable_right_jumps
#check Manuscript.Details.state_jumps
#check Manuscript.Details.left_values
#check Manuscript.Details.density_times
#check StableHeat.Bands.amount
#check StableHeat.Bands.A_eval
#check StableHeat.Bands.D

-- U81 [1290-1293] 直证
-- 展开尺度指数并由实幂乘法分别化简两个幂次。
#check StableHeat.p
#check StableHeat.γ
#check StableHeat.Bands.Qr
#check StableHeat.Bands.Rr
#check StableHeat.Bands.unit_power
#check StableHeat.Bands.unit_power_one

-- U82 [1298-1302] 直证
-- 求权重的一阶、二阶导数，验证曲率界。对加权热半群求导，用导数非正和零点连续性得到指数常数。
#check Manuscript.Details.weight_deriv
#check Manuscript.Details.weight_second
#check Manuscript.Details.curvature_bound
#check Manuscript.Details.weight_smooth
#check Manuscript.Details.heated_deriv
#check Manuscript.Details.sharp_heat_weight

-- U83 [1308-1313] 直证
-- 对两个单项及其和统一给出倾斜一阶矩，逐项证明三道不等式，保留系数 2e/b。
#check Manuscript.Details.damped
#check Manuscript.Details.damped_window
#check Manuscript.Details.damped_mono
#check Manuscript.Details.damped_sum
#check StableHeat.SPDE.Solution.joint
#check Manuscript.Details.three_windows
#check StableHeat.SPDE.Solution.joint_direct

-- U84 [1315-1323] 直证
-- 把四分之一到一的区间分成两个不相交的半开段。对两个解分别求概率和，并给出合并第二个对数项的常数。
#check Manuscript.Details.adjacent_eq
#check Manuscript.Details.adjacent_prob
#check Manuscript.Details.adjacent_cover
#check Manuscript.Details.halfLogs_le
#check Manuscript.Details.twoProb_le
#check StableHeat.Bands.heat_windows
#check Manuscript.Details.small_windows
#check StableHeat.SPDE.Solution.very_small_direct
#check StableHeat.Bands.heat_windows_direct
#check StableHeat.Bands.windows_direct

-- U85 [1333-1336] 直证
-- 保留 r 大于一时的平凡界以及 z 从一开始的对数幂上界。
#check StableHeat.Bands.Q_pos
#check StableHeat.Bands.log_power
#check Manuscript.Details.unit_and_log
#check StableHeat.Bands.dyadic_probability

-- U86 [1346-1354] 直证
-- 对下端截断矩逐段迭代，证明余项趋零、两组级数可和，再用阈值下界合并两个幂次。
#check Manuscript.Details.power_series
#check Manuscript.Details.iterate_sum
#check Manuscript.Details.lowBandTerm
#check Manuscript.Details.lower_series
#check Manuscript.Details.lowMajorant
#check Manuscript.Details.sum_lowMajorant
#check Manuscript.Details.low_term_comparison
#check Manuscript.Details.LowerChain
#check Manuscript.Details.lower_chain
#check Manuscript.Details.low_series_bound
#check StableHeat.Bands.lower_moment_direct

-- U87 [1359-1366] 直证
-- 利用 q 严格小于 α−1 推出几何级数的公比小于一，证明上侧截断矩的每道不等式，并求出级数和。
#check StableHeat.Bands.Q_lt
#check Manuscript.Details.iterate_sum
#check Manuscript.Details.highBandTerm
#check Manuscript.Details.upper_series
#check Manuscript.Details.highMajorant
#check Manuscript.Details.sum_highMajorant
#check Manuscript.Details.high_term_comparison
#check Manuscript.Details.UpperChain
#check Manuscript.Details.upper_chain
#check Manuscript.Details.high_series_bound
#check StableHeat.Bands.upper_moment_direct

-- U88 [1379-1383] 直证
-- 在密度时刻将标准高斯测度 m 下的积分变回热核积分。对两个状态、它们的和与差均保留因子 h 的负 γ 次幂。
#check StableHeat.Both.bar
#check StableHeat.Both.average
#check StableHeat.Both.sum_eq
#check Manuscript.Details.bar_integral
#check Manuscript.Details.bar_at_state
#check Manuscript.Details.both_averages

-- U89 [1387-1389] 直证
-- 同时缩放和与差后，定义中两项判别条件都等价，保留严格不等号和方向为零的边界。
#check StableHeat.Both.keep
#check Manuscript.Details.keep_locations
#check Manuscript.Details.keep_measurable
#check Manuscript.retained_iff
#check Manuscript.Details.root_increment
#check Manuscript.Details.mark_direction
#check Manuscript.Details.discarded_mark
#check StableHeat.Physical.jump_signed

-- U90 [1393-1396] 直证
-- 把带指示函数的积分改写成集合 J 上的积分，证明可积性和 A 星为零时的取值，并由较小均值给出上界。
#check StableHeat.Both.energy
#check StableHeat.Both.Wj
#check Manuscript.Details.energy_integrable
#check Manuscript.Details.W_integral
#check StableHeat.Both.Wj_minor
#check Manuscript.remaining_eq
#check Manuscript.Details.central_minor
#check Manuscript.Details.right_minor
#check Manuscript.Details.left_minor
#check Manuscript.Details.minor_energy
#check Manuscript.Details.minor_wj

-- U91 [1416-1419] 直证
-- 对任意正幂分别估计截断矩及两项与 F 的配对。用二倍热时间的高斯核上界，得到原文带权积分以及任意有限空间权测度的推广。
#check Manuscript.Details.profileCost
#check Manuscript.Details.pairings_le
#check Manuscript.Details.scaled_cost
#check StableHeat.Bands.low_zone
#check StableHeat.Bands.neighbor_zone
#check Manuscript.Details.truncatedProfileCost
#check Manuscript.Details.cost_average
#check Manuscript.Details.cost_weighted
#check StableHeat.Bands.low_zone_direct
#check StableHeat.Bands.neighbor_zone_direct

-- U92 [1443-1447] 直证
-- 将两项按 f+g 归一化。验证指数项、一次项和全体正标记积分的换元，保留 F 的 α 次幂与 f+g 的乘积。
#check StableHeat.Both.lin
#check StableHeat.Geometric.jumpRatio
#check Manuscript.Details.ratio_change
#check StableHeat.Both.substitution
#check Manuscript.Details.mark_change

-- U93 [1449-1454] 直证
-- 在一至二的区间按 Lévy 测度积分，分别用三点分离和原稿的解析延拓验证。后者还给出正下界乘以 1+U_f+U_g 的加强式。
#check StableHeat.Both.contrast
#check StableHeat.Both.different
#check StableHeat.Both.uniform
#check Manuscript.Details.levy_interval
#check Manuscript.Details.restricted_separation
#check Manuscript.Details.extend_affine
#check Manuscript.Details.no_agreement
#check Manuscript.Details.analytic_minimum
#check Manuscript.Details.affine_uniform
#check Manuscript.Details.normalized_levy
#check Manuscript.Details.separated_levy

-- U94 [1466-1469] 直证
-- 在较小均值至少为 b、两项配对和至多为 b 的倒数时，先给出前因子的显式下界，再得到原稿严格分离区域上的积分下界。
#check Manuscript.Details.positive_pairings
#check StableHeat.Both.square_lower
#check Manuscript.Details.far_lower
#check Manuscript.Details.strict_locations
#check Manuscript.Details.strict_lower
#check Manuscript.Details.strict_near_far
#check Manuscript.Details.strict_energy_bound
#check Manuscript.Details.small_average
#check Manuscript.Details.large_pairing
#check Manuscript.Details.choose_level
#check Manuscript.Details.strict_control
#check Manuscript.Details.strict_average
#check Manuscript.lemma29_by_continuation
#check StableHeat.Both.square_lower_direct

-- U95 [1480-1484] 定义
-- 按原文定义宽度、标量光滑绝对值和复合函数。证明联合凸性、对宽度的单调性和凹函数复合，还验证上下界与 Lipschitz 性。
#check StableHeat.Jump.Tune.B
#check StableHeat.Jump.Tune.σ
#check Manuscript.Details.smoothAbs
#check Manuscript.Details.smooth_formula
#check Manuscript.Details.smooth_convex
#check Manuscript.Details.width_monotone
#check Manuscript.Details.width_concave
#check Manuscript.Details.Phi_convex
#check Manuscript.Details.Phi_bounds
#check Manuscript.Details.Phi_lipschitz

-- U96 [1489-1492] 定义
-- 验证正总量处的 Fréchet 导数就是给定线性泛函，再证明余项定义及其与投影下界之差的恒等式。
#check StableHeat.Jump.Tune.grad
#check StableHeat.Jump.Tune.rem
#check Manuscript.Details.sigma_deriv
#check Manuscript.Details.true_gradient
#check Manuscript.Details.rem_derivative
#check Manuscript.Details.rem_difference
#check StableHeat.Jump.Tune.bregman

-- U97 [1516-1518] 直证
-- 沿任一单位方向，导数递增并趋于一。斜率缺口与 (b/k)² 的双边比较常数可取 1/2 和 4。积分两次得到原文的单边余项估计，常数可取 4。
#check Manuscript.Details.smooth_x
#check Manuscript.Details.smooth_second
#check Manuscript.Details.rayK
#check Manuscript.Details.slope_value
#check Manuscript.Details.inward_slope
#check Manuscript.Details.slope_bounds
#check Manuscript.Details.ray_curvature_bound
#check Manuscript.Details.slope_monotone
#check Manuscript.Details.slope_limit
#check Manuscript.Details.ray_integral
#check Manuscript.Details.one_sided_integrated

-- U98 [1521-1524] 直证
-- 当方向与初值同号或初值为零时，给出有理化后的等式和 k 的具体表达式。
#check StableHeat.Jump.N
#check Manuscript.Details.rayK_outward
#check Manuscript.Details.outward_formula

-- U99 [1529-1531] 定义
-- 定义正负两个跳跃系数，并验证每个实际泊松标记处的热平均增量。
#check Manuscript.Remainders.signed
#check Manuscript.Details.plusRoot
#check StableHeat.Jump.minus
#check StableHeat.Jump.plus
#check Manuscript.Details.mark_coefficients
#check StableHeat.Physical.jump_total
#check StableHeat.Physical.jump_signed
#check Manuscript.Details.observed_increment
#check Manuscript.Details.orientation
#check Manuscript.Details.directed_heat

-- U100 [1538-1541] 直证
-- 核对零热平均情形、绝对可积性与两重积分顺序。在每个时间窗上证明实际跳跃和与可预测表示一致，减去补偿积分后为鞅。
#check Manuscript.Details.zero_pair_states
#check Manuscript.Details.zero_charges
#check Manuscript.Details.density_times
#check Manuscript.Remainders.compensator_eq
#check Manuscript.Details.iterated_compensator
#check Manuscript.Details.charge_predictable
#check Manuscript.Details.jump_compensation
#check Manuscript.Details.observed_compensation
#check Manuscript.Details.paid_by_rate
#check Manuscript.Details.PaidBy.martingale
#check Manuscript.Details.compensated_heat_jumps

-- U101 [1548-1552] 直证
-- 通过变量替换和在 k 处分段积分，算出两段的幂积分以及精确系数，余项零值另证。
#check Manuscript.Details.one_sided_integrated
#check Manuscript.Details.splitPower
#check Manuscript.Details.split_powers
#check Manuscript.Details.split_cost
#check Manuscript.Details.scale_cost
#check Manuscript.Details.constant_pos
#check Manuscript.Details.levy_cost_exact
#check Manuscript.Details.zero_scalar
#check Manuscript.Details.scalar_charge
#check Manuscript.Details.scalar_estimate
#check Manuscript.Details.orientation_right
#check Manuscript.Details.horizontal_eq
#check Manuscript.Details.cost_constant_le
#check Manuscript.Details.horizontal_price

-- U102 [1573-1576] 直证
-- 计算切线误差的精确分式，并以垂直方向的单调性和 Lipschitz 界控制平滑绝对值之差。
#check Manuscript.Details.sigma_deriv
#check Manuscript.Details.tangent_exact
#check Manuscript.Details.width_lipschitz
#check Manuscript.Details.tangent_error
#check Manuscript.Details.linearized_width
#check Manuscript.Details.resolve_mark

-- U103 [1585-1587] 直证
-- 计算宽度的一、二阶导数，证明两倍垂直位移的余项具有常数 8 的界，并对 Lévy 测度积分。
#check Manuscript.Details.width_derivatives
#check StableHeat.Jump.midpoint
#check Manuscript.Details.vertical_eq
#check Manuscript.Details.vertical_estimate
#check Manuscript.Details.vertical_charge
#check Manuscript.Details.vertical_price
#check Manuscript.Details.mark_by_calculus
#check Manuscript.Details.charge_calculus
#check Manuscript.Details.compensator_calculus

-- U104 [1608-1610] 直证
-- 按原稿求归一化根函数差的二阶导数，证明其在闭区间上凸，以连接端点的弦线得到常数 1 的界。两项都包括和为零的情形。
#check StableHeat.Jump.coeff_le
#check Manuscript.Details.chord_second
#check Manuscript.Details.chord_convex
#check Manuscript.Details.chord_le
#check Manuscript.Details.coefficient_ordered
#check Manuscript.Details.coefficient_one
#check Manuscript.Details.directed_heat

-- U105 [1637-1641] 直证
-- 保留中间的最小值，证明两级上界。右端可以取 64 倍。
#check Manuscript.Details.coefficient_one
#check Manuscript.Details.small_difference_exact
#check Manuscript.Details.high_by_slope

-- U106 [1643-1647] 直证
-- 有理化法向量分式的分母，验证等式及常数 2、4 和严格不等式。
#check Manuscript.Details.total_increase
#check Manuscript.Details.normal_identity
#check Manuscript.Details.normal_cap
#check Manuscript.Details.normal_fraction

-- U107 [1649-1652] 直证
-- 由法向量分式与斜率差下界得到两步比较，末项可取四分之一。
#check StableHeat.Jump.Tune.bregman
#check Manuscript.Details.normal_fraction
#check Manuscript.Details.slope_bounds
#check Manuscript.Details.large_remainder
#check Manuscript.Details.large_coefficient
#check Manuscript.Details.high_by_slope

-- U108 [1656-1662] 直证
-- 定义原稿带权平均 U，证明两个区间上以同一常数控制。结论允许任意有限空间权重，且无须 B 不超过 1。
#check StableHeat.Jump.good_at
#check StableHeat.Jump.good_times
#check Manuscript.Details.band_budget
#check Manuscript.Details.thin_formula
#check Manuscript.Details.thin_zone
#check Manuscript.Details.thin_average
#check Manuscript.Details.thin_distribution
#check Manuscript.Details.U_piecewise
#check StableHeat.Jump.good_at_direct
#check StableHeat.Jump.good_times_direct

-- U109 [1664-1666] 直证
-- 将高斯指数之差写成一个平方项，并核对两个归一化因子的比值为根号 6。
#check StableHeat.Jump.heat_pair

-- U110 [1668-1672] 直证
-- 先对第二个位置积分，再用联合矩控制受限热平均。核对每个被积函数的可测性与可积性，并保留中间常数。
#check StableHeat.Jump.test_pair
#check StableHeat.Jump.amount_pair
#check Manuscript.Details.mthin
#check Manuscript.Details.mthick
#check Manuscript.Details.slice_mixed
#check Manuscript.Details.thick_at
#check Manuscript.Details.thick_zone
#check Manuscript.Details.thin_piece
#check Manuscript.Details.thin_le_thick
#check Manuscript.Details.thin_domination
#check Manuscript.Details.thin_average
#check StableHeat.SPDE.Solution.joint_direct

-- U111 [1680-1683] 直证
-- 指标积分由两个下限的最大值确定。逐项验证正值的两种取值和零值，并证明相应积分可换序。
#check Manuscript.Details.band_power
#check Manuscript.Details.dust_integral_value
#check Manuscript.Details.dust_integral
#check Manuscript.Details.layer_integrable
#check Manuscript.Details.layer_swap

-- U112 [1685-1689] 直证
-- 将上一步代入源项，分段计算两个幂积分，利用换序得到原文的层积分证明。
#check StableHeat.Jump.tail_neg
#check StableHeat.Jump.source_pos
#check Manuscript.Details.tierIntegral
#check Manuscript.Details.tierConstant
#check Manuscript.Details.tier_exact
#check Manuscript.Details.tier_bound
#check Manuscript.Details.threshold_budget
#check Manuscript.Details.integrate_cutoffs
#check Manuscript.Details.source_by_layers
#check Manuscript.Details.source_layer_integral
#check Manuscript.Details.source_layer_budget
#check StableHeat.Jump.Tune.weighted_bound_calculus

-- U113 [1695-1697] 定义
-- 对任意固定 L，证明 H 充分小时两个参数的等式与 B 的上界，并核对整个热时间窗。
#check StableHeat.Jump.Tune.atH_δ
#check StableHeat.Jump.Tune.atH_unit
#check Manuscript.Details.choose_H

-- U114 [1723-1725] 直证
-- 合并两段热时间。另一路证明直接使用跳跃的对数积分与解析延拓所得控制，在临界等号也有效。
#check StableHeat.Jump.Tune.low_limit
#check StableHeat.Jump.Tune.low
#check Manuscript.Details.log_density_from_jumps
#check Manuscript.Details.comparable_integrated
#check Manuscript.Details.critical_limit

-- U115 [1735-1739] 直证
-- 逐项计算热核、噪声差及和的缩放，核对幂次恒等式和截断后的逐点估计。
#check StableHeat.Jump.kernel_dilate
#check StableHeat.Jump.minus_dilate
#check StableHeat.Both.sum_eq
#check StableHeat.Jump.Tune.rate_dilate
#check Manuscript.Details.comparable_rate
#check StableHeat.Jump.Tune.retained_bound
#check StableHeat.Jump.Tune.cut_large
#check StableHeat.Jump.Tune.R_sharp

-- U116 [1743-1747] 直证
-- 保持 h 的完整幂因子，用严格分离版的平均估计得到闭区间上逐点不等式。对可能无穷大的 I 使用扩展非负实数。
#check Manuscript.Details.strict_average
#check Manuscript.Details.sharp_scale
#check Manuscript.Details.comparable_exact

-- U117 [1750-1754] 直证
-- 对数积分有限，取其可积密度，给出原稿中的积分不等式及余项趋零。
#check Manuscript.Details.log_integral_finite
#check Manuscript.Details.log_density_from_jumps
#check Manuscript.Details.comparable_cap
#check Manuscript.Details.upper_interval
#check StableHeat.Jump.primitive_zero
#check Manuscript.Details.comparable_integrated

-- U118 [1760-1763] 直证
-- 对较短时间段保留原式的 H 幂次与 L 依赖，明确给出除以 H 前后的界。
#check StableHeat.Jump.Tune.R_budget
#check StableHeat.Jump.heatPow_total
#check StableHeat.Jump.Tune.atH_rate
#check Manuscript.Details.short_time
#check Manuscript.Details.short_average
#check StableHeat.Jump.Tune.R_budget_direct
#check StableHeat.Jump.Tune.small_time_direct

-- U119 [1774-1777] 定义
-- 分别定义正热时间和零热时间的期望形式，并与有限空间权重积分核对。
#check Manuscript.Remainders.timeWeight
#check Manuscript.Remainders.timeWeight_eq
#check Manuscript.smooth
#check Manuscript.Remainders.smooth_eq
#check Manuscript.Remainders.score
#check Manuscript.Remainders.zeroScore
#check Manuscript.Remainders.score_eq
#check Manuscript.Remainders.zeroScore_eq

-- U120 [1782-1784] 定义
-- 固定同一组平滑参数，对物理时间积分得到 Jensen 亏损，证明与核心定义一致。
#check Manuscript.Remainders.deficit
#check Manuscript.Remainders.deficit_eq
#check StableHeat.Physical.deficit_jensen
#check StableHeat.Physical.jensen_formula
#check StableHeat.Physical.both_norms
#check StableHeat.Physical.av_L1
#check StableHeat.Physical.smoothed_L1
#check StableHeat.Physical.deficit_L1

-- U121 [1798-1801] 直证
-- 证明原稿中的形式偏导等式本身。对每个固定的 0<h<1，在几乎处处物理时间，两偏导都存在。通过对任意子区间的平衡式求导并交换期望和空间积分得到原式。
#check Manuscript.Details.integrate_derivative
#check Manuscript.Details.kernel_slope
#check Manuscript.Details.kernel_derivative_bound
#check Manuscript.Details.smoothed_state
#check Manuscript.Details.score_state
#check Manuscript.Details.moving_derivatives
#check Manuscript.Details.ratio_slope
#check Manuscript.Details.reward_slope
#check Manuscript.Details.score_derivative
#check Manuscript.Details.score_integral_deriv
#check Manuscript.Details.accumulated_control
#check Manuscript.Details.differentiated_balance
#check Manuscript.Details.subinterval_drift
#check Manuscript.Details.physical_derivative
#check Manuscript.Details.priced_order
#check Manuscript.Remainders.partial_derivatives
#check StableHeat.Physical.deficit_partial
#check StableHeat.Physical.derivative_by_drift
#check StableHeat.Physical.heat_increment
#check Manuscript.lemma213_by_integration
#check Manuscript.Details.heat_laplacian
#check Manuscript.Details.kernel_PDE
#check Manuscript.Details.fixed_heat_equation
#check Manuscript.Details.fixed_heat_power
#check Manuscript.Details.fixed_compensated_jump
#check Manuscript.Details.slope_gaussian
#check Manuscript.Details.compact_gaussian
#check Manuscript.Details.signed_slope_L1
#check Manuscript.Details.signed_compact
#check StableHeat.Physical.fixed_drift_law
#check StableHeat.Physical.weighted_primitive
#check StableHeat.Physical.stationary_weighted
#check StableHeat.Physical.static_balance
#check StableHeat.Physical.velocity_from_fixed_tests
#check Manuscript.lemma213_by_fixed_tests

-- U122 [1849-1852] 直证
-- 利用平滑宽度倒数的精确恒等式与幂函数次可加性，控制正则化余项的统一上界。
#check StableHeat.Physical.major_bound
#check StableHeat.Physical.toll_budget
#check Manuscript.Details.width_inverse
#check Manuscript.Details.width_power
#check Manuscript.Details.regularized_rate
#check Manuscript.Details.second_width_bound
#check Manuscript.Details.shift_hessian
#check Manuscript.Details.gradient_upper
#check Manuscript.Details.jump_quadratic
#check StableHeat.Jump.Tune.rem_cost_hessian
#check StableHeat.Physical.shifted_law_drift
#check StableHeat.Physical.remove_drift
#check StableHeat.Physical.fixed_no_jump
#check StableHeat.Physical.fixed_no_drift
#check StableHeat.Physical.chargeAt_bound
#check StableHeat.Physical.jumpAt_bound
#check StableHeat.Physical.price_estimate
#check StableHeat.Physical.shiftPrice_rectangle
#check StableHeat.Physical.flux_down_to_zero

-- U123 [1894-1896] 直证
-- 按原式积分，并验证两处等号和参数消去。
#check StableHeat.Jump.Tune.k_mass
#check Manuscript.Details.exact_k
#check Manuscript.Details.damping_range
#check StableHeat.Balance.Increment.scalar_on
#check StableHeat.Balance.Increment.weighted_between
#check StableHeat.Balance.lower_endpoint
#check StableHeat.Balance.Increment.weighted_by_limit

-- U124 [1910-1914] 直证
-- 热半群保持权重总积分。终点距离满足收缩和原稿中精确的误差项。
#check Manuscript.Details.omega_norm
#check Manuscript.Details.ratio_norm
#check Manuscript.Details.norm_compare_exact
#check Manuscript.Details.distance_expression
#check StableHeat.Physical.distance_contract
#check Manuscript.Details.terminal_comparison

-- U125 [1918-1920] 直证
-- 将反向热核代入两条解的补偿泊松方程。公共初值抵消，再由弱 Lᵅ 估计及根差幂的上界得到逐点期望不等式，显式常数为 1+4ᵅ/(α−1)。
#check Manuscript.Details.heat_noise
#check Manuscript.Details.pulse_noise
#check Manuscript.Details.weak_terminal
#check Manuscript.Details.pulse_input
#check Manuscript.Details.backward_weakLp
#check Manuscript.Details.pulse_bound

-- U126 [1924-1928] 直证
-- 精确计算热核幂的空间积分，对 ψ(x)dx 应用 Hölder，再积分反向时间幂。得到与 h、τ、L 均无关的短时常数，包括 τ=0。
#check Manuscript.Details.heat_power_mass
#check Manuscript.Details.weighted_holder
#check Manuscript.Details.reflected_budget
#check Manuscript.Details.pulseCost_budget
#check Manuscript.Details.psiCost_eq
#check Manuscript.Details.uniform_short_time
#check Manuscript.Details.earlyExponent_eq
#check Manuscript.Details.uniform_score
#check Manuscript.Details.first_moment

-- U127 [1936-1940] 直证
-- 由分层源项及临界余项推出指数加权平均，再除以实际权重积分。左端与短时项之间只差端点误差、显式主项和固定 L 时趋零的余项。
#check Manuscript.Details.layer_absorption
#check Manuscript.Details.exact_residual
#check Manuscript.Details.layer_average
#check Manuscript.Details.damping_range
#check Manuscript.Details.weight_lower
#check Manuscript.Details.normalize
#check Manuscript.Details.gap_average
#check Manuscript.Details.finite_scale_estimate
#check StableHeat.Physical.increments_by_integration
#check StableHeat.Physical.increments_by_fixed_tests

-- U128 [1945-1947] 直证
-- 分别证明 Λ>1 和 Λ=1 的有序极限。在后一种情形先固定 L，再令 L 趋于无穷。最后令 τ 趋零，并在同一概率一事件上对所有 n≥2 和所有空间点恢复原过程。
#check Manuscript.Details.strict_limit
#check Manuscript.Details.equality_limit
#check Manuscript.Details.tailPower_zero
#check Manuscript.Details.ordered_scales
#check Manuscript.Details.terminal_short
#check Manuscript.Details.terminal_zero
#check Manuscript.Details.ordered_mesh
#check Manuscript.Details.recover_mesh
#check Manuscript.Details.ordered_unique
#check Manuscript.proposition27_by_ordered_limits
#check Manuscript.main_by_ordered_limits
#check Manuscript.all_by_ordered_limits
#check Manuscript.Details.ordered_profiles
#check Manuscript.Details.ordered_state
#check StableHeat.SPDE.of_fixed_times
#check Manuscript.Details.fixed_unique
#check Manuscript.proposition27_by_fixed_tests
#check Manuscript.main_by_fixed_tests

-- U129 [1970-1972] 直证
-- 使用原方程计算导数，并证明 0≤U(x)≤x 及 α>1.9 时 U(10)<5。
#check Manuscript.Details.profile_flux
#check StableHeat.Profile.flux_nonneg
#check Manuscript.Details.trial_strip
#check Manuscript.Details.trial_ten
#check Manuscript.Enclosure.flux_endpoints
#check Manuscript.Enclosure.sign_switch
#check Manuscript.Enclosure.flux_by_sign
#check Manuscript.Enclosure.strip_by_sign
#check Manuscript.Enclosure.barrier_speed
#check Manuscript.Enclosure.no_downward
#check Manuscript.Enclosure.half_slope
#check Manuscript.Enclosure.lower_gaussian
#check Manuscript.Enclosure.quarter_decay
#check Manuscript.Enclosure.ten_by_decay

-- U130 [1993-1996] 直证
-- 对任意两组满足前两个射击方程且初值为正的解，先证正性，再证对数比与差分导数。在正时间，严格初始排序传到两个分量。
#check Manuscript.Details.shot_pair
#check Manuscript.Details.true_pair
#check Manuscript.Details.pair_pos
#check Manuscript.Details.trial_differences
#check Manuscript.Details.trial_order
#check Manuscript.Details.trial_strict
#check Manuscript.Enclosure.variation_of_constants
#check Manuscript.Enclosure.slope_order
#check Manuscript.Enclosure.strictly_larger
#check Manuscript.Enclosure.strict_order
#check Manuscript.Enclosure.same_start
#check Manuscript.Enclosure.read_slope

-- U131 [2053-2057] 直证
-- 在实系数多项式环上构造截断和，证明代入右端后 θⁱ 的系数恰为卷积。对每阶实 Taylor 系数和向外取整的区间递推分别给出结论。
#check Manuscript.Details.polynomial_substitution
#check Manuscript.Details.shot_coeff
#check Manuscript.Details.polynomial_recurrence
#check StableHeat.Cert.Curve.nextCoeff_holds
#check Manuscript.Details.interval_recurrence
#check Manuscript.Details.all_coefficients
#check StableHeat.Cert.I.Brackets.raw
#check StableHeat.Cert.I.Brackets.quo
#check StableHeat.Cert.I.convolution_holds

-- U132 [2061-2063] 直证
-- 逐坐标使用 Taylor 余项，各坐标可取不同中间点。原点展开的 0 至 33 阶项加整步盒子上的第 34 阶项包含下一端点。两行各 500 步均满足此断言。
#check StableHeat.Cert.Curve.taylor
#check StableHeat.Cert.Curve.nextBox_holds
#check Manuscript.Details.next_expansion
#check Manuscript.Details.taylor_stage
#check Manuscript.Details.trace_taylor
#check Manuscript.Details.all_taylor_stages
#check StableHeat.Cert.table_and_interiors
#check StableHeat.Cert.I.enlargement
#check StableHeat.Cert.I.update_rule
#check StableHeat.Cert.update_coordinate
#check StableHeat.Cert.find_success
#check StableHeat.Cert.four_tests
#check StableHeat.Cert.both_complete_traces

-- U133 [2098-2100] 定义
-- 截断作用在新增质量上。有效标记对应新增质量严格为正，单调性和增量界一起验证。
#check StableHeat.Cut.J
#check StableHeat.Cut.J_pos
#check StableHeat.Cut.J_mono
#check StableHeat.Cut.sub_le
#check Manuscript.Details.coefficient_lower
#check Manuscript.Details.one_effective

-- U134 [2118-2121] 直证
-- 对任意非负可测函数（允许无穷值）证明像测度恒等式，将 cαu 提到积分外。密度为零也适用。
#check StableHeat.Cut.image_law
#check StableHeat.Statement.cut_image
#check Manuscript.Details.image_integral

-- U135 [2134-2137] 定义
-- 将原稿正半轴积分定义的拉普拉斯指数与平移后对原 Lévy 测度积分的定义等同。
#check StableHeat.Statement.cutExponent
#check StableHeat.Statement.cutExponent_eq
#check StableHeat.Cut.ψ

-- U136 [2145-2149] 直证
-- 先对截断二次函数换元，再以单调收敛和支配收敛取极限。保留原式中的 1/2，并把误差积分算成 2d^(2−α)/(α(α−1)(2−α))。
#check Manuscript.Details.laplace_gap
#check Manuscript.Details.kappa_half
#check Manuscript.Details.capped_difference
#check Manuscript.Details.capped_limit
#check Manuscript.Details.kernel_square_mass
#check Manuscript.Details.squareKernel_integral
#check Manuscript.Details.laplace_quadratic
#check Manuscript.Details.squareKernel_scale
#check Manuscript.Details.squareKernel_short
#check Manuscript.Details.squareKernel_long
#check Manuscript.Details.squareKernel_limits

-- U137 [2175-2177] 直证
-- 将沿初始热流的有效点强度先对标记再对位置积分，得到精确总速率并证明局部可积。
#check StableHeat.Cut.effective_integrals
#check Manuscript.Details.initial_jump_rate
#check Manuscript.Details.rate_integrable
#check Manuscript.Details.initialRate_le
#check StableHeat.Statement.cutoff_flow
#check Manuscript.Details.stopped_rain
#check Manuscript.Details.resume_joint
#check Manuscript.Details.strong_restart
#check Manuscript.Details.FindMark.first_proposed
#check Manuscript.Details.FindMark.next_cases
#check Manuscript.Details.FindMark.update_exact
#check Manuscript.Details.FindMark.Run.segment
#check Manuscript.Details.FindMark.Stream.recovers

-- U138 [2199-2206] 直证
-- 第 n 次跳时包含端点。由停后增量的补偿表示和质量水平的局部化，先以 Fatou 得到左极限期望界，再对计数补偿，给出两段概率不等式和不爆炸。
#check Manuscript.Details.liveStop_infinite
#check Manuscript.Details.liveStop_stopping
#check Manuscript.Details.liveStop_predictable
#check Manuscript.Details.hit_count_iff
#check Manuscript.Details.stopped_probability
#check Manuscript.Details.gated_identity
#check Manuscript.Details.stoppedPreMass_left
#check Manuscript.Details.expectedStopped_eq
#check Manuscript.Details.stopped_count_bound
#check Manuscript.Details.no_explosion_limit
#check Manuscript.Details.held_increment
#check Manuscript.Details.held_by_compensation
#check Manuscript.Details.local_by_compensation
#check Manuscript.Details.level_by_compensation
#check Manuscript.Details.level_budget
#check Manuscript.Details.levels_localize
#check Manuscript.Details.levels_disappear
#check Manuscript.Details.preMass_budget
#check Manuscript.Details.jumps_leave
#check Manuscript.Details.jumps_localize
#check Manuscript.Details.nth_local
#check Manuscript.Details.nth_martingale
#check Manuscript.Details.charge_times
#check Manuscript.Details.held_set_direct
#check Manuscript.Details.through_aware

-- U139 [2229-2232] 直证
-- 用 Fatou 移去跳数截断，在任意给定噪声上检验输入矩上界，得统一常数 8^α。由可积峰值和支配收敛得到原过程真鞅。另有使用精确输入矩的证明。
#check Manuscript.Details.regular_mass_integral
#check Manuscript.Details.field_total_mean
#check Manuscript.Details.field_power
#check Manuscript.Details.cutJump_control
#check Manuscript.Details.maxMass_to_peak
#check Manuscript.Details.uniform_mass_tail
#check StableHeat.Poisson.IntegralOn.tail
#check StableHeat.Cut.martingale
#check Manuscript.Details.mass_by_fatou
#check Manuscript.Details.power_by_fatou
#check Manuscript.Details.peak_by_fatou
#check Manuscript.Details.tail_by_fatou
#check Manuscript.Details.swing_mean
#check Manuscript.Details.raw_peak_integrable
#check Manuscript.Details.remove_jump_stops
#check Manuscript.Details.true_mass_by_tail

-- U140 [2244-2248] 直证
-- 对每个确定的 t>0、x 用末段无有效跳的热流求左极限，验证原始积分与补偿项分别收敛。转到任意给定噪声，积分核在 s≥t 恒零。
#check Manuscript.Details.shot_aware
#check Manuscript.Details.compensated_shot_limit
#check Manuscript.Details.preheat_limit
#check Manuscript.Details.shot_mild
#check Manuscript.Details.shot_closed
#check Manuscript.Details.shot_segment
#check Manuscript.Details.regular_convolution
#check Manuscript.Details.rain_density_mean
#check Manuscript.Details.power_after_stopping

-- U141 [2253-2257] 直证
-- 同时平移时间和空间，先算截断热核的 L^α 积分及平移极限。用弱型界、Hölder 和 Fubini 保留原式各因子，并证端带期望界 2‖e‖μ(1) 和空间尾一致趋零。
#check Manuscript.Details.window_energy
#check Manuscript.Details.window_translation_limit
#check Manuscript.Details.shift_convolution
#check Manuscript.Details.cut_weak
#check Manuscript.Details.shiftInput_total
#check Manuscript.Details.holder_finite
#check Manuscript.Details.translation_budget
#check Manuscript.Details.rectangle_translation
#check Manuscript.Details.uniform_rectangle
#check Manuscript.Details.endStrip_width
#check Manuscript.Details.one_strip
#check Manuscript.Details.end_strips
#check Manuscript.Details.mean_occupation
#check Manuscript.Details.uniform_spatial_tail
#check Manuscript.Details.rain_heat_set
#check Manuscript.Details.heat_given
#check Manuscript.Details.heat_by_counts
#check Manuscript.Details.spatial_mean_zero
#check Manuscript.Details.true_mass_by_tail

-- U142 [2273-2277] 直证
-- 在时空 L¹ 空间上构造连续线性有限秩的网格平均算子，同一组半径和网格适用于所有 d>0。证明两条原始概率界，有限网覆盖给出紧性，最大值尾界另给出范数一致可积。
#check Manuscript.Mesh.common_modulus
#check Manuscript.Mesh.average_contraction
#check Manuscript.Mesh.mean_grid
#check Manuscript.Mesh.uniform_grid
#check Manuscript.Mesh.operator_finite
#check Manuscript.Mesh.sample_approx
#check Manuscript.Mesh.mesh_probabilities
#check Manuscript.Mesh.compactSet_net
#check Manuscript.Mesh.compactSet_compact
#check Manuscript.Mesh.uniform_tight
#check Manuscript.Mesh.sample_ui
#check Manuscript.Details.tail_by_fatou
#check Manuscript.Mesh.whole_translation
#check Manuscript.Mesh.compactSet_closed
#check Manuscript.Mesh.failure_union
#check Manuscript.Mesh.norm_excess
#check Manuscript.Mesh.sample_le_peak
#check Manuscript.Mesh.sample_tail

-- U143 [2305-2308] 直证
-- 用实际截断弱解构造三条同一噪声驱动的 càdlàg 积分路径。第一步由等距和 Doob 得到平方上确界预算（显式取 4Cα），第二步以 L¹ 网格误差的 1/α 次幂控制期望上确界。先 d↓0 再 l→∞，并覆盖联合滤过的极限场。
#check Manuscript.Mesh.cutoff_paths
#check Manuscript.Mesh.two_replacements
#check Manuscript.Mesh.vanishing_replacements
#check Manuscript.Mesh.limiting_paths
#check Manuscript.Mesh.sample_cutoff_bound
#check Manuscript.Mesh.uniform_history_error
#check Manuscript.Mesh.integral_on_isometry
#check Manuscript.Mesh.doob_square
#check Manuscript.Mesh.missing_energy
#check Manuscript.Mesh.power_of_gap
#check Manuscript.Mesh.history_error_limit
#check Manuscript.Replacement.explicit_gap
#check Manuscript.Replacement.every_sequence_fails
#check Manuscript.uniform_check
#check Manuscript.Mesh.RegularRecords.joint_limit

-- U144 [2316-2319] 直证
-- 时间网格左开右闭，在前一时间格与当前空间格上取平均，首格与空间窗外为零，上截于 l。证明可预测性、L¹ 收缩、紧集上一致逼近、两条期望极限以及同一个确定子列给出可预测代表。
#check Manuscript.Mesh.approximation_limits
#check Manuscript.Mesh.uniform_displacement
#check Manuscript.Mesh.compact_uniform
#check Manuscript.Mesh.delayed_contract
#check Manuscript.Mesh.previous_average
#check Manuscript.Mesh.history_first
#check Manuscript.Mesh.history_outside
#check Manuscript.Mesh.sample_formula
#check Manuscript.Mesh.past_of_pred
#check Manuscript.Mesh.historyAverage_ae
#check Manuscript.Mesh.historyAverage_pred
#check Manuscript.Mesh.predictable_version
#check Manuscript.Mesh.pair_cont
#check Manuscript.Mesh.forward_cont
#check Manuscript.Mesh.PairLaws.norm_budget
#check Manuscript.Mesh.PairLaws.identify

-- U145 [2324-2328] 直证
-- 对 w≥0（含 w=0）和 d>0，由稳定 Lévy 测度缩放及在 r=d 处分段积分，得到实值平方误差等式和显式常数。紧随该式的第 2333 行缺少因子 4，原行反例和同假设下的修正界见 P129。
#check Manuscript.Mesh.exact_noise_error
#check Manuscript.Mesh.exact_error_constant
#check StableHeat.Cut.J_error
#check StableHeat.Cut.quadratic
#check StableHeat.Cut.square_error
#check Manuscript.Replacement.fixed_test
#check Manuscript.Replacement.explicit_gap
#check Manuscript.Replacement.simultaneous_failure
#check Manuscript.Replacement.every_sequence_fails
#check Manuscript.refutation
#check Manuscript.uniform_check
#check Manuscript.Replacement.factor_one_iff
#check Manuscript.Replacement.factor_four
#check Manuscript.Replacement.necessary_factor
#check Manuscript.Replacement.varying_spaces
#check Manuscript.checked

-- U146 [2343-2346] 直证
-- 先截取紧标记区间并选取共用子列，再用可数网格和右连续性构造对噪声可测的时间 L¹ 路径。
#check Manuscript.Mesh.compact_subsequence
#check Manuscript.Mesh.shared_reader
#check Manuscript.Mesh.Reads.value
#check Manuscript.Mesh.cell_process
#check Manuscript.Mesh.cell_read
#check Manuscript.Mesh.cell_trajectory
#check Manuscript.Mesh.cellPath_meas
#check Manuscript.Mesh.cellPath_eq
#check Manuscript.Mesh.Vague.large
#check Manuscript.Mesh.Vague.adjoin
#check Manuscript.Mesh.adjoin_all
#check Manuscript.Mesh.FamilyLaw.adjoin_cells
#check Manuscript.Mesh.RegularRecords.joint_limit

-- U147 [2355-2357] 直证
-- 有限和在场及单元积分路径的乘积空间中连续，且几乎必然在时间 L¹ 中等于采用过去单元平均的积分。
#check Manuscript.Mesh.multiplier_cont
#check Manuscript.Mesh.weighted_cell
#check Manuscript.Mesh.finite_expansion
#check Manuscript.Mesh.grid_read
#check Manuscript.Mesh.cellVector_meas
#check Manuscript.Mesh.assembled_cont
#check Manuscript.Mesh.grid_path
#check Manuscript.Mesh.grid_identity
#check Manuscript.Mesh.profileDiff_cont
#check Manuscript.Mesh.residual_cont
#check Manuscript.Mesh.PairLaws.loss_law
#check Manuscript.Mesh.PairLaws.converge_loss
#check Manuscript.Mesh.PairLaws.loss_vanish
#check Manuscript.Mesh.PairLaws.equation
#check Manuscript.Mesh.PairLaws.identify

-- U148 [2380-2383] 直证
-- 对同一条子列，在满概率事件上给出与时间无关且趋零的误差上界。在共同的满测时间集上，验证了非零集和闭支撑两种约定下的尾部质量界以及总质量等式。
#check Manuscript.Mesh.window_mono
#check Manuscript.Mesh.LimitField.stochastic_limit
#check Manuscript.Mesh.response_error
#check Manuscript.Mesh.LimitField.uniform_windows
#check Manuscript.Mesh.outside_support
#check Manuscript.Mesh.outside_closed
#check Manuscript.Mesh.LimitField.uniform_tail
#check Manuscript.Mesh.window_family
#check Manuscript.Mesh.window_lap_limit
#check Manuscript.Mesh.stitched_on
#check Manuscript.Mesh.diagonal_peaks
#check Manuscript.Mesh.FullField.uniform_in_probability
#check Manuscript.Mesh.FullField.all_window_control
#check Manuscript.Mesh.FullField.reads_windows
#check Manuscript.Mesh.readsWindow.tails
#check Manuscript.Mesh.FullField.windows_everywhere
#check Manuscript.Mesh.LimitField.tight

-- U149 [2430-2433] 定义
-- 展开了 L、权重和加权期望，并核实了权重为零的位置、唯一最大值、归一化及事件概率的比较。
#check Manuscript.Scales.pulse_eq
#check Manuscript.Scales.tilt_eq
#check Manuscript.Scales.A_zero
#check Manuscript.Scales.unique_peak
#check StableHeat.Mix.Spot.bound
#check StableHeat.Mix.Spot.prob
#check StableHeat.Mix.Spot.expect
#check StableHeat.Mix.Spot.back
#check Manuscript.Scales.star

-- U150 [2441-2444] 定义
-- 证明了正文的高斯缩放函数和指数观测等于证明所用的函数，同时核对了可测性与高斯上界。
#check Manuscript.Scales.test_eq
#check Manuscript.Scales.exponential_eq
#check Manuscript.Scales.measurable_exponential
#check StableHeat.Mix.local_test

-- U151 [2469-2471] 直证
-- 点源加背景的解取正强度处的双侧导数，差商的极限等于 B。
#check StableHeat.Mix.Y
#check StableHeat.Mix.B
#check StableHeat.Mix.Input.diff_tendsto
#check StableHeat.Mix.Input.differentiate
#check StableHeat.Mix.pointPrice_eq
#check StableHeat.Mix.price_budget
#check StableHeat.Mix.point_budget
#check StableHeat.Mix.Input.secant_cost
#check StableHeat.Mix.Majorized.each
#check StableHeat.Mix.Majorized.absolute
#check StableHeat.Mix.Majorized.expansion
#check StableHeat.Mix.insertion_limit
#check StableHeat.Mix.series_limit
#check StableHeat.Mix.Input.duhamel_limit
#check StableHeat.Mix.Input.derivative_from_expansion
#check StableHeat.Mix.Input.differentiate_by_series
#check StableHeat.Mix.Input.series_estimates

-- U152 [2473-2476] 直证
-- 点源强度取正值。先在任意正起点重写积分演化，证明 B 的时间偏导和两阶空间偏导存在，再验证逐点线性化方程、热核上界及对所有有界连续函数的 δ₀ 初始迹。
#check StableHeat.Mix.Input.B_evolves
#check StableHeat.Mix.Input.B_killed
#check StableHeat.Mix.Input.B_cont
#check StableHeat.Mix.Input.derivative_le
#check StableHeat.Mix.Input.B_classical
#check StableHeat.Mix.Input.B_equation
#check StableHeat.Mix.Input.B_trace
#check StableHeat.Mix.Input.linearization
#check StableHeat.Mix.Input.series_estimates
#check StableHeat.Mix.Input.differentiate_by_series

-- U153 [2489-2491] 直证
-- 在密度点，从联合拉普拉斯变换得到原式。两端均在正强度处直接对积分求导，确定性端以热核控制，概率端给出 2/L 局部支配界。
#check StableHeat.Mix.lap_joint
#check StableHeat.Mix.joint_display
#check StableHeat.Mix.Input.obs_derivative
#check StableHeat.Mix.laplace_bd
#check StableHeat.Mix.laplace_derivative
#check StableHeat.Mix.differentiate_joint
#check StableHeat.Mix.tilt_by_derivative
#check StableHeat.Mix.Spot.tilt_formula
#check StableHeat.Mix.Input.differentiate_by_series
#check StableHeat.Mix.Input.derivative_from_expansion

-- U154 [2508-2511] 定义
-- 核对了 w 和 W 的归一化，并按 s=eʳ 对移动坐标中的剖面求导，给出原始剖面和归一化剖面的对数时间演化方程。
#check StableHeat.Mix.wz
#check StableHeat.Mix.Wg
#check StableHeat.Mix.wScaled
#check StableHeat.Mix.Input.B_gradient
#check StableHeat.Mix.gauge_generator
#check StableHeat.Mix.log_generator
#check StableHeat.Mix.scaled_generator
#check StableHeat.Gap.profile_action
#check StableHeat.Gap.propagator_bounds
#check StableHeat.Mix.pulse_cost
#check StableHeat.Mix.initial_comparison
#check StableHeat.Gap.normalized_dominates
#check StableHeat.Gap.ground_short
#check StableHeat.Gap.ground_long
#check StableHeat.Gap.constant_floor
#check StableHeat.Gap.norm_from_operator
#check StableHeat.Mix.Model.uniform_propagator
#check StableHeat.Mix.Model.endpoints_by_projection

-- U155 [2545-2548] 直证
-- 以高斯热核的半群等式计算平方积分，导出时间二的对角线公式，再对整个高斯 L² 空间应用柯西–施瓦茨。
#check StableHeat.Gap.ratio_twice
#check StableHeat.Gap.ratio_square
#check StableHeat.Gap.avg_schwarz
#check StableHeat.Gap.time_two
#check StableHeat.Gap.mehler_decay
#check StableHeat.Gap.ground_final_smoothing
#check StableHeat.Gap.upper_mehler
#check StableHeat.Gap.w_ceiling

-- U156 [2554-2557] 定义
-- 加权终端积分按有限初始测度定义。末个单位区间给出连续代表的存在和唯一性，并给出观测复合算子的范数上界，允许原子。
#check StableHeat.Mix.ell
#check StableHeat.Gap.final_unit_estimate
#check StableHeat.Gap.FinalFlow.smoothing
#check StableHeat.Gap.FinalFlow.representative_ae
#check StableHeat.Gap.FinalFlow.representative_cont
#check StableHeat.Gap.FinalFlow.rep_unique
#check StableHeat.Gap.FinalFlow.observe_norm
#check StableHeat.Gap.FinalFlow.observe_eq

-- U157 [2563-2566] 直证
-- 证明终端积分等于归一化系数乘强度导数的平移积分，并与实际演化相接。上界对任意非负背景成立，下界只要求初始测度非零。
#check StableHeat.Mix.terminal
#check StableHeat.Mix.termFactor
#check StableHeat.Mix.terminal_eq
#check StableHeat.Mix.Model.terminal_upper
#check StableHeat.Mix.Model.terminal_lower
#check StableHeat.Gap.profile_bound
#check StableHeat.Gap.canonical_action
#check StableHeat.Gap.normalized_observation
#check StableHeat.Mix.Model.endpoints_by_projection
#check StableHeat.Mix.Model.total_asymp

-- U158 [2607-2610] 直证
-- 保留 λ、λ^(α−1) 两个幂次，共用一个正的常数。强度导数下界有两种证明，分别用有限差分取极限和可积势差直接比较。后一种进入命题 3.2 的投影证明。
#check StableHeat.Mix.B_mono
#check StableHeat.Mix.B_before
#check StableHeat.Mix.Model.B_whole
#check StableHeat.Mix.Model.obs_Y_change
#check StableHeat.Mix.Model.obs_B_change
#check StableHeat.Mix.small_test_pair
#check StableHeat.Mix.scalePrice_integral
#check StableHeat.Mix.FromZero.compare_integrable
#check StableHeat.Mix.remove_on_times
#check StableHeat.Mix.B_by_price
#check StableHeat.Mix.obs_B_by_price
#check StableHeat.Mix.entrance_by_derivative

-- U159 [2647-2652] 直证
-- 用早端剖面差和晚端连续观测差估计两次删去测试函数的误差。对任意两个局部测试函数和允许的尺度，给出与尺度无关的常数，零测试包含在内。
#check StableHeat.Mix.Window.coordinates
#check StableHeat.Mix.Window.error_forms
#check StableHeat.Gap.early_norm
#check StableHeat.Gap.observe_difference
#check StableHeat.Gap.Separated.composed
#check StableHeat.Gap.Separated.early_result
#check StableHeat.Gap.Separated.right_change
#check StableHeat.Gap.Separated.splice_error
#check StableHeat.Mix.bStar_log
#check StableHeat.Mix.price_tail_exact
#check StableHeat.Mix.price_for_distant_times
#check StableHeat.Mix.distant_terminal

-- U160 [2656-2660] 直证
-- I 定义为对数时间上实际势差的空间上确界积分。证明上确界连续、换元和两级积分界，最后用实际 I 控制秩一投影的算子范数误差。
#check StableHeat.Mix.logDefect
#check StableHeat.Mix.maxDeviation
#check StableHeat.Mix.totalDeviation
#check StableHeat.Mix.continuous_deviation_norm
#check StableHeat.Mix.deviation_change_of_time
#check StableHeat.Gap.rank_one_integral
#check StableHeat.Mix.middleDensity
#check StableHeat.Mix.middle_exact
#check StableHeat.Mix.local_integral
#check StableHeat.Mix.Window.middle_bound
#check StableHeat.Gap.Separated.integrated_price
#check StableHeat.Gap.Separated.middle_rank

-- U161 [2667-2672] 直证
-- 把中段演化替换成正交投影，得到两个分别只依赖左、右测试函数的因子，并给出乘积以及余项的统一界。
#check StableHeat.Gap.Separated.leftFactor
#check StableHeat.Gap.Separated.rightFactor
#check StableHeat.Gap.Separated.factored
#check StableHeat.Gap.Separated.spectral_product
#check StableHeat.Gap.Separated.factor_error
#check StableHeat.Gap.Separated.product_bound

-- U162 [2680-2686] 直证
-- 从强度导数所给的倾斜期望重构协方差分式，证明分母正、四项主乘积消去、指数因子增量估计和两项上界。近尺度时用有界性，再统一为命题中的幂。
#check StableHeat.Mix.Model.total_asymp
#check StableHeat.Mix.Spot.terminal_pos
#check StableHeat.Mix.Spot.normalized_covariance
#check StableHeat.Gap.Separated.terminal_minor
#check StableHeat.Mix.Model.damping_effect
#check StableHeat.Mix.Model.damping_diff
#check StableHeat.Mix.Model.separated_covariance
#check StableHeat.Mix.basic_covariance
#check StableHeat.Mix.Model.two_scale_bound
#check StableHeat.Mix.two_scales_power
#check Manuscript.proposition32_by_projection

-- U163 [2705-2707] 直证
-- 任意远离零时刻的紧矩形，非零初始测度。在每个密度点同时处理所有足够小的正实数阈值。第一条证明给出窄带内的下界，第二条按原文从投影得到加权期望并截去至多一半的贡献。
#check StableHeat.Mix.band_on_box
#check StableHeat.Mix.small_values
#check StableHeat.Statement.small_values
#check StableHeat.Statement.point_two_sided
#check StableHeat.Mix.Model.terminal_strip
#check StableHeat.Mix.Model.terminal_ceiling
#check StableHeat.Mix.Model.total_on_box
#check StableHeat.Mix.invert_pulse
#check StableHeat.Mix.weighted_box
#check StableHeat.Mix.outlier_bound
#check StableHeat.Mix.weighted_truncation
#check StableHeat.Mix.half_weight
#check StableHeat.Mix.upper_on_points
#check StableHeat.Mix.point_on_box
#check StableHeat.Statement.point_two_sided_by_projection

-- U164 [2713-2715] 定义
-- 明确给出网格的负整数次幂表示、正性及单调性，末端取 ε 等于第 J 个网格点。
#check StableHeat.Mix.grid
#check StableHeat.Mix.grid_pos
#check StableHeat.Mix.grid_anti
#check StableHeat.Mix.grid_ratio
#check StableHeat.Statement.dyadic_grid

-- U165 [2724-2727] 直证
-- 有限个区间内的最大值通过切比雪夫和联合估计，余量只依赖 C、δ、η。另有按每个区间的平方和给出的证明。
#check StableHeat.prefixAllowance
#check StableHeat.prefix_bound
#check Manuscript.sumThrough
#check Manuscript.Squares.maximum_union
#check Manuscript.lemma33_by_maxima
#check Manuscript.lemma33

-- U166 [2733-2737] 直证
-- 对序列补零，用平方根二阶矩表达 L² 范数，在相邻平方数之间取最大值并计数 2k+1 个增量。另证尾界常数可取 64C²。
#check Manuscript.Squares.root
#check Manuscript.Squares.pad_sum
#check Manuscript.Squares.peak
#check Manuscript.Squares.le_peak
#check Manuscript.Squares.square_triangle
#check Manuscript.Squares.count_increments
#check Manuscript.Squares.square_maximum
#check Manuscript.Squares.peak_chebyshev

-- U167 [2774-2778] 直证
-- 由正值部分的拉普拉斯恒等式取真实的空间上确界，乘初始质量并估计半强度下的亏量，证明 L^(−q)=ε^ρ。
#check StableHeat.SPDE.Solution.positive_laplace
#check StableHeat.SPDE.strip_deficit
#check StableHeat.Mix.uniformGap
#check StableHeat.Mix.pointwise_norm
#check StableHeat.Mix.half_laplace
#check StableHeat.Mix.pulse_power
#check StableHeat.Mix.outlier_bound
#check StableHeat.Mix.half_weight

-- U168 [2811-2815] 直证
-- 明确构造连续截断函数，证明取值、闭集上的等号及正值时的三个约束。再对整个观察框证明 L¹ 连续性，在跳前状态上计算可预测评分。
#check Manuscript.Marks.taper
#check Manuscript.Marks.score_spec
#check Manuscript.Marks.reading_eq
#check Manuscript.Marks.pre_eq
#check Manuscript.Marks.score_eq
#check StableHeat.Selection.Randomized.slice_in_measure
#check StableHeat.Selection.Randomized.field_subseq
#check StableHeat.Selection.Randomized.fromFields_tendsto
#check StableHeat.Selection.Randomized.boxAverage_cont
#check StableHeat.Selection.Randomized.fromPanel
#check StableHeat.Selection.Randomized.prior_tendsto
#check StableHeat.Selection.Randomized.before_compact
#check StableHeat.Selection.Randomized.pairing_in_measure
#check StableHeat.Selection.Randomized.density_in_measure
#check StableHeat.Selection.Randomized.readings_in_measure
#check Manuscript.Marks.taper_support

-- U169 [2830-2833] 直证
-- 取严格递增且发散的半径，索引 k 对应原文 n=k+1。热核界还逐时成立。对质量和各条尾约束取紧交集，逐项用 Markov 界并求和，在取极限后加入紧集指示。
#check StableHeat.Selection.Randomized.budget_sum
#check StableHeat.Selection.Randomized.confined
#check StableHeat.Selection.Randomized.confined_compact
#check StableHeat.Selection.Randomized.dyadic_heat
#check StableHeat.Selection.Randomized.escape_bound
#check StableHeat.Selection.Randomized.total_change
#check StableHeat.Selection.Randomized.after_compact
#check StableHeat.Selection.Randomized.ordered_score

-- U170 [2860-2863] 定义
-- 原文接受条件以时间严格早于当前点的已接受点求和。证明了与递归算法的等价性、有限点集上存在唯一性和逐路径球内估计。
#check Manuscript.Marks.fees
#check Manuscript.Marks.Greedy
#check Manuscript.Marks.proposed
#check Manuscript.Marks.fees_eq
#check Manuscript.Marks.offer_iff
#check Manuscript.Marks.chosen
#check Manuscript.Marks.pathwise
#check StableHeat.Selection.Randomized.Candidates.accepted_iff
#check StableHeat.Selection.Randomized.conditional_uniforms
#check StableHeat.Selection.Randomized.marked_product
#check StableHeat.Selection.Randomized.T_by_conditioning
#check StableHeat.Selection.Randomized.uniform_on_acceptance
#check StableHeat.Selection.Randomized.effective_band
#check StableHeat.Selection.Randomized.effective_pair
#check Manuscript.Marks.trigger_effective
#check StableHeat.Selection.root_range

-- U171 [2916-2920] 直证
-- 用补偿公式和独立均匀变量写出提议总权重的期望，代入密度带强度。幂次精确抵消，留下与网格无关的正下界。
#check StableHeat.Selection.Randomized.ordered_score
#check StableHeat.Selection.Randomized.number_proposed
#check StableHeat.Selection.Randomized.propose_mean
#check StableHeat.Selection.Randomized.proposedWeight_eq
#check StableHeat.Selection.Randomized.band_intensity
#check StableHeat.Selection.Randomized.balance_exponents
#check StableHeat.Selection.Randomized.proposedWeight_lower

-- U172 [2923-2926] 直证
-- 到达信息由提议事件、当前点、截至该时刻的噪声和已揭示的均匀变量生成。先对任意到达事件作双点补偿，再用非负条件期望得到对所有序号同时成立的界。费用常数假设在第 177 式解除。
#check StableHeat.Selection.Randomized.info
#check StableHeat.Selection.Randomized.knows_offer
#check StableHeat.Selection.Randomized.iid_after
#check StableHeat.Selection.Randomized.Seen.past_factor
#check StableHeat.Selection.Randomized.Seen.weighted_mean
#check StableHeat.Selection.Randomized.Seen.fee_bound
#check StableHeat.Selection.Randomized.cost_conditional
#check StableHeat.Selection.Randomized.represented_cost
#check StableHeat.Selection.Randomized.tail_law
#check StableHeat.Selection.Randomized.iid_tail
#check StableHeat.Selection.Randomized.coins_on_prefix
#check StableHeat.Selection.Randomized.Seen.future_factor
#check StableHeat.Selection.Randomized.fresh_chance
#check StableHeat.Selection.Randomized.number_fresh
#check StableHeat.Selection.Randomized.fresh_at_offer
#check StableHeat.Selection.Randomized.future_conditional

-- U173 [2931-2936] 直证
-- 在拒绝点处放宽至所有先前提议，再按第一个点分组，用条件期望逐项估计。取阈值严格大于费用上界的两倍，得到至少一半的期望权重。
#check StableHeat.Selection.Randomized.Candidates.rejected_cost
#check StableHeat.Selection.Randomized.actual_sum
#check StableHeat.Selection.Randomized.offer_counts
#check StableHeat.Selection.Randomized.offer_fees
#check StableHeat.Selection.Randomized.by_conditioning
#check StableHeat.Selection.Randomized.rejection_chain
#check StableHeat.Selection.Randomized.half_survive
#check StableHeat.Selection.Randomized.Conditions.coupled_mass

-- U174 [2961-2963] 定义
-- 明确写出原文 A 的核、时间幂和测度积分，证明 A 被有限强度点源的配对控制。
#check StableHeat.Selection.statistic
#check StableHeat.Selection.statistic_eq
#check StableHeat.Selection.statistic_lower
#check StableHeat.Mix.kernel_cost
#check StableHeat.Mix.floor_by_kernel

-- U175 [2973-2979] 直证
-- 先用自相似缩放得到高斯亏量界，再在有限初始测度上用 Hölder。两行对同一个常数成立，乘指数因子后得到有限强度 L 和 2L 之间的拉普拉斯差值界。
#check StableHeat.Selection.pointGap_eq
#check StableHeat.Selection.exponent_choice
#check StableHeat.Selection.gaussian_deficit
#check StableHeat.Selection.holder_statistic
#check StableHeat.Selection.deficit_holder
#check StableHeat.Selection.holder_transform

-- U176 [2988-2992] 直证
-- 在任意有限状态上使用真正的空间上确界，系数写为固定常数乘 d^(2−α)。证明平滑热核上界、积分误差，再令平滑参数趋零得到密度测试。
#check StableHeat.Cut.Laplace.supremum
#check StableHeat.Cut.Laplace.drift_norm
#check StableHeat.Cut.Laplace.test_le_heat
#check StableHeat.Cut.Laplace.test_drift
#check StableHeat.Cut.Laplace.peak_integral
#check StableHeat.Cut.Laplace.regularized_test
#check StableHeat.Cut.Laplace.point_from_drift
#check StableHeat.Cut.Laplace.finite_gap
#check StableHeat.Cut.Laplace.restart_by_holder

-- U177 [3013-3019] 直证
-- 按文中时间和空间位移区间计算迭代积分，严格验证时间幂大于 −1。统一余项对有界质量的全部状态有效，给出无待证费用假设的条件期望界。
#check StableHeat.Selection.slack
#check StableHeat.Selection.admissible_slack
#check StableHeat.Selection.spatial_bounds
#check StableHeat.Selection.displaced_site
#check StableHeat.Selection.integralPrice
#check StableHeat.Selection.price_finite
#check StableHeat.Selection.uniform_price
#check StableHeat.Selection.Randomized.after_proposal
#check StableHeat.Selection.Randomized.conditional_integral
#check StableHeat.Selection.Randomized.packing_by_conditioning
#check Manuscript.lemma35_by_conditioning
#check StableHeat.Selection.Randomized.fresh_at_offer
#check StableHeat.Selection.Randomized.future_conditional

-- U178 [3048-3050] 直证
-- 同一噪声下取有限测度之差，任意背景 ν 加上 mδₓ 后的初值在测度层面相减，恰为 mδₓ。由此得总质量差为 m、归一化初值为 δₓ。文中取 x=0。
#check StableHeat.Growth.capital
#check StableHeat.Cut.excess
#check StableHeat.Cut.place_raw
#check StableHeat.Cut.raw_place_gap
#check StableHeat.Cut.Couple.starts_at_atom
#check StableHeat.Growth.cutoff_origin
#check StableHeat.Growth.cutoff_positive_origin
#check StableHeat.Selection.Randomized.fresh_at_acceptance
#check StableHeat.Selection.Randomized.Candidates.accepted_prefix
#check StableHeat.Selection.Randomized.removeRank_law
#check StableHeat.Selection.Randomized.removed_input
#check StableHeat.Selection.Randomized.coupledAt_curve
#check StableHeat.Selection.Randomized.shared_at_rank
#check StableHeat.Selection.Randomized.Conditions.starts
#check StableHeat.Selection.Randomized.Starts.bounded
#check StableHeat.Selection.Randomized.Conditions.runs

-- U179 [3052-3057] 直证
-- 由可预测密度定义根差和截断跳幅差。在每个噪声原子处用真实左极限求跳幅，给出双边界；非原子时刻无跳。有限和展开给出任意区间的衰减及严格下界，还验证正反向密度法则。
#check StableHeat.Cut.gapRoot
#check StableHeat.Cut.gapSize_eq
#check StableHeat.Cut.Good.single_atom
#check StableHeat.Cut.Couple.mass_jump
#check StableHeat.Cut.Couple.no_negative_jump
#check StableHeat.Cut.Couple.interval
#check StableHeat.Cut.Couple.no_activity
#check StableHeat.Cut.Couple.exponential_lower
#check StableHeat.Cut.Couple.equivalence
#check StableHeat.Cut.Couple.reverse_law
#check StableHeat.Cut.Couple.forward_martingale
#check StableHeat.Cut.Couple.reverse_martingale
#check StableHeat.Selection.Randomized.tilt_conditional
#check StableHeat.Selection.Randomized.Conditions.unchanged_history
#check StableHeat.Selection.Randomized.Conditions.tilt_equivalent
#check StableHeat.Selection.Randomized.Conditions.accepted_pair
#check StableHeat.Selection.Randomized.Conditions.transport
#check StableHeat.Selection.Randomized.Conditions.accepted_heat
#check StableHeat.Selection.Randomized.Conditions.accepted_center
#check StableHeat.Selection.Randomized.Conditions.from_origin

-- U180 [3111-3113] 直证
-- 将差按总质量归一化。总质量为零时所得为零测度，严格正时为概率测度。任意固定 T≥0 均验证鞅、倒数超鞅、存活条件概率、全区间正下界、条件下降界和两种热传输公式。
#check Manuscript.Ordered.difference
#check Manuscript.Ordered.sizeBias
#check Manuscript.Ordered.normalized
#check StableHeat.Growth.excessLaw
#check StableHeat.Growth.excessLaw_prob
#check StableHeat.Growth.excessLaw_zero
#check StableHeat.Growth.normalize_all
#check StableHeat.Growth.Share.horizon
#check StableHeat.Growth.Horizon.prob
#check StableHeat.Growth.Horizon.probabilities
#check StableHeat.Growth.Horizon.forward
#check StableHeat.Growth.Horizon.reciprocal
#check StableHeat.Growth.Horizon.inverse
#check StableHeat.Growth.Horizon.uniform_positive
#check StableHeat.Growth.Horizon.downward
#check StableHeat.Growth.Horizon.heat
#check StableHeat.Growth.Horizon.positive_heat

-- U181 [3147-3149] 假设
-- 引理 4.1 假设较小初值的高斯权重积分与归一化差的二次矩都不超过 R。已由非负二次矩界推出有限可积性和所用的实数积分界。
#check Manuscript.Lemma41
#check Manuscript.Ordered.moment_bound
#check Manuscript.lemma41
#check StableHeat.Growth.Sampling.integer_gain
#check Manuscript.lemma41_at_integers

-- U182 [3151-3153] 直证
-- 对给定 R、L 存在统一 K 和小质量阈值，得到可积性及截断对数的期望下界。两条证明分别经文中抽样法及另一种指数测试法。
#check Manuscript.Lemma41
#check Manuscript.lemma41
#check Manuscript.lemma41_alternate
#check StableHeat.Statement.gain_by_sampling
#check StableHeat.Statement.gain
#check StableHeat.Statement.gain_at_each_integer
#check Manuscript.lemma41_by_integers

-- U183 [3163-3165] 直证
-- 在 exp(n) 处沿切线延拓，证实导数、连续性、凸性、下界 −1/e、两种可积性及两级期望不等式。严格越界时刻取真正的下确界，空集取 +∞，对截到 1 的停时证明条件 Jensen、密度换算及 (4.4)。
#check StableHeat.Growth.Tangent.trunc
#check StableHeat.Growth.Tangent.tangent
#check StableHeat.Growth.Tangent.convex
#check StableHeat.Growth.Tangent.lower
#check StableHeat.Growth.Tangent.upper
#check StableHeat.Growth.Share.trunc_int
#check StableHeat.Growth.Share.truncated_expectation
#check StableHeat.Growth.SourceStop.no_crossing
#check StableHeat.Growth.SourceStop.boundary
#check StableHeat.Growth.SourceStop.stopping
#check StableHeat.Growth.SourceStop.Endpoint.optional
#check StableHeat.Growth.SourceStop.stopped_density
#check StableHeat.Growth.SourceStop.conditional_jensen
#check StableHeat.Growth.SourceStop.stopped_exit
#check StableHeat.Growth.SourceStop.by_jensen

-- U184 [3186-3189] 定义
-- 精确取对数、自然数上整、平方根及 8/9。对所有 0<h<1/4 验证 n≥k>1、8/9<1/p 和 γ+1/4<1。
#check StableHeat.Growth.Sampling.ell
#check StableHeat.Growth.Sampling.nSteps
#check StableHeat.Growth.Sampling.four_parameters
#check StableHeat.Growth.Sampling.record
#check StableHeat.Growth.Sampling.factor
#check StableHeat.Growth.Sampling.wide_eventually
#check StableHeat.Growth.Sampling.depthScale_lim
#check StableHeat.Growth.Sampling.depth_steps

-- U185 [3192-3195] 定义
-- 使用剩余时间、对数时钟及缩放坐标。对两方向给出导数与逆变换，积分代换包含时间因子 r。时钟长度与 ℓ 的差的绝对值不超过 1。
#check StableHeat.Growth.Sampling.readTime
#check StableHeat.Growth.Sampling.age
#check StableHeat.Growth.Sampling.spanTime
#check StableHeat.Growth.Sampling.coord
#check StableHeat.Growth.Sampling.exact_clock
#check StableHeat.Growth.Sampling.time_of_age
#check StableHeat.Growth.Sampling.age_deriv
#check StableHeat.Growth.Sampling.age_substitution
#check StableHeat.Growth.Sampling.Wide.span

-- U186 [3199-3202] 直证
-- 缩放推前测度对任意可测测试的积分给出原坐标中的测试。验证差、比值与背景幂次的写法，另从剖面方程推出 V 的反向吸收方程。
#check StableHeat.Growth.Sampling.zoom
#check StableHeat.Growth.Sampling.barState
#check StableHeat.Growth.Sampling.bar_eval
#check StableHeat.Growth.Sampling.bar_gap
#check StableHeat.Growth.Sampling.bar_ratio
#check StableHeat.Growth.Sampling.old_profile
#check StableHeat.Growth.Sampling.testGap
#check StableHeat.Growth.Sampling.piValue
#check StableHeat.Growth.Sampling.U
#check StableHeat.Growth.Sampling.cone_derivative

-- U187 [3206-3209] 直证
-- 拉普拉斯之差的两种表达相等。在原概率下验证非负、上界、真实鞅、初始双边界及有界停时积分等式。
#check StableHeat.Growth.Laplace.score
#check StableHeat.Growth.Laplace.G
#check StableHeat.Growth.Laplace.score_eq
#check StableHeat.Growth.Laplace.bounds
#check StableHeat.Growth.Sampling.gap_martingale
#check StableHeat.Growth.Sampling.gap_optional
#check StableHeat.Growth.Laplace.start_bounds
#check StableHeat.Growth.Laplace.normalize
#check StableHeat.Growth.Laplace.localize
#check StableHeat.Growth.Laplace.normalized_half
#check StableHeat.Growth.Laplace.conditional_kernel
#check StableHeat.Growth.Laplace.cone_on_center
#check StableHeat.Growth.Laplace.half_mass
#check StableHeat.Growth.Laplace.compact_window

-- U188 [3229-3234] 直证
-- 恢复跳变量 v、λ 和 w 中 ζ 的位置及除以 D 的系数。以 r 乘空间与 Lévy 测度的乘积定义 dI，验证乘法跳跃、截断与补偿。
#check StableHeat.Growth.Sampling.bg
#check StableHeat.Growth.Sampling.dx
#check StableHeat.Growth.Sampling.boost
#check StableHeat.Growth.Sampling.physical_mark
#check StableHeat.Growth.Sampling.boost_bound
#check StableHeat.Growth.Sampling.dI
#check StableHeat.Growth.Sampling.multiplier
#check StableHeat.Growth.Sampling.all_multipliers
#check StableHeat.Growth.Sampling.box_transfer
#check StableHeat.Growth.Sampling.fiber_compensation
#check StableHeat.Growth.Sampling.slab_condition
#check StableHeat.Growth.Sampling.boost_floor

-- U189 [3241-3244] 直证
-- 将 dI 上的真实二重积分与逐点再逐空间的表达相等，核对 I_* 中分母 D 也取 α 次方，证明有限与双向估计。
#check StableHeat.Growth.Sampling.J
#check StableHeat.Growth.Sampling.Istar
#check StableHeat.Growth.Sampling.cost_regular
#check StableHeat.Growth.Sampling.full_cost
#check StableHeat.Growth.Sampling.full_integral
#check StableHeat.Growth.Sampling.two_costs
#check StableHeat.Growth.Sampling.gcost
#check StableHeat.Growth.Sampling.lambda_scale
#check StableHeat.Growth.Sampling.forward_scaled
#check StableHeat.Growth.Sampling.scaled_quad
#check StableHeat.Growth.Sampling.costFactor_bound
#check StableHeat.Growth.Sampling.bandRange_mass
#check StableHeat.Growth.Sampling.slab_integral
#check StableHeat.Growth.Sampling.reverse_one
#check StableHeat.Growth.Sampling.tangentFactor
#check StableHeat.Growth.Sampling.point
#check StableHeat.Growth.Sampling.pi_eq
#check StableHeat.Growth.Sampling.potential_bound

-- U190 [3300-3309] 直证
-- 以实际首次越界事件 σ≤t 为对象。用停时可测的权重及两次换测度，保留 (t+h−σ) 的原幂次。第一步常数 2/Cₕ，第二步系数由剖面包络给出，剩余时间积分 ≤40。显式误差趋零，并已代入原文构造的第二个似然。
#check StableHeat.Growth.SourceStop.Endpoint.transfer
#check StableHeat.Growth.Sampling.Live.exact_weight
#check StableHeat.Growth.Sampling.AtExit.event
#check StableHeat.Growth.Sampling.AtExit.first_bound
#check StableHeat.Growth.Sampling.AtExit.second_bound
#check StableHeat.Growth.Sampling.AtExit.payment
#check StableHeat.Growth.Sampling.AtExit.rest
#check StableHeat.Growth.Sampling.AtExit.rest_bound
#check StableHeat.Growth.Sampling.AtExit.decay_zero
#check StableHeat.Growth.Sampling.Quadratic.actual_mass_exit
#check StableHeat.Growth.Sampling.Quadratic.verified_optional_stop
#check StableHeat.Growth.Sampling.Quadratic.second_ratio
#check StableHeat.Growth.Sampling.Quadratic.clocked_martingales
#check StableHeat.Growth.Sampling.LogSample.premature_separate_bound
#check StableHeat.Growth.Sampling.LogSample.silent

-- U191 [3317-3320] 直证
-- 对实际时钟测度 dI 验证相对熵上界，将 a=8/9 代入 (1−a)²/(2a) 精确得到 1/144。
#check StableHeat.Growth.Sampling.likelihood_rates
#check StableHeat.Growth.Sampling.entropy_constant
#check StableHeat.Growth.Sampling.LogSample.SecondMoments.likelihood_boundary
#check StableHeat.Growth.Sampling.Quadratic.two_boundaries
#check StableHeat.Growth.Sampling.boundary_decay

-- U192 [3335-3342] 直证
-- 按原子与补偿量分别比较系数，再验证有限盒积分恒等式。两个一次项及其组合余项有显式一次、二次上界，完整漂移先合并再积分。
#check StableHeat.Growth.Sampling.jump_exp
#check StableHeat.Growth.Sampling.log_box
#check StableHeat.Growth.Sampling.box_integral
#check StableHeat.Growth.Sampling.jump_and_density
#check StableHeat.Growth.Sampling.log_exp_bound
#check StableHeat.Growth.Sampling.squared_remainders
#check StableHeat.Growth.Sampling.split_drift
#check StableHeat.Growth.Sampling.drift_total
#check StableHeat.Growth.Sampling.Quadratic.joint_mg
#check StableHeat.Growth.Sampling.Quadratic.actual_log_limits
#check StableHeat.Growth.Sampling.Quadratic.GapModel.log_limits
#check StableHeat.Growth.Sampling.Quadratic.center_log_limits
#check StableHeat.Growth.Sampling.Quadratic.markRegion_box
#check StableHeat.Growth.Sampling.Quadratic.signed_mark_integral
#check StableHeat.Growth.Sampling.Quadratic.TerminalIntegral.square_boxes
#check StableHeat.Growth.Sampling.Quadratic.Shield.combined
#check StableHeat.Growth.Sampling.Quadratic.drift_boxes

-- U193 [3359-3363] 直证
-- 先证混合核可积，逐点计算再用 Fubini 得 αr/(pD) 倍空间积分。显式保留两端比较及 Y=0 的情形。
#check StableHeat.Growth.Sampling.mixed_exact
#check StableHeat.Growth.Sampling.major_point
#check StableHeat.Growth.Sampling.major_ae
#check StableHeat.Growth.Sampling.major_regular
#check StableHeat.Growth.Sampling.major_integral
#check StableHeat.Growth.Sampling.cross_chain

-- U194 [3369-3376] 直证
-- 单独积分两项。第一项可取 C=4，第二项保持 I* 乘对数平方积分，并证明该积分有限。
#check StableHeat.Growth.Sampling.damped_square
#check StableHeat.Growth.Sampling.log_scaled
#check StableHeat.Growth.Sampling.log_int
#check StableHeat.Growth.Sampling.dominated_sites
#check StableHeat.Growth.Sampling.v_square_local
#check StableHeat.Growth.Sampling.w_square_local
#check StableHeat.Growth.Sampling.v_square_full
#check StableHeat.Growth.Sampling.w_square_full
#check StableHeat.Growth.Sampling.bracket_estimate
#check StableHeat.Growth.Sampling.Quadratic.box_bracket_limit
#check StableHeat.Growth.Sampling.Quadratic.isometry_via_boxes
#check StableHeat.Growth.Sampling.Quadratic.GapModel.box_variances

-- U195 [3381-3384] 直证
-- 对整个 [8/9,1] 和 w≥0 证明完整三段次序，包括 w=0。
#check StableHeat.Growth.Sampling.residual_bounds
#check StableHeat.Growth.Sampling.exact_residual
#check StableHeat.Growth.Sampling.Quadratic.Shift.combined_like

-- U196 [3398-3401] 直证
-- 只使用漂移率、积分触边等式和两个下尾条件得到 21/10 的系数，然后才与上界比较。
#check StableHeat.Growth.Sampling.RatesOn.total
#check StableHeat.Growth.Sampling.LogSample.boundary_lower
#check StableHeat.Growth.Sampling.LogSample.Good.early
#check StableHeat.Growth.Sampling.Quadratic.center_maxima
#check StableHeat.Growth.Sampling.Quadratic.joint_maxima
#check StableHeat.Growth.Sampling.Quadratic.exceptional_maxima
#check StableHeat.Growth.Sampling.Quadratic.exceptional_decay
#check StableHeat.Growth.Sampling.low_probability
#check StableHeat.Growth.Sampling.LogSample.contact_j
#check StableHeat.Growth.Sampling.Quadratic.two_boundaries
#check StableHeat.Growth.Sampling.boundary_decay

-- U197 [3411-3415] 直证
-- 按固定 y 求时间导数和空间二阶导数，给出含正漂移 ξφ′/2 的缩放等式。
#check StableHeat.Growth.Sampling.coord
#check StableHeat.Growth.Sampling.gen
#check StableHeat.Growth.Sampling.move
#check StableHeat.Growth.Sampling.time_coordinate
#check StableHeat.Growth.Sampling.time_zoom
#check StableHeat.Growth.Sampling.second_zoom
#check StableHeat.Growth.Sampling.heat_zoom
#check StableHeat.Growth.Sampling.screen_move
#check StableHeat.Growth.Sampling.screen_limit
#check StableHeat.Growth.Sampling.three_screen_limits

-- U198 [3439-3442] 定义
-- f₀ 对应 spatial，A_F 对应 genF，分母 F 由谱剖面定理保证为正。
#check StableHeat.Growth.Sampling.spatial
#check StableHeat.Growth.Sampling.genF
#check StableHeat.Growth.Sampling.spatial_smooth
#check StableHeat.Growth.Sampling.spatial_test
#check StableHeat.Growth.Sampling.profile_all_orders
#check StableHeat.Growth.Sampling.spatial_lower
#check StableHeat.Growth.Sampling.spatial_upper

-- U199 [3445-3449] 直证
-- 结合乘积微分、剖面方程和 Gaussian 的生成元公式，逐项验证两个商的相等及其公共值。
#check StableHeat.Growth.Sampling.move_product
#check StableHeat.Growth.Sampling.profile_move
#check StableHeat.Growth.Sampling.conjugate
#check StableHeat.Growth.Sampling.spatial_gen
#check StableHeat.Growth.Sampling.profile_ratio_chain
#check StableHeat.Growth.Sampling.spatial_damping
#check StableHeat.Growth.Sampling.three_decays

-- U200 [3461-3464] 直证
-- 显式展开商的跳跃和热漂移。将 aτw 替成 λ 后得到负协方差，证明两个协方差之和 ≤pΠ(f₀)，再把恢复原系数的代价界为 Π(f₀)I* 乘常数。由此重证 (4.12)。
#check StableHeat.Growth.Sampling.quotient_jump
#check StableHeat.Growth.Sampling.ratioJump
#check StableHeat.Growth.Sampling.ratioJump_eq
#check StableHeat.Growth.Sampling.carrier_heat
#check StableHeat.Growth.Sampling.ry
#check StableHeat.Growth.Sampling.ry_range
#check StableHeat.Growth.Sampling.linear_sites
#check StableHeat.Growth.Sampling.linear_mean
#check StableHeat.Growth.Sampling.covariance_identity
#check StableHeat.Growth.Sampling.covariance_pair
#check StableHeat.Growth.Sampling.restore_point
#check StableHeat.Growth.Sampling.restore_integral
#check StableHeat.Growth.Sampling.gpi_by_covariance
#check StableHeat.Growth.Sampling.error_via_covariance
#check StableHeat.Growth.Sampling.Confining.covariance_damping
#check StableHeat.Growth.Sampling.Quadratic.AtSite.gpi_bound

-- U201 [3475-3478] 直证
-- 保留对数凹性引入的非负修正项及 x log x 的 Jensen 界。用协方差推导得到 c₂=1/4，并有实际路径上的速率识别。
#check StableHeat.Growth.Sampling.weighted_entropy
#check StableHeat.Growth.Sampling.Confining.normalized
#check StableHeat.Growth.Sampling.Confining.moments
#check StableHeat.Growth.Sampling.Confining.log_by_covariance
#check StableHeat.Growth.Sampling.Quadratic.AtSite.log_rate
#check StableHeat.Growth.Sampling.Quadratic.AtSite.gpi_bound
#check StableHeat.Growth.Sampling.Live.active

-- U202 [3500-3509] 直证
-- 在补偿测度 dI_H 下分别证明 Π、log Π 和背景跳幅的平方可积与积分上界。第一项可取 2 倍稳定核常数，第二项可取 4。
#check StableHeat.Growth.Sampling.square_decay
#check StableHeat.Growth.Sampling.square_zoom
#check StableHeat.Growth.Sampling.guard_square
#check StableHeat.Growth.Sampling.old_moment
#check StableHeat.Growth.Sampling.guard_moment
#check StableHeat.Growth.Sampling.Confining.moments
#check StableHeat.Growth.Sampling.dIH
#check StableHeat.Growth.Sampling.under_tilt
#check StableHeat.Growth.Sampling.piBudget
#check StableHeat.Growth.Sampling.MomentAt.physical
#check StableHeat.Growth.Sampling.Confining.pi_squares
#check StableHeat.Growth.Sampling.background_square
#check StableHeat.Growth.Sampling.three_decays
#check StableHeat.Growth.Sampling.profile_all_orders
#check StableHeat.Growth.Sampling.screen_limit
#check StableHeat.Growth.Sampling.three_screen_limits
#check StableHeat.Growth.Sampling.spatial_l2
#check StableHeat.Growth.Sampling.spatial_cutoffs
#check StableHeat.Growth.Sampling.Quadratic.joint_cutoffs

-- U203 [3523-3525] 定义
-- W 由 enlarged 定义。先在正时间证明空间导数联合连续，再沿移动曲线求导，直接验证 W 的半线性方程和初值。
#check StableHeat.Growth.Sampling.broad
#check StableHeat.Growth.Sampling.plusTest
#check StableHeat.Growth.Sampling.enlarged
#check StableHeat.Growth.Sampling.enlarged_initial
#check StableHeat.Growth.Sampling.enlarged_ge
#check StableHeat.Growth.Sampling.joint_slope
#check StableHeat.Growth.Sampling.along_curve
#check StableHeat.Growth.Sampling.magnify_time
#check StableHeat.Growth.Sampling.magnify_laplace
#check StableHeat.Growth.Sampling.enlarged_equation
#check StableHeat.Growth.Sampling.profile_all_orders

-- U204 [3539-3543] 直证
-- 取 A₀=√(12/δ)。验证正时间平移下的初值、接缝的一阶连续性与超解性质，在 s=min(v,1/(4δ)) 启动外部比较，再令平移量趋零。初始尾界和所有 v>0 的两项上界共用常数。
#check StableHeat.Growth.Sampling.normal_kernel
#check StableHeat.Growth.Sampling.normalized_exterior
#check StableHeat.Growth.Sampling.launch_exponent
#check StableHeat.Growth.Sampling.launch_tail
#check StableHeat.Growth.Sampling.interval_distance
#check StableHeat.Growth.Sampling.normalized_wall
#check StableHeat.Growth.Sampling.gaussian_for_all_times
#check StableHeat.Growth.Sampling.advance_initial
#check StableHeat.Growth.Sampling.offsetWall_smooth
#check StableHeat.Growth.Sampling.offsetWall_start
#check StableHeat.Growth.Sampling.shifted_super
#check StableHeat.Growth.Sampling.shifted_sum
#check StableHeat.Growth.Sampling.shifted_exterior
#check StableHeat.Growth.Sampling.all_offsets
#check StableHeat.Growth.Sampling.offset_limit
#check StableHeat.Growth.Sampling.radius_bound
#check StableHeat.Growth.Sampling.width_ratio
#check StableHeat.Growth.Sampling.radius_loss
#check StableHeat.Growth.Sampling.relaxation_by_shift
#check StableHeat.Growth.Sampling.gw_tail

-- U205 [3558-3561] 定义
-- 把两个配对之差写成 W−F 作用于缩放背景，展开 m 的分式。
#check StableHeat.Growth.Sampling.hValue
#check StableHeat.Growth.Sampling.moving_laplace
#check StableHeat.Growth.Sampling.denom
#check StableHeat.Growth.Sampling.ceilingRate
#check StableHeat.Growth.Sampling.lossRate
#check StableHeat.Growth.Sampling.rate_formula
#check StableHeat.Growth.Sampling.Quadratic.quotient_as_test
#check StableHeat.Growth.Sampling.Quadratic.clockQuotient_eq
#check StableHeat.Growth.Sampling.Quadratic.denominator_law

-- U206 [3568-3571] 直证
-- 先由缩放偏微分方程计算中间项，再用反向时钟上的热方程核对首尾相等，保留 r 的精确幂。
#check StableHeat.Growth.Sampling.power_zoom
#check StableHeat.Growth.Sampling.reverse_deriv
#check StableHeat.Growth.Sampling.moving_heat
#check StableHeat.Growth.Sampling.similarity_equation
#check StableHeat.Growth.Sampling.enlarged_equation
#check StableHeat.Growth.Sampling.moving_heat_chain
#check StableHeat.Growth.Sampling.reverse_theta

-- U207 [3577-3581] 直证
-- 先证替换成 λ 的核可积并逐点计算，保留 r_Y 的空间平均，再按时钟测度积分，得到相对漂移两级下界。
#check StableHeat.Growth.Sampling.extra_identity
#check StableHeat.Growth.Sampling.extra_finite
#check StableHeat.Growth.Sampling.ry_range
#check StableHeat.Growth.Sampling.linear_surcharge_site
#check StableHeat.Growth.Sampling.difference_range
#check StableHeat.Growth.Sampling.linear_surcharge_mean
#check StableHeat.Growth.Sampling.spatial_charge_eq
#check StableHeat.Growth.Sampling.surcharge_chain
#check StableHeat.Growth.Sampling.relative_drift_chain
#check StableHeat.Growth.Sampling.Quadratic.Transit.mark_shift
#check StableHeat.Growth.Sampling.Quadratic.before_clock
#check StableHeat.Growth.Sampling.Quadratic.denominator_law
#check StableHeat.Growth.Sampling.no_extra_jump
#check StableHeat.Growth.Sampling.Quadratic.WindowDay.gh_bound

-- U208 [3587-3592] 定义
-- 显式给出 K_b、正部截断和生存因子，验证截断的绝对连续积分形式、指数因子及其乘积漂移下界。
#check StableHeat.Growth.Sampling.price
#check StableHeat.Growth.Sampling.cutoff_formula
#check StableHeat.Growth.Sampling.debit
#check StableHeat.Growth.Sampling.chi
#check StableHeat.Growth.Sampling.survival
#check StableHeat.Growth.Sampling.chi_scalar
#check StableHeat.Growth.Sampling.survival_eq
#check StableHeat.Growth.Sampling.weight_scalar
#check StableHeat.Growth.Sampling.product_bound
#check StableHeat.Growth.Sampling.fade_scalar
#check StableHeat.Growth.Sampling.Quadratic.WeightRule.lift
#check StableHeat.Growth.Sampling.primitive_deriv
#check StableHeat.Growth.Sampling.exp_range
#check StableHeat.Growth.Sampling.decay_integral

-- U209 [3606-3609] 定义
-- 将时间积分写作受限 Lebesgue 测度下的积分，端点零测。对任意概率律验证常数函数的精确均值及其 1/2 极限。
#check StableHeat.Growth.Sampling.days
#check StableHeat.Growth.Sampling.bracketMean
#check StableHeat.Growth.Sampling.days_size
#check StableHeat.Growth.Sampling.window_mass
#check StableHeat.Growth.Sampling.time_fraction
#check StableHeat.Growth.Sampling.window_half
#check StableHeat.Growth.Sampling.quarter_entry

-- U210 [3611-3614] 直证
-- A_u 对应 gate，admitted 为其示性函数。由首次越界、占用积分和平均估计证明下极限至少 1/4，截断常数与 b 无关。
#check StableHeat.Growth.Sampling.gate
#check StableHeat.Growth.Sampling.Windows.admitted
#check StableHeat.Growth.Sampling.Windows.Borel.admitted_meas
#check StableHeat.Growth.Sampling.missed_gate
#check StableHeat.Growth.Sampling.admitted_mass
#check StableHeat.Growth.Sampling.early_sampling
#check StableHeat.Growth.Sampling.entry_bound
#check StableHeat.Growth.Sampling.EntryMass
#check StableHeat.Growth.Sampling.quarter_entry
#check StableHeat.Growth.Sampling.quotient_floor
#check StableHeat.Growth.Sampling.product_floor
#check StableHeat.Growth.Sampling.Quadratic.GatedSpan.reward
#check StableHeat.Growth.Sampling.Quadratic.verified_reward

-- U211 [3623-3628] 直证
-- 先逐路径使用平移积分和 Fubini，按实际观测律积分并除以 ℓ，精确保留期望成本因子，然后以上界 20ℓ 和生存核积分得到结论。
#check StableHeat.Growth.Sampling.translated_total
#check StableHeat.Growth.Sampling.WindowControl.consumed
#check StableHeat.Growth.Sampling.loss_by_bill
#check StableHeat.Growth.Sampling.survival_upper
#check StableHeat.Growth.Sampling.average_bill
#check StableHeat.Growth.Sampling.actual_bill
#check StableHeat.Growth.Sampling.loss_local
#check StableHeat.Growth.Sampling.product_average
#check StableHeat.Growth.Sampling.finite_by_stopping
#check StableHeat.Growth.Sampling.glower_verified

-- U212 [3640-3643] 直证
-- 在入窗事件外置零。对几乎每个抽样中心，先证明截断过程对所有较早事件的条件比较，再用非负拼接和 Fatou 去截断，得到实际第二重测度下的非负上鞅版本。
#check StableHeat.Growth.Sampling.Quadratic.GatedSpan.falling
#check StableHeat.Growth.Sampling.Quadratic.Falling.exhaust
#check StableHeat.Growth.Sampling.Quadratic.killed_eq
#check StableHeat.Growth.Sampling.Quadratic.pi_supermartingale

-- U213 [3646-3649] 直证
-- 从上鞅首尾期望比较推出逐时刻及混合后的平均值界。将指数明确为 (M+C₃K_b)/log b 并证明趋于零。
#check StableHeat.Growth.Sampling.Quadratic.fiber_charge
#check StableHeat.Growth.Sampling.Quadratic.moment_at_time
#check StableHeat.Growth.Sampling.moment_by_stopping
#check StableHeat.Growth.Sampling.price_little_o
#check StableHeat.Growth.Sampling.Quadratic.moment_over_days
#check StableHeat.Growth.Sampling.tails_power

-- U214 [3653-3656] 直证
-- 在真实路径上，保留事件的两个阈值与指标函数逐项相等，丢弃的两部分受一阶矩及指数尾界控制。
#check StableHeat.Growth.Sampling.accepted
#check StableHeat.Growth.Sampling.Live.event_eq
#check StableHeat.Growth.Sampling.discarded_slice
#check StableHeat.Growth.Sampling.retention_by_stopping
#check StableHeat.Growth.Sampling.retained_liminf
#check StableHeat.Growth.Sampling.tails_small
#check StableHeat.Growth.Sampling.Live.small_upper
#check StableHeat.Growth.Sampling.retention_by_density

-- U215 [3663-3667] 直证
-- 缩放测度的 Radon–Nikodym 导数为 F(ξ)·(f−g)/(Df)，含零密度约定。在第二次换测度下，对退出前几乎所有时刻成立。
#check StableHeat.Growth.Sampling.relative_mass
#check StableHeat.Growth.Sampling.ratio_zero
#check StableHeat.Growth.Sampling.rn_real
#check StableHeat.Growth.Sampling.under_second_law
#check StableHeat.Growth.Sampling.Confining.density_result

-- U216 [3672-3677] 直证
-- 三个不等式保留真实密度导数的 α 次幂积分。证分母为正，Π 与 X̄ 的积分逐项换元，Jensen 的中间负幂矩和两个指数也在同一测度下验证。
#check StableHeat.Growth.Sampling.density_chain
#check StableHeat.Growth.Sampling.Confining.jensen_exact
#check StableHeat.Growth.Sampling.Confining.density_result
#check StableHeat.Growth.Sampling.under_second_law
#check StableHeat.Growth.Sampling.DensityResult.cost
#check StableHeat.Growth.Sampling.Live.price_by_density
#check StableHeat.Growth.Sampling.retention_by_density

-- U217 [3684-3686] 直证
-- a 取原稿的 8/9。对任意慢增长反例，先固定 b 得到 κ 乘显式幂函数不超过 20，再以幂函数发散排除。全程使用同一对解及噪声。
#check StableHeat.Growth.Sampling.both_window_bounds
#check StableHeat.Growth.Sampling.lastPower
#check StableHeat.Growth.Sampling.last_bound
#check StableHeat.Growth.Sampling.fixed_cost_limit
#check StableHeat.Growth.Sampling.last_diverges
#check StableHeat.Growth.Sampling.one_interval_by_stopping
#check StableHeat.Statement.gain_by_stopping
#check StableHeat.Growth.Sampling.choose_delta
#check StableHeat.Growth.Sampling.interval_by_stopping
#check StableHeat.Growth.Sampling.depth_steps
#check StableHeat.Growth.Sampling.integer_gain
#check StableHeat.Statement.gain_at_each_integer
#check Manuscript.lemma41_by_integers

-- U218 [3713-3716] 直证
-- 统一常数在网格长度、概率空间和初态之前选取。成功事件要求闭区间内所有实数时刻同时满足下界。
#check StableHeat.Statement.multi_by_sampling
#check StableHeat.Growth.multi_by_sampling
#check StableHeat.Statement.multi_by_stopping
#check StableHeat.Growth.multi_by_stopping
#check Manuscript.lemma42_by_stopping

-- U219 [3727-3730] 定义
-- h_j 用 grid j 表示，t_j 用 epoch J j 表示。保留中心 ξ，取零得到本文两个量。π 用质量差归一化的超额测度 excessLaw 实现。
#check StableHeat.Growth.scaleBackground
#check StableHeat.Growth.background_formula
#check StableHeat.Growth.radiusRatio
#check StableHeat.Growth.Dyadic.radius_formula
#check StableHeat.Growth.excessLaw
#check StableHeat.Growth.epoch_step
#check StableHeat.Growth.epoch_cover

-- U220 [3739-3742] 定义
-- 由热半群与窗口高斯函数定义 f，展开 D 的指数，证明对角时刻的值与 A_j 一致。卷积界由 screen_init 给出。
#check StableHeat.Growth.Dyadic.profile
#check StableHeat.Growth.Dyadic.profile_formula
#check StableHeat.Growth.Dyadic.screen_reading
#check StableHeat.Growth.Dyadic.screen_start
#check StableHeat.Growth.screen_init
#check StableHeat.Growth.Dyadic.screen_terminal
#check StableHeat.Growth.Dyadic.terminal_formula

-- U221 [3746-3752] 直证
-- 对两组联合指数取常数扰动的差商，得到质量乘指数的增量。转到 Q 后把速率写成原式，显式证明 D 和 M 的左极限及分母正性。
#check StableHeat.Growth.Dyadic.mass_formula
#check StableHeat.Growth.Dyadic.rate_identity
#check StableHeat.Growth.Dyadic.interaction
#check StableHeat.Growth.Dyadic.screen_left
#check StableHeat.Growth.Dyadic.uniform_left
#check StableHeat.Growth.Dyadic.screen_rate

-- U222 [3762-3764] 直证
-- 漂移界常数可取 1。双倍参数给出可预测二次变差率，非负且上界常数可取 4。证明扣除漂移后的过程为平方可积鞅，及其平方扣除变差后的鞅性质。
#check StableHeat.Growth.Dyadic.screen_cap
#check StableHeat.Growth.Dyadic.screen_bracket_bounds
#check StableHeat.Growth.Dyadic.bracket_formula
#check StableHeat.Growth.Dyadic.bracket_paths
#check StableHeat.Growth.Dyadic.screen_martingale
#check StableHeat.Growth.Dyadic.Signal.square_martingale
#check StableHeat.Growth.Dyadic.Signal.bracket_law
#check StableHeat.Growth.Dyadic.second_on_clock
#check StableHeat.Growth.Dyadic.wave_by_bracket

-- U223 [3772-3776] 直证
-- B_j 是从零出发的实际鞅部分在 t_j 的值。先投影到较早时刻，再用加权柯西不等式。两步界用常数 4，前缀二阶矩界用常数 32。
#check StableHeat.Growth.Dyadic.endNoise
#check StableHeat.Growth.Dyadic.end_noise_mean
#check StableHeat.Growth.Dyadic.Wave.cross
#check StableHeat.Growth.Dyadic.covariance
#check StableHeat.Growth.Dyadic.prefix_variance
#check StableHeat.Growth.Dyadic.cross_time

-- U224 [3780-3784] 直证
-- 原式中 η 对应 δ。全部前缀共用同一个好事件，漂移系数取 1，常数项为 C 加 cushion δ。再结合 R_j 的控制给出例外尺度数。
#check StableHeat.Growth.Dyadic.lower_prefix
#check StableHeat.Growth.Dyadic.screen_expense
#check StableHeat.Growth.Dyadic.sum_deficits
#check StableHeat.Growth.Share.exceptional_by_bracket
#check StableHeat.Growth.bad_by_bracket
#check StableHeat.Growth.deficit_large
#check StableHeat.Growth.deficit_slope
#check StableHeat.Growth.price_bad
#check StableHeat.Growth.exact_count_bound
#check StableHeat.Growth.exact_exception_cost

-- U225 [3793-3796] 直证
-- 在归一化之前先验证二次矩输运。缩放后指数 j−i 用实数减法表示，避免自然数截断。另验证均值、二阶矩、准确协方差和前缀方差上界 15k。
#check StableHeat.Growth.PinnedLaw.transport2
#check StableHeat.Growth.Dyadic.radius_cond
#check StableHeat.Growth.Dyadic.radius_moments
#check StableHeat.Growth.Dyadic.radius_cov
#check StableHeat.Growth.Dyadic.radius_variance
#check StableHeat.Growth.PinnedLaw.radius_prefix
#check StableHeat.Growth.PinnedLaw.mean2
#check StableHeat.Growth.PinnedLaw.mean4
#check StableHeat.Growth.PinnedLaw.cross2
#check StableHeat.Growth.PinnedLaw.centered

-- U226 [3850-3853] 定义
-- Lean 数组下标 i 对应正文的 j=i+1。显式核对截断增量 W 和条件均值。好尺度上的下界 4 来自对条件律重启后的单区间停时证明。
#check StableHeat.Restart.prize
#check StableHeat.Restart.prediction
#check StableHeat.Restart.rewards
#check StableHeat.Restart.interval_rule_by_stopping
#check StableHeat.Restart.mean_on_good
#check StableHeat.Restart.floor_at
#check StableHeat.Restart.prize_moment
#check StableHeat.Restart.step_units
#check StableHeat.Restart.epoch_height
#check StableHeat.Restart.mean_from_ratio
#check StableHeat.Restart.Zoom.mean_by_ratio
#check StableHeat.Restart.Zoom.gain_given_info
#check StableHeat.Restart.epoch_conditional_law

-- U227 [3858-3862] 直证
-- logFall 对闭区间上的全体实数时刻取上确界。由右连续性化为可数事件，证明条件概率上界，随后积分得到无条件界。
#check StableHeat.Growth.logFall
#check StableHeat.Growth.logFall_gt
#check StableHeat.Growth.Share.down_conditional
#check StableHeat.Restart.drop_at
#check StableHeat.Restart.drop_probability

-- U228 [3870-3875] 直证
-- 倒序鞅差采用 W 减条件均值，和的下标用 Ico i k。两个好事件各自的失败概率不超过 1/50，共用同一个常数 commonCost。
#check StableHeat.Restart.reward_diff
#check StableHeat.Restart.reward_orthogonal
#check StableHeat.Restart.reward_square
#check StableHeat.Restart.rewards_all
#check StableHeat.Restart.drops_all
#check StableHeat.Restart.both_bounds

-- U229 [3887-3892] 直证
-- 按正文取严格大于 i 的第一个达到阈值的 k，未达到则取 J。一次穿越额外花费 5。log_chain 在同一个 k 上给出全部三步比较。
#check StableHeat.Restart.least_crossing
#check StableHeat.Restart.FirstAbove.base
#check StableHeat.Restart.FirstAbove.gain
#check StableHeat.Restart.sum_height
#check StableHeat.Restart.log_chain
#check StableHeat.Restart.all_heights

-- U230 [3896-3900] 直证
-- 将网格上的 6δ 与单区间的 δ 合并。三步比较保留系数 7 和 2 的负 β 次幂。对时间零和 J=0 也适用，所得连续时间事件的失败概率至多为 4/50。
#check StableHeat.Restart.path_chain
#check StableHeat.Restart.find_scale
#check StableHeat.Restart.full_climb
#check StableHeat.Restart.path_by_stopping
#check StableHeat.Growth.multi_by_stopping
#check StableHeat.Statement.multi_by_stopping
#check StableHeat.Restart.strict_slack
#check Manuscript.lemma42_by_stopping

-- U231 [3911-3913] 直证
-- 以过去事件验证补偿鞅。左侧状态在时间积分中可取当前状态。证明当左侧状态对非负测试的积分为正时，漂移严格为负。另核对分枝指数误差除以初态质量尺度后的两种极限顺序。
#check StableHeat.Cut.Laplace.leftDrift
#check StableHeat.Cut.Laplace.compensated_martingale
#check StableHeat.Cut.Laplace.cutoff_drift
#check StableHeat.Cut.strict_ψ
#check StableHeat.Cut.gap_on_support
#check StableHeat.Cut.negative_left_drift
#check StableHeat.Cut.mixed_vanishes
#check StableHeat.Cut.two_orders

-- U232 [3943-3945] 直证
-- 逐尺度估计加入原子后的代价增量，几何级数不超过 2，给出显式上界 2 B λ。
#check StableHeat.Cut.bill_place
#check StableHeat.Cut.atom_series
#check StableHeat.Cut.atom_charge
#check StableHeat.Cut.compact_place
#check StableHeat.Cut.recenter_mass
#check StableHeat.Cut.recenter_place
#check StableHeat.Cut.compact_recenter
#check StableHeat.Cut.ledger_recenter
#check StableHeat.Cut.closed_centered_tests

-- U233 [3979-3981] 直证
-- 对变化的初态，先用热核的时空 L¹ 收敛控制随机场差距。在所有整数时间区间上，对两条密度和同一泊松噪声联合取子列。用闭正锥、右连续性保留顺序，连续投影给出质量差在时间 L¹ 中的分布收敛。另证质量路径距离期望趋零的推导。
#check StableHeat.Cut.WindowLimit.project_cont
#check StableHeat.Cut.WindowLimit.mass_path_stability
#check StableHeat.Cut.WindowLimit.cutMass_ae
#check StableHeat.Cut.WindowLimit.limit_ae
#check StableHeat.Cut.WindowLimit.track_both
#check StableHeat.Cut.WindowLimit.path_tendsto
#check StableHeat.Cut.WindowLimit.path_subseq
#check StableHeat.Joint.Run.twin
#check StableHeat.Cut.failing_cutoffs
#check StableHeat.Cut.centered_subseq
#check StableHeat.Cut.undo_limit
#check StableHeat.Cut.undo_pair
#check StableHeat.Joint.heat_l1
#check StableHeat.Joint.initial_l1
#check StableHeat.Joint.vanish_under_moving_bound
#check StableHeat.Cut.density_stability
#check StableHeat.Joint.spacetime_stability
#check StableHeat.Joint.Run.strong_varying
#check StableHeat.Joint.tracks_noise
#check StableHeat.Joint.Run.tracks_sequence
#check StableHeat.Joint.tracks_two_fields
#check StableHeat.Joint.changing_law
#check StableHeat.Joint.changing_subseq
#check StableHeat.Joint.closed_strip_order
#check StableHeat.Joint.strip_order_limit
#check StableHeat.Joint.order_on_strip
#check StableHeat.Joint.moving_order
#check StableHeat.Joint.moving_twin
#check StableHeat.Cut.WindowLimit.projectPair_cont
#check StableHeat.Cut.WindowLimit.start_projection
#check StableHeat.Cut.WindowLimit.end_projection
#check StableHeat.Cut.WindowLimit.moving_path

-- U234 [3989-3994] 定义
-- 按原式对紧区间取下确界。移动平均到一致范数的 Lipschitz 常数为 1/r，故事件开；时刻 T+r 的信息已足以给出等价事件。
#check StableHeat.Cut.WindowLimit.avg
#check StableHeat.Cut.WindowLimit.margin
#check StableHeat.Cut.WindowLimit.good
#check StableHeat.Cut.WindowLimit.averageMap_lipschitz
#check StableHeat.Cut.WindowLimit.good_open
#check StableHeat.Cut.WindowLimit.good_past
#check StableHeat.Cut.WindowLimit.margin_attained
#check StableHeat.Cut.WindowLimit.good_iff
#check StableHeat.Cut.WindowLimit.margin_lipschitz

-- U235 [3998-4002] 直证
-- 原系数与末段积分的换测度等式。把末段积分取正部，得到在整个 L¹ 空间连续且在非负路径上值不变的函数。对开集限制测度证明端点加权的下极限不等式，再用 mₙ→m 消去归一化因子。
#check StableHeat.Cut.WindowLimit.cut_identity
#check StableHeat.Cut.WindowLimit.terminal_cont
#check StableHeat.Cut.WindowLimit.terminal_eq
#check StableHeat.Cut.WindowLimit.law_identity
#check StableHeat.Cut.WindowLimit.tail_portmanteau
#check StableHeat.Cut.WindowLimit.open_lower
#check StableHeat.Cut.WindowLimit.average_identity
#check StableHeat.Cut.WindowLimit.weighted_cut
#check StableHeat.Cut.WindowLimit.open_at_half

-- U236 [4021-4029] 直证
-- 有界停时 τ 平移后仍可作可选抽样。随机区间上的质量积分期望恰为 rm。按可预测区间截取补偿积分，给出终点估计及极大弱型界。对闭区间上确界证明原式整条链，常数可取 3(1+4^α/(α−1))。
#check StableHeat.Cut.ShortDip.shifted_mean
#check StableHeat.Cut.ShortDip.stopped_volume
#check StableHeat.Cut.ShortDip.wage_stopped
#check StableHeat.Cut.ShortDip.stopped_cost
#check StableHeat.Cut.ShortDip.endpoint_estimate
#check StableHeat.Cut.ShortDip.max_tail
#check StableHeat.Cut.ShortDip.real_oscillation
#check StableHeat.Cut.ShortDip.smallEnd_read
#check StableHeat.Cut.ShortDip.short_dip
#check StableHeat.Cut.ShortDip.dip_exact
#check StableHeat.Cut.ShortDip.fullSwing_eq
#check StableHeat.Cut.ShortDip.shortEnd_eq
#check StableHeat.Cut.ShortDip.debut_swing
#check StableHeat.Cut.ShortDip.shortEnd_version
#check StableHeat.Cut.ShortDip.exact_short_price
#check StableHeat.Cut.ShortDip.instant_price

-- U237 [4033-4039] 直证
-- 首次跌破时刻用右连续性和可数网格表示，取端点后的接触不等式给出错失下探时的振荡下界。代入有界停时估计及 m≥c ε^p，以 p(1/α−1)=−1/α 化简，得到两级误差。
#check StableHeat.Cut.ShortDip.entry_exact
#check StableHeat.Cut.ShortDip.entry_touches
#check StableHeat.Cut.ShortDip.dip_bounded
#check StableHeat.Cut.ShortDip.missed_dip
#check StableHeat.Cut.ShortDip.loss_bound
#check StableHeat.Cut.ShortDip.balance
#check StableHeat.Cut.ShortDip.penalty_bound
#check StableHeat.Cut.ShortDip.survival
#check StableHeat.Cut.ShortDip.detect_first_drop

-- U238 [4042-4045] 直证
-- 固定平均半径时先对截断序列取下极限。利用单调性和端点右连续性，再令半径趋于零，排除跨过 T₀ 的区间造成损失，得到至少 9/10 的下极限和最终 4/5 保证。
#check StableHeat.Cut.WindowLimit.eventual_good
#check StableHeat.Cut.WindowLimit.limit_windows
#check StableHeat.Cut.WindowLimit.open_lower
#check StableHeat.Cut.ShortDip.fixed_radius
#check StableHeat.Cut.ShortDip.penalty_limit
#check StableHeat.Cut.ShortDip.vanishing_radius
#check StableHeat.Cut.ShortDip.survives
#check StableHeat.Cut.WindowLimit.open_at_half
#check StableHeat.Cut.ShortDip.transfer
#check StableHeat.Cut.uniform_path
#check StableHeat.Cut.growth_from_windows
#check StableHeat.Cut.growth_by_stopping
#check StableHeat.Selection.Randomized.uniform_envelope_by_stopping
#check Manuscript.proposition43_by_stopping

-- U239 [4058-4060] 直证
-- 分离解具有共同驱动和相同分布，时间区间上的不同概率积分等于分离时长的期望，严格为正。另以联合极限构造两解，显式检查平移前后的共同驱动。
#check StableHeat.Cut.Concentration.positive_duration
#check StableHeat.Cut.Concentration.separation_by_stopping
#check Manuscript.proposition44_by_stopping
#check StableHeat.Cut.Ranked.gap_with_estimates
#check Manuscript.Mesh.Coupled.positive_duration
#check Manuscript.Mesh.Coupled.separation
#check Manuscript.proposition44_by_joint_limit

-- U240 [4065-4067] 定义
-- 对截断解的总质量在 [1,3] 上积分，验证面积变量的可测性与时空密度写法。严格递减的截断、选择规则和所有尺度的估计可同时选取。
#check StableHeat.Area.area
#check StableHeat.Area.cutoff
#check StableHeat.Area.mcutoff
#check StableHeat.Area.area_eq
#check StableHeat.Area.area_field
#check StableHeat.Cut.Ranked.fineRow
#check StableHeat.Cut.Ranked.prescribed_cutoffs
#check StableHeat.Cut.Ranked.no_cauchy_sequence

-- U241 [4128-4131] 直证
-- 系数差的 α 次幂不超过有序密度之差，逐层验证可积性。左极限与当前质量在时间积分中相同，右侧的期望恰为 t_* m_i。
#check StableHeat.Cut.gapRoot
#check StableHeat.Cut.Couple.jump_bound
#check StableHeat.Cut.Concentration.gap_power_cost
#check StableHeat.Cut.Concentration.left_amount_ae
#check StableHeat.Cut.Concentration.integrated_gap_power
#check StableHeat.Cut.Concentration.gap_integral
#check StableHeat.Cut.Concentration.point_bound
#check StableHeat.Cut.Concentration.cut_gap_power

-- U242 [4134-4137] 直证
-- 取零起始停时，从极大弱型尾界得到 u≥2m 时的普通尾界；用分层积分推得倾斜概率等式及 K≥2m 时的界，常数为 8^α(1+1/(α−1))。
#check StableHeat.Cut.Concentration.ordinary_tail
#check Manuscript.Mesh.excess_layer
#check StableHeat.Cut.Concentration.integrate_tail
#check StableHeat.Cut.Concentration.power_tail
#check StableHeat.Cut.Concentration.threshold
#check StableHeat.Cut.Concentration.cut_gap_maximal
#check StableHeat.Cut.Concentration.centered_gap_value
#check StableHeat.Cut.Concentration.rain_tail
#check StableHeat.Cut.Concentration.tilted
#check StableHeat.Cut.Concentration.single

-- U243 [4171-4174] 直证
-- 以两次实际候选的编号为指标，在第二个时刻已知的短时距离类上，条件乘积由当时第一条路径质量乘第二个起始质量再乘 e 控制。离开时刻采用严格不等式，允许立即停，类外取零。同时证明两鞅在有限区间上有界变差，与任意连续路径的交叉变差为零。
#check StableHeat.Cut.Concentration.pair_exit_exact
#check StableHeat.Cut.Concentration.pair_supermartingale
#check StableHeat.Cut.Concentration.short_conditional
#check StableHeat.Cut.Ranked.exit_insert
#check StableHeat.Cut.Ranked.tested_insert
#check StableHeat.Cut.Ranked.product_bound
#check StableHeat.Cut.Ranked.short_conditional
#check StableHeat.Cut.Ranked.early_at_arrival
#check StableHeat.Cut.Ranked.short_literal
#check StableHeat.Cut.Concentration.stopped_pair
#check StableHeat.Cut.Concentration.pure_jump_noise
#check StableHeat.Cut.Concentration.bounded_path_variation
#check StableHeat.Cut.Concentration.zero_with_continuous
#check StableHeat.Cut.Concentration.all_ages_disjoint
#check StableHeat.Cut.Concentration.rates_before
#check StableHeat.Cut.Concentration.shifted_components
#check StableHeat.Cut.Concentration.net_integral_cond
#check StableHeat.Cut.Concentration.clip_by_drift
#check StableHeat.Cut.Concentration.bond_step_drift
#check StableHeat.Cut.Concentration.pair_budget
#check StableHeat.Cut.Concentration.live_comparison
#check StableHeat.Cut.Concentration.surviving_product

-- U244 [4183-4188] 直证
-- 在同一完备化滤过上条件化原来的联合成功指示函数。两步界逐项成立，系数分别为 8τᵣ^(−β)/(3c_*²) 和该数乘 e。用所有实数年龄定义成功事件，分别在实际时刻和截到2的时刻证明。
#check StableHeat.Cut.Concentration.conditional_chain
#check StableHeat.Cut.Concentration.tested_by_exit
#check StableHeat.Cut.Ranked.short_bound
#check StableHeat.Cut.Ranked.condition_success
#check StableHeat.Cut.Ranked.short_conditional
#check StableHeat.Cut.Ranked.conditional_actual_pair
#check StableHeat.Cut.Ranked.short_literal
#check StableHeat.Cut.Ranked.early_at_arrival
#check StableHeat.Cut.Ranked.late_at_arrival
#check StableHeat.Cut.Ranked.two_cases_at_arrival
#check StableHeat.Cut.Ranked.all_literal
#check StableHeat.Cut.Concentration.lenses_alive
#check StableHeat.Cut.Concentration.two_curves_pause

-- U245 [4205-4212] 直证
-- 第二个时刻截在 2，终点质量在未接受时取零。先对任意历史事件证明两侧积分相等，再转成条件期望，得到两个等号，涵盖第二时刻晚于第一终点的情形。同时保留sⱼ处的成功条件界，避免在候选不存在时混同时刻。
#check StableHeat.Cut.Ranked.stop_known
#check StableHeat.Cut.Ranked.class_known
#check StableHeat.Cut.Ranked.optional_pair
#check StableHeat.Cut.Ranked.finished_int
#check StableHeat.Cut.Ranked.at_stop
#check StableHeat.Cut.Ranked.optional_indicator
#check StableHeat.Cut.Ranked.optional_chain
#check StableHeat.Cut.Ranked.optional_for_sum
#check StableHeat.Cut.Ranked.all_histories
#check StableHeat.Cut.Ranked.all_arrivals
#check StableHeat.Cut.Ranked.all_literal

-- U246 [4216-4223] 直证
-- 先在同一完备化滤过上对式 (4.23) 积分并用上一式代换。对所有 j>i 求和，以半径 2r 和编号单射应用打包界，得到 K·4^B r^B。给出交换积分与和所需的可积性、两步不等式以及每个编号的终点质量期望等式。以全部实数年龄的成功指示函数直接定义计数，另验其平方可积和完整二阶矩链。
#check StableHeat.Cut.Ranked.all_simultaneous
#check StableHeat.Cut.Ranked.one_class
#check StableHeat.Cut.Ranked.selected_near
#check StableHeat.Cut.Ranked.row_bound
#check StableHeat.Cut.Ranked.weighted_sum
#check StableHeat.Cut.Ranked.later_sum
#check StableHeat.Cut.Ranked.paid_mean
#check StableHeat.Cut.Ranked.paid_conditional
#check StableHeat.Cut.Ranked.single_conditional
#check StableHeat.Cut.Ranked.paid_mean_by_conditioning
#check StableHeat.Cut.Ranked.paid_sum
#check StableHeat.Cut.Ranked.one_dyadic_row
#check StableHeat.Cut.Ranked.sum_classes
#check StableHeat.Cut.Ranked.ranked_second
#check StableHeat.Cut.Ranked.second_by_ranks
#check StableHeat.Cut.Ranked.literal_second

-- U247 [4238-4240] 直证
-- 在年龄区间 [1/2,3/4] 上积分，利用其他时刻同号，得到精确常数。对所有候选编号同时成立，改动不改变相应成功事件。逐项检验只有一个标记被替换，比较路径在变换下完全相同。
#check StableHeat.Cut.Concentration.interval_mass
#check StableHeat.Cut.Concentration.area_branches
#check StableHeat.Cut.Concentration.area_replace
#check StableHeat.Cut.Concentration.rank_displaced
#check StableHeat.Cut.Concentration.rank_invariant
#check StableHeat.Cut.Ranked.displacement_eq
#check StableHeat.Cut.Ranked.displacement_all
#check StableHeat.Cut.Ranked.unchanged_at_rank
#check StableHeat.Cut.Ranked.literal_stable
#check StableHeat.Cut.Ranked.stable_by_real_ages
#check StableHeat.Cut.Ranked.estimates_for_one_row

-- U248 [4253-4255] 直证
-- 分别对每个编号使用保测对合。大跳配置上的可测量在变换下不变，逐项相加后由 Cauchy–Schwarz 得最后一项，常数为二阶矩上界平方根的两倍。另证任意趋零正序列上面积均非依概率柯西。补验所有正阈值趋零的L¹逼近，并把实数年龄定义的计数代入同一不等式链。
#check StableHeat.Selection.Randomized.T_preserving
#check StableHeat.Selection.Randomized.T_involution
#check StableHeat.Cut.Concentration.invisible
#check StableHeat.Cut.Concentration.split_rankwise
#check StableHeat.Cut.Ranked.second_by_ranks
#check StableHeat.Cut.Ranked.deviation_chain
#check StableHeat.Cut.Concentration.coarse_L1
#check StableHeat.Cut.Ranked.uniform_avoidance
#check StableHeat.Cut.Ranked.area_fatou
#check StableHeat.Cut.Ranked.no_probability_limit
#check StableHeat.Cut.Ranked.no_cauchy_sequence
#check StableHeat.Cut.Ranked.literal_count_eq
#check StableHeat.Cut.Ranked.literal_integrable
#check StableHeat.Cut.Ranked.literal_deviation
#check StableHeat.Cut.Ranked.RowEstimates.lower
#check StableHeat.Cut.Ranked.estimates_at_scale
#check StableHeat.Cut.Ranked.separate_rows
#check StableHeat.Cut.Ranked.no_limit_by_rows
#check StableHeat.Cut.Ranked.gap_with_estimates
#check StableHeat.Selection.Randomized.T_by_conditioning
#check StableHeat.Cut.Concentration.large_factor
#check StableHeat.Cut.Concentration.large_L1
#check StableHeat.Cut.Concentration.large_approx
#check StableHeat.Cut.Concentration.split_given_invariance

-- U249 [4271-4274] 直证
-- 从任意趋零正序列抽出两子列，联合抽取所有整数时域的场和噪声。通过共同过去的独立性与完备化重构两个解，以 1-Lipschitz 面积泛函传递闭集下界，最后将差移入 [1,3] 上的时间积分。明确给出使初态在选取窗口中质量为正的平移，逐项传递噪声、积分、方程和质量差。
#check StableHeat.Cut.Ranked.separated_subsequences
#check Manuscript.Mesh.Coupled.coupled_extract
#check Manuscript.Mesh.Coupled.CoupledLaw.independent
#check Manuscript.Mesh.Coupled.CoupledLaw.solutions
#check Manuscript.Mesh.Coupled.amount_lip
#check Manuscript.Mesh.Coupled.CoupledLaw.closed_gap
#check Manuscript.Mesh.Coupled.CoupledLaw.area_gap
#check Manuscript.Mesh.Coupled.difference_area
#check Manuscript.Mesh.Coupled.signed_gap
#check Manuscript.Mesh.Coupled.separation
#check StableHeat.Cut.Ranked.gap_with_estimates
#check Manuscript.Mesh.Coupled.signed_gap_in_box
#check Manuscript.Mesh.Coupled.signed_gap_translated
#check StableHeat.Spatial.positive_box
#check StableHeat.Spatial.move_integral
#check StableHeat.Spatial.move_solution
#check StableHeat.Spatial.pair_spatial
#check StableHeat.Spatial.integral_gap

#print axioms Manuscript.main_by_ordered_limits
#print axioms Manuscript.main_by_conditioning
#print axioms Manuscript.main_by_stopping
#print axioms Manuscript.main_by_joint_limit
#print axioms Manuscript.all_by_ordered_limits
#print axioms Manuscript.all_by_conditioning
#print axioms Manuscript.all_by_stopping
#print axioms Manuscript.all_by_joint_limit
#print axioms Manuscript.Mesh.actual_excess
#print axioms Manuscript.Mesh.supremum_coefficient
#print axioms Manuscript.Replacement.identity
#print axioms Manuscript.Replacement.corrected
#print axioms Manuscript.Replacement.counterexample
#print axioms Manuscript.refutation
#print axioms Manuscript.verified
#print axioms Manuscript.check_manuscript
#print axioms Manuscript.main_by_fixed_tests
#print axioms Manuscript.all_by_fixed_tests
#print axioms Manuscript.full_check
#print axioms Manuscript.Replacement.not_one
#print axioms Manuscript.Replacement.factor_four
#print axioms Manuscript.Replacement.varying_spaces
#print axioms Manuscript.checked
