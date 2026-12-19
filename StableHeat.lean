import StableHeat.Counting.Main
import StableHeat.Gap
import StableHeat.HalfLine.Witness
import StableHeat.Paper.Main
import StableHeat.Pointwise.Physical
import StableHeat.Randomized.Growth
import StableHeat.Recode.Main
import StableHeat.Statement.Main
import StableHeat.Statement.JumpMass
import StableHeat.Statement.Regularization
import StableHeat.Statement.Multi
import StableHeat.Statement.CutFlow
import StableHeat.Statement.JumpIntensity
import StableHeat.Statement.Classification
import StableHeat.Statement.DensityLaw
import StableHeat.Statement.PointLaw
import StableHeat.Statement.Marginal
import StableHeat.Statement.Comparison
import StableHeat.Statement.Mixing
import StableHeat.Statement.Screening
import StableHeat.Statement.WeakLp

/-!
# A sharp threshold for the stable stochastic heat equation

Start with `StableHeat.Statement.main` for Theorem 1.2 written using the
explicit kernel, the Gaussian variational formula and the independently
constructed integral in `StableHeat.HalfLine.WeakEquation`. The existence
and uniqueness of that integral are in
`StableHeat.HalfLine.DensityPath.cadlag_integral`.

The equivalent version with any càdlàg version of the integral appears
in `StableHeat.HalfLine.main`. For the precise classification and the two
solutions on one noise space see `StableHeat.HalfLine.classification` and
`StableHeat.HalfLine.witness`. The law of the driving Poisson counts is given
in `StableHeat.HalfLine.Rain`. The integrals use convergence in probability.

For the finite-interval version, see `StableHeat.Statement.EquationOn`,
`StableHeat.Statement.gain` and `StableHeat.Statement.multi`.

For the real-time formulation and the equivalent conditional Laplace
description, see `StableHeat.Counting.main`, `StableHeat.Counting.equivalence`
and `StableHeat.Paper.weakSolution_iff`. The cutoff construction and the
failure of the Cauchy criterion appear in `StableHeat.Counting.regularization`
and `StableHeat.Area.non_cauchy`. The Gaussian variational problem and
the certified enclosure are in `StableHeat.spectral`, `StableHeat.Gap.mix`,
`StableHeat.certificate` and `StableHeat.threshold`.
-/
