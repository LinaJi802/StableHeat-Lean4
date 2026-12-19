import checks.MassDownside

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open StableHeat.SPDE StableHeat.Poisson StableHeat.Counting StableHeat.Joint
open StableHeat.SPDE.Dynkin StableHeat.Levy
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d T s t v r h δ ε k c b x y z L : ℝ} {μ : SPDE.State} {u : SPDE.Density Ω}
  {R : Rain a P ℱ} {N : Noise a P ℱ} {F : Poisson.Field Ω} {E B : Set Ω} {w : Ω}
  {τ : Ω → ℝ} {X Y U V : Ω → ℝ} {I J K M : ℝ → Ω → ℝ} {φ : ℝ → ℝ}
variable [IsProbabilityMeasure P]

def earlyTime (T : ℝ) := 399/400 * T

def sigma (a d T : ℝ) (μ : SPDE.State) := √(Cut.err a d * T * mass μ)

/-- Short enough to keep the probability of an exceptional mass path small. -/
structure ShortWindow (a : ℝ) (μ : SPDE.State) (T : ℝ) : Prop where
  range : a ∈ Ioo (1:ℝ) 2
  initial : μ ≠ 0
  time : T ∈ Ioc (0:ℝ) 1
  small : risk a μ T ≤ 1/4096

variable (H : ShortWindow a μ T)
include H

lemma early_mem : earlyTime T ∈ Ioo (0:ℝ) T := by
  unfold earlyTime
  constructor <;> linarith only [H.time.1]

lemma sigma_pos (hd : 0 < d) : 0 < sigma a d T μ :=
  Real.sqrt_pos.mpr (mul_pos (mul_pos (Cut.err_pos H.range hd) H.time.1) (Mix.mass_pos H.initial))

lemma sigma_sq (hd : 0 < d) : sigma a d T μ ^ 2 = Cut.err a d * T * mass μ :=
  Real.sq_sqrt (mul_nonneg (mul_nonneg (Cut.err_pos H.range hd).le H.time.1.le) (mass_nn _))

lemma early_variance (hd : 0 < d) :
    Cut.err a d * earlyTime T * mass μ = 399/400 * sigma a d T μ ^ 2 := by
  rw [sigma_sq H hd,earlyTime]
  ring

lemma variance_margin (hd : 0 < d) :
    2 * (2/3 * sigma a d T μ)^2 ≤ Cut.err a d * (earlyTime T - 0) * mass μ ∧
    2 * (sigma a d T μ/30)^2 ≤ Cut.err a d * (T - earlyTime T) * mass μ := by
  rw [sub_zero,early_variance H hd,mul_sub,sub_mul,early_variance H hd,← sigma_sq H hd]
  constructor <;> nlinarith only [sq_nonneg (sigma a d T μ)]

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.earlyTime
#print axioms Manuscript.Mesh.sigma
#print axioms Manuscript.Mesh.ShortWindow
#print axioms Manuscript.Mesh.early_mem
#print axioms Manuscript.Mesh.sigma_pos
#print axioms Manuscript.Mesh.sigma_sq
#print axioms Manuscript.Mesh.early_variance
#print axioms Manuscript.Mesh.variance_margin

