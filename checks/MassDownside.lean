import checks.RegularMassProjection
import checks.UniformMassTail
import checks.PeakBounds
import StableHeat.Transform.Normalization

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

def risk (a : ℝ) (μ : SPDE.State) (T : ℝ) := 8^a * T * mass μ * (mass μ)^(-a)

def downside (R : Rain a P ℱ) (d : ℝ) (μ : SPDE.State) (T : ℝ) :=
  {w | mass μ / 2 < peak (fun t w => wealth R d μ t w - mass μ) T w}

lemma downside_meas (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2)
    (hd : 0 < d) (μ : SPDE.State) (hT : 0 ≤ T) :
    MeasurableSet (downside R d μ T) :=
  ℱ.le _ _ (measurableSet_lt measurable_const
    ((regular_mass_integral (R.regular ha hd μ) T).peak_measurable hT))

theorem downside_risk (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2)
    (hd : 0 < d) (hμ : μ ≠ 0) (hT : 0 ≤ T) :
    P.real (downside R d μ T) ≤ risk a μ T := by
  have h := R.regular ha hd μ
  have hp : inputPower P a T (cutRoot a (R.field d μ)) =
      ENNReal.ofReal (mass μ) * ENNReal.ofReal T :=
    (cutRoot_power (zero_lt_one.trans ha.1) T h.nonneg).trans (field_power R ha hd μ T)
  have hv := Mix.mass_pos hμ
  have hfin := lt_of_eq_of_lt hp
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  refine ((regular_mass_integral h T).tail ha hT (cutRoot_pred a h.predictable) hfin
    (cutJump_known a d h.predictable) (cutJump_control a T P _ hd.le)
    (half_pos hv)).trans ((min_le_right _ _).trans ?_)
  rw [hp,ENNReal.toReal_mul,ENNReal.toReal_ofReal hv.le,ENNReal.toReal_ofReal hT,
    Details.power_half a hv,risk]
  exact le_of_eq (by ring)

lemma outside_downside (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2)
    (hd : 0 < d) (μ : SPDE.State) (T : ℝ) :
    ∀ᵐ w ∂P, w ∉ downside R d μ T → ∀ v ∈ Icc (0:ℝ) T, mass μ / 2 ≤ wealth R d μ v w := by
  filter_upwards [(regular_mass_integral (R.regular ha hd μ) T).cadlag] with w hw hn v hv
  change ¬ mass μ / 2 < peak (fun t w => mass (R.path d μ t w) - mass μ) T w at hn
  have hx := (peak_at (I := fun t w => mass (R.path d μ t w) - mass μ) hw hv).trans
    (le_of_not_gt hn)
  unfold wealth
  linarith only [(abs_le.mp hx).1]

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.risk
#print axioms Manuscript.Mesh.downside
#print axioms Manuscript.Mesh.downside_meas
#print axioms Manuscript.Mesh.downside_risk
#print axioms Manuscript.Mesh.outside_downside

