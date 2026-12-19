import checks.HeatChargeRate

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson Heat Geometric Growth.Sampling.Quadratic
variable {a s t T h B δ : ℝ} {φ ψ : ℝ → ℝ} {f g : Surface}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ η : State} {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {u v : SPDE.Density Ω}
  {X Y : SPDE.Path Ω} {A : Set Ω}
variable {x ε : ℝ}
open Growth.Sampling
variable {w : Ω} {l r k : ℝ} {E : Geometric.Ground a} {n : ℕ} {Z : Ω → ℝ}
open SPDE.Dynkin Grid
variable {K : ℝ → ℝ} (q : Jump.Tune)
variable {J : Fee Ω} {R : Ω × ℝ → ℝ}


def rateTotal (R : Ω × ℝ → ℝ) (s t : ℝ) (w : Ω) := ∫ r in Ioc s t, R (w,r)
def fixedCharge (q : Jump.Tune) (a h x : ℝ) :=
  jumpCharge (Ω := Ω) q a (fun _ => h) x

def PaidBy (N : Noise a P ℱ) (J : Fee Ω) (R : Ω × ℝ → ℝ) :=
  MarkReal ℱ J ∧ Timed ℱ R ∧ ∀ s ≥ 0, ∀ t ≥ s,
    Integrable R (clock P s t) ∧ 0 ≤ᵐ[clock P s t] R ∧
    ∀ A, MeasurableSet[ℱ s] A →
    (∫⁻ w in A, receipts N J s t w ∂P) = ENNReal.ofReal (∫ w in A, rateTotal R s t w ∂P)

omit [IsProbabilityMeasure P] in
lemma rate_nn (hn : 0 ≤ᵐ[clock P s t] R) : 0 ≤ᵐ[P] rateTotal R s t := by
  filter_upwards [Measure.ae_ae_of_ae_prod hn] with w hw
  exact integral_nonneg_of_ae hw

theorem paid_by_rate (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (x) :
    PaidBy N (fixedCharge q a h x X Y u v) (heatChargeRate q a h x u v) := by
  refine ⟨charge_predictable _ hx hy ha measurable_const _,
    rate_predictable _ hx.predictable hy.predictable _ _ _,fun s hs t ht => ?_⟩
  obtain ⟨hi,hn⟩ := heat_rate_budget q hx hy ha hh hs t x
  refine ⟨hi,hn,fun A hA => ?_⟩
  have hi' : Integrable (rateTotal (heatChargeRate q a h x u v) s t) P := hi.integral_prod_left
  rw [ofReal_integral_eq_lintegral_ofReal hi'.integrableOn (ae_restrict_of_ae (rate_nn hn))]
  refine (jump_compensation q hx hy ha hs ht measurable_const (fun _ _ => hh) x hA).trans ?_
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hi.prod_right_ae,Measure.ae_ae_of_ae_prod hn] with w hw hz
  exact (ofReal_integral_eq_lintegral_ofReal hw hz).symm

end Details

end Manuscript

#print axioms Manuscript.Details.rate_nn
#print axioms Manuscript.Details.paid_by_rate

