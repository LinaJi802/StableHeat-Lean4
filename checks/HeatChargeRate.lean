import checks.ObservedHeatJump
import checks.TimedRates
import StableHeat.Jump.Bias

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

def heatChargeRate (a h x : ℝ) (u v : SPDE.Density Ω) (p : Ω × ℝ) :=
  q.J a h x (u p.2 p.1) (v p.2 p.1)

lemma rate_predictable (hu : SPDE.Predictable ℱ u) (hv : SPDE.Predictable ℱ v)
    (a h x : ℝ) : Timed ℱ (heatChargeRate q a h x u v) := by
  let _ := pred ℱ
  have hf : Measurable (Function.uncurry fun p : ℝ × Ω => u p.1 p.2) := hu
  have hg : Measurable (Function.uncurry fun p : ℝ × Ω => v p.1 p.2) := hv
  exact q.mJ a measurable_const measurable_const hf hg

lemma heat_rate_budget (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (hs : 0 ≤ s) (t x) :
    Integrable (heatChargeRate q a h x u v) (clock P s t) ∧
    0 ≤ᵐ[clock P s t] heatChargeRate q a h x u v := by
  have hi := q.J_int (Measure.dirac x) t hx hy ha hs hh
  rw [zone] at hi
  have hF : Integrable (fun y : ℝ × Ω => q.Jₛ a h u v (x,y))
      ((volume.restrict (Ioc s t)).prod P) := by
    simpa using hi.prod_right_ae
  refine ⟨hF.swap,?_⟩
  filter_upwards [hx.slices hs t,hy.slices hs t] with p hf hg
  exact q.J_nn a hh hf.slice hg.slice x

theorem observed_compensation (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N η Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hs : 0 ≤ s) (ht : s ≤ t)
    (hk : Measurable K) (hp : ∀ r ∈ Ioc s t, 0 < K r) (x) (hA : MeasurableSet[ℱ s] A) :
    (∫⁻ w in A, receipts N (observedCharge q K x X Y) s t w ∂P) =
    ∫⁻ w in A, (∫⁻ r in Ioc s t, ENNReal.ofReal (q.J a (K r) x (u r w) (v r w))) ∂P :=
  (lintegral_congr_ae (ae_restrict_of_ae
    (receipt_identification q hx hy (hs.trans ht) hp x))).trans
      (jump_compensation q hx hy ha hs ht hk hp x hA)

end Details

end Manuscript

#print axioms Manuscript.Details.rate_predictable
#print axioms Manuscript.Details.heat_rate_budget
#print axioms Manuscript.Details.observed_compensation

