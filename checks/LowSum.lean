import checks.JumpAverages

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Remainders
open StableHeat
variable {a s τ T h x y D A b δ L r u v z : ℝ} {μ : State} {f g : ℝ → ℝ}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} {N : Ω → Measure Mark} {X Y : Path Ω} {u₀ v₀ : Density Ω}
variable (q : Jump.Tune)

lemma lowSum_eq (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h)
    (hf : SPDE.Slice f) (hg : SPDE.Slice g) (x : ℝ) :
    lowSum a q.δ q.L h x f g = q.R a h x f g := by
  classical
  simp only [lowSum,total_eq,diff_eq,mainTerm_eq q ha hh hf hg]
  by_cases hz : Bands.A h x f g = 0
  · rw [ite_eq_left hz]
    have he := (q.kept_budget ha.1 hh hf hg x).le
    rw [hz,mul_zero,mul_zero] at he
    refine le_antisymm (q.R_nn _ hh hf hg x) ?_
    rw [Jump.Tune.R,Bands.below,ite_eq_left (hz.trans_le q.B_pos.le)]
    exact he
  rw [ite_eq_right hz,Jump.Tune.R,Bands.below,Jump.Tune.B]
  split
  · refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [Jump.Tune.kept,Jump.retain]
    by_cases hc : |Bands.D h x f g| < Bands.A h x f g/2 ∨
        Bands.D h x f g*(f y-g y) ≤ 0 <;> simp [hc]
  rfl

lemma lowSum_average (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 ≤ τ) (hh : 0 < h)
    (hn : IsNoise a P 𝓕 N) (hx : Solution a P 𝓕 N μ X u₀) (hy : Solution a P 𝓕 N μ Y v₀)
    (T) :
    bracket P τ T u₀ v₀ (lowSum a q.δ q.L h) =
      q.meanR SPDE.spatialWeight T P τ a h (extendD u₀) (extendD v₀) := by
  refine integral_congr_ae ?_
  filter_upwards [Bands.site_slices SPDE.spatialWeight ((dynamics_iff hn ha).mp hx) hτ T,
    Bands.site_slices SPDE.spatialWeight ((dynamics_iff hn ha).mp hy) hτ T] with w hu hv
  exact lowSum_eq q ha hh hu.slice hv.slice w.1

end Remainders

end Manuscript

#print axioms Manuscript.Remainders.lowSum_eq
#print axioms Manuscript.Remainders.lowSum_average

