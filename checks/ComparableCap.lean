import checks.LogarithmicDensity

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Jump Bands
variable {a h x y τ T s ξ B C H L b k ε : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ : State} {ℱ : Filtration ℝ m}
  {N₀ : Poisson.Noise a P ℱ} {X Y : SPDE.Path Ω} {u v : SPDE.Density Ω}
  {θ : Measure ℝ} [IsFiniteMeasure θ] (q : Jump.Tune)
open Geometric Jump.Tune
variable {d : ℝ → ℝ}

lemma comparable_cap (θ : Measure ℝ) [IsFiniteMeasure θ] (T : ℝ)
    (hx : SPDE.Solution N₀ μ X u) (hy : SPDE.Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) (hl : 1 ≤ Lambda a) (hL : 1 ≤ L)
    (hb : b ∈ Ioc (0:ℝ) 1) (he : 0 < ε) (E : Ground a)
    {d : ℝ → ℝ} (hd : ∀ r, 0 ≤ d r)
    (hI : ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) 1), I θ P τ T E u v r = ENNReal.ofReal (r*d r)) :
    ∃ C > 0, ∀ H ∈ Ioc (0:ℝ) 1, ∀ᵐ r ∂volume.restrict (Ioc (b*H) H),
      window θ T P τ a hL u v H r ≤ ε+C*H*d r := by
  obtain ⟨C,hC,hc⟩ := comparable_exact θ T hx hy ha hτ hL hb he E
  refine ⟨C,hC,fun r hr => ?_⟩
  have hp := mul_pos hb.1 hr.1
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hp.le hr.2) hI,
    ae_restrict_mem measurableSet_Ioc] with t ht h'
  have h₀ := hp.trans h'.1
  have hs := hc r hr.1 t (Ioc_subset_Icc_self h')
  have h₁ := mul_nonneg hC.le (mul_nonneg h₀.le (hd t))
  rw [ht,← ENNReal.ofReal_mul hC.le,← ENNReal.ofReal_add he.le h₁,
    ← ENNReal.ofReal_mul (rpow_nonneg h₀.le _)] at hs
  refine (ENNReal.ofReal_le_ofReal_iff (show 0 ≤ ε+C*r*d t from
    add_nonneg he.le (mul_nonneg (mul_pos hC hr.1).le (hd _)))).mp (hs.trans
      (ENNReal.ofReal_le_ofReal ?_))
  refine (mul_le_of_le_one_left (add_nonneg he.le h₁) (rpow_le_one h₀.le (h'.2.trans hr.2)
    (sub_nonneg.mpr hl))).trans ?_
  rw [← mul_assoc C]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h'.2 hC.le)
    (hd _))

end Details

end Manuscript

#print axioms Manuscript.Details.comparable_cap

