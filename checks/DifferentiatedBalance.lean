import checks.FluxSubinterval

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open StableHeat.SPDE Jump Physical
variable {a h x y τ T s ξ B C H L b k ε t r z : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ η : State} {ℱ : Filtration ℝ m}
  {N₀ : Poisson.Noise a P ℱ} {X Y : SPDE.Path Ω} {u v : SPDE.Density Ω}
  (q : Jump.Tune)

lemma local_primitive {f : ℝ → ℝ} (hh : h ∈ Ioo (0:ℝ) 1)
    (hi : IntegrableOn f (Ioc (h/2) 1)) (hc : ContinuousAt f h) :
    HasDerivAt (fun z => ∫ r in Ioc (h/2) z, f r) (f h) h := by
  have h₁ := half_lt_self hh.1
  have h₂ : Ioc (h/2) 1 ∈ 𝓝 h := Ioc_mem_nhds h₁ hh.2
  have hd := intervalIntegral.integral_hasDerivAt_right
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le h₁.le).mpr
      (hi.mono_set (Ioc_subset_Ioc_right hh.2.le))) ⟨_,h₂,hi.aestronglyMeasurable⟩ hc
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [h₂] with r hr
  exact (intervalIntegral.integral_of_le hr.1.le).symm

theorem differentiated_balance {F R : ℝ → ℝ → ℝ} {v : ℝ}
    (b₀ : Balance.Transport F R C) (hτ : 0 ≤ τ) (hs : τ ≤ s) (hh : h ∈ Ioo (0:ℝ) 1)
    (h₁ : ContinuousAt (F s) h) (h₂ : ContinuousAt (F τ) h)
    (h₃ : ContinuousAt (Balance.amount R τ s) h)
    (hg : HasDerivAt (fun z => ∫ r in Ioc τ s, F r z) v h) :
    F s h - F τ h = v + Balance.amount R τ s h := by
  have ht := half_pos hh.1
  have hl := half_lt_self hh.1
  have hf := local_primitive hh (b₀.edge_int (hτ.trans hs) ht _) h₁
  have he := local_primitive hh (b₀.edge_int hτ ht _) h₂
  have hr := local_primitive hh
    ((b₀.rectangle_int hτ hs ht (hl.trans hh.2).le).integral_prod_right) h₃
  have ha' := hf.const_add (∫ r in Ioc τ s, F r (h/2))
  have hb' := (hg.add he).add hr
  have hu : F s h = v + F τ h + Balance.amount R τ s h := by
    refine ha'.unique (hb'.congr_of_eventuallyEq ?_)
    filter_upwards [Ioi_mem_nhds hl] with z hz
    exact b₀.balance hτ hs ht (show h/2 < z from hz).le
  linarith

end Details

end Manuscript

#print axioms Manuscript.Details.local_primitive
#print axioms Manuscript.Details.differentiated_balance

