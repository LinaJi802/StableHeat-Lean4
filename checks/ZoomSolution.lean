import checks.RescaledData

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

lemma zoom_rescaled (hh : 0 < h) (a x : ℝ) (f : ℝ → ℝ) :
    zoom a h x f = fun y => rescaledData a h⁻¹ f (-x+y) := by
  funext y
  rw [zoom,rescaledData,inv_rpow hh.le,rpow_neg hh.le,sqrt_inv,neg_add_eq_sub,coord,← inv_mul_eq_div]

theorem zoom_solution (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (hf : Data f) (x t : ℝ) :
    functionV a (zoom a h x f) t = zoom a h x (functionV a f (t/h)) := by
  rw [zoom_rescaled hh,zoom_rescaled hh]
  funext y
  rw [(rescaled_data hf a (inv_pos.mpr hh)).translate ha,rescaled_solution ha hf (inv_pos.mpr hh)]
  simp only [rescale,rescaledData,inv_mul_eq_div]

lemma mobile_solution (ha : a ∈ Ioo (1:ℝ) 2)
    (hb : 0 ≤ b) (hd : 0 < δ) (ht : T < t) (hs : s ≤ T) (x) :
    moving a b δ (log ((t-s)/(t-T))) (t-s) x =
      functionV a (zoom a (t-T) x (plusTest a b δ)) (T-s) := by
  have hr := sub_pos.mpr ht
  rw [moving_eq (sub_pos.mpr (hs.trans_lt ht)) hr,zoom_solution ha hr (plus_data ha hb hd)]
  rw [show (t-s)/(t-T)-1 = (T-s)/(t-T) by field_simp; ring]

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.zoom_solution
#print axioms StableHeat.Growth.Sampling.mobile_solution

