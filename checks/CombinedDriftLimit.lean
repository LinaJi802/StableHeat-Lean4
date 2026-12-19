import checks.CompensatedBoxLimit

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {ρ : Ω × Mark → ℝ≥0∞}
  {G H : Ω × Mark → ℝ} {W W' : Ω → ℝ} {A : Set Ω}
variable {X Y L : Track Ω} {F F' : Edges Ω} {D J J' : Fee Ω} {c d : ℝ}
variable {X₀ Y₀ L₀ : Track Ω} {I K : Fee Ω}

variable {E : Fee Ω} {δ : ℝ} {w₀ : Ω} {p : Mark} {σ τ : Ω → ℝ}


open Joint

lemma debit_as_sum [SFinite Q] (hi : Integrable D (roll Q a 0 T)) :
    ∀ᵐ w ∂Q, debit a T D w = ∫ p, D (w,p) ∂ticks a 0 T := by
  filter_upwards [hi.prod_right_ae] with w hw
  exact (integral_prod _ hw).symm

lemma debit_dom [SFinite Q] (hi : Integrable D (roll Q a 0 T)) (n : ℕ) :
    ∀ᵐ w ∂Q, |debit a T (boxFee n D) w - debit a T D w| ≤ debit a T (absoluteFee D) w := by
  have hm := boxFee_int hi n
  filter_upwards [debit_as_sum hi,debit_as_sum hm,debit_as_sum hi.abs,
    hi.prod_right_ae,hm.prod_right_ae] with w hw hv hu hg hh
  change debit a T (absoluteFee D) w = _ at hu
  rw [hw,hv,hu,←integral_sub hh hg]
  refine (abs_integral_le_integral_abs).trans (integral_mono_ae (hh.sub hg).abs hg.abs ?_)
  exact ae_of_all _ fun p => box_diff_dom D n (w,p)

/-- L¹ passage to the combined drift, with the same boxes as the martingale. -/
theorem drift_boxes [SFinite Q] (hi : Integrable D (roll Q a 0 T)) :
    Tendsto (fun n => ∫ w, |debit a T (boxFee n D) w - debit a T D w| ∂Q)
      atTop (𝓝 0) := by
  have hm n := (debit_integral (boxFee_int hi n)).1
  have ht := (debit_integral hi).1
  have hs : (∫ _ : Ω, (0:ℝ) ∂Q) = 0 := integral_zero ..
  rw [←hs]
  refine tendsto_integral_of_dominated_convergence (debit a T (absoluteFee D))
    (fun n => ((hm n).sub ht).abs.aestronglyMeasurable) (debit_integral hi.abs).1 ?_ ?_
  · intro n
    simpa only [Real.norm_eq_abs,abs_abs] using debit_dom hi n
  filter_upwards [box_drift_pointwise hi] with w hw
  simpa only [sub_self,abs_zero] using (hw.sub (tendsto_const_nhds (x := debit a T D w))).abs

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.debit_as_sum
#print axioms StableHeat.Growth.Sampling.Quadratic.debit_dom
#print axioms StableHeat.Growth.Sampling.Quadratic.drift_boxes

