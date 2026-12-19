import StableHeat.Gain

/-! Conditional logarithmic steps have uniform second moments under the biased law. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}

variable {F G : SpaceTime} {K B R₁ : Ω × ℝ → ℝ}

variable {H : Twin N μ η X Y u u'} {I : Ω → ℝ} {S n M ξ : ℝ}

variable {m₀ : ℝ} {U V₀ : Ω → ℝ}


lemma negative_log_sq (hx : 0 < x) (hy : 0 < y) (hl : log (y/x) ≤ 0) :
    y*log (y/x)^2 ≤ 4*x := by
  let L := log (y/x)
  have he : -L ≤ 2 * exp (-L/2) := by linarith [add_one_le_exp (-L/2)]
  have hi := pow_le_pow_left₀ (neg_nonneg.mpr hl) he 2
  rw [neg_sq,mul_pow,← Real.exp_natCast_mul] at hi
  norm_num at hi
  rw [show 2*(-L/2) = -L by ring,exp_neg,exp_log (div_pos hy hx),inv_div] at hi
  refine (mul_le_mul_of_nonneg_left hi hy.le).trans_eq ?_
  field_simp

lemma cap_sq (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    y*capped b x y ^ 2 ≤ b^2*y+4*x := by
  rcases hy.eq_or_lt with h|h
  · rw [← h,zero_mul]; positivity
  rcases hx.eq_or_lt with he|he
  · rw [← he,capped,div_zero,Real.log_zero,min_eq_right hb]; simp; positivity
  rcases le_total 0 (log (y/x)) with hl|hl
  · have hi := pow_le_pow_left₀ (le_min hb hl) (min_le_left _ _) 2
    refine (mul_le_mul_of_nonneg_left hi h.le).trans ?_
    rw [mul_comm y]; exact le_add_of_nonneg_right (by positivity)
  rw [capped,min_eq_right (hl.trans hb)]
  exact (negative_log_sq he h hl).trans (le_add_of_nonneg_left (by positivity))

lemma cap_floor (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    -x ≤ y*capped b x y := by
  rcases hx.eq_or_lt with he|he
  · simp [← he,capped,min_eq_right hb]
  exact (le_sub_iff_add_le.mpr (by
    simpa using mul_nonneg hb (part_nn (mul_pos (exp_pos b) he).le y))).trans
      (cap_bound hb he hy)

def gainStep (X Y : Path Ω) (b s t : ℝ) (ω : Ω) :=
  capped b (capital X Y s ω) (capital X Y t ω)

omit [IsProbabilityMeasure P] in
lemma Twin.gain_read (H : Twin N μ η X Y u u') (hs : 0 ≤ s) (hst : s ≤ t) (b) :
    Measurable[ℱ t] (gainStep X Y b s t) :=
  (capped_meas b).comp (((H.cap_read hs).mono (ℱ.mono hst) le_rfl).prodMk
    (H.cap_read (hs.trans hst)))

namespace Share
variable (q₀ : Share H m₀)
local notation "Q₀" => shifted P X Y m₀
local notation "Mₜ" => capital X Y
include q₀

lemma step_moment (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) (hb : 0 ≤ b) :
    MemLp (gainStep X Y b s t) 2 Q₀ ∧ (∫ ω, gainStep X Y b s t ω ^ 2 ∂Q₀) ≤ b^2+4 := by
  let _ := q₀.prob
  have hu := hs.trans hst
  have hm := H.gain_read hs hst b
  have hf : Measurable[ℱ t] (fun ω => gainStep X Y b s t ω ^ 2) := hm.pow_const _
  have hc := H.cap_read hu
  have hi : Integrable (fun ω => b^2*Mₜ t ω + 4*Mₜ s ω) P :=
    ((H.cap_int ⟨hu,ht⟩).const_mul (b^2)).add ((H.cap_int ⟨hs,hst.trans ht⟩).const_mul 4)
  have he : ∀ᵐ ω ∂P, Mₜ t ω*gainStep X Y b s t ω ^ 2 ≤ b^2*Mₜ t ω + 4*Mₜ s ω := by
    filter_upwards [H.capital_nn ⟨hs,hst.trans ht⟩,H.capital_nn ⟨hu,ht⟩] with ω h k
    exact cap_sq hb h k
  have hj : Integrable (fun ω => Mₜ t ω*gainStep X Y b s t ω ^ 2) P := by
    refine hi.mono' ((hc.mul hf).mono (ℱ.le _) le_rfl).aestronglyMeasurable ?_
    filter_upwards [H.capital_nn ⟨hu,ht⟩,he] with ω k h
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg k (sq_nonneg _))]
    exact h
  refine ⟨(memLp_two_iff_integrable_sq ((hm.mono (ℱ.le _) le_rfl).aestronglyMeasurable
    (μ := Q₀))).mpr (q₀.integrate ⟨hu,ht⟩ hf hj),?_⟩
  rw [q₀.expect ⟨hu,ht⟩ hf,div_le_iff₀ q₀.positive]
  refine (integral_mono_ae hj hi he).trans_eq ?_
  rw [integral_add ((H.cap_int ⟨hu,ht⟩).const_mul _) ((H.cap_int ⟨hs,hst.trans ht⟩).const_mul _),integral_const_mul,
    integral_const_mul,q₀.avg ⟨hs,hst.trans ht⟩,q₀.avg ⟨hu,ht⟩,add_mul]

end Share
end StableHeat.Growth
