import checks.UpwardByJensen
import checks.JacobianClock
import checks.Observation
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


lemma four_parameters (ha : a ∈ Ioo (1:ℝ) 2) (hp : p a < 10/9) (hh : h ∈ Ioo (0:ℝ) (1/4)) :
    1 < ell h ∧ 1 < √(ell h) ∧ √(ell h) ≤ (nSteps h : ℝ) ∧ 1 ≤ nSteps h ∧
    8/9 < 1/p a ∧ γ a + 1/4 < 1 := by
  have h4 : (4:ℝ) < 1/h := (lt_div_iff₀ hh.1).mpr (by linarith [hh.2])
  have he : 1 < ell h := (lt_log_iff_exp_lt (by linarith : 0 < 1/h)).mpr
    (Real.exp_one_lt_three.trans (by linarith))
  have hs : 1 < √(ell h) := by
    simpa using Real.sqrt_lt_sqrt zero_le_one he
  have hx := Real.sq_sqrt (show 0 ≤ ell h by linarith)
  have hn : √(ell h) ≤ (nSteps h : ℝ) :=
    le_trans (by nlinarith [sq_nonneg (ell h-1)] : √(ell h) ≤ (ell h)^2) (Nat.le_ceil _)
  refine ⟨he,hs,hn,?_,?_,?_⟩
  · exact_mod_cast (hs.trans_le hn).le
  · rw [lt_div_iff₀ (zero_lt_one.trans (one_lt_p ha))]
    linarith
  rw [γ]; linarith

lemma exact_clock (hh : 0 < h) (hs : 0 ≤ s) (hst : s ≤ t) :
    readTime h t s ∈ Icc 0 (spanTime h t) ∧ age h t (readTime h t s) = s ∧
      HasDerivAt (readTime h t) (1/(t+h-s)) s := by
  have hu : 0 < t+h := by linarith
  have hv : 0 < t+h-s := by linarith
  refine ⟨⟨Real.log_nonneg ((one_le_div hv).mpr (by linarith)),?_⟩,?_,?_⟩
  · exact Real.log_le_log (div_pos hu hv) (div_le_div_of_nonneg_left hu.le hh (by linarith))
  · rw [age,readTime,exp_neg,exp_log (div_pos hu hv),inv_div,
      mul_div_cancel₀ _ hu.ne',sub_sub_cancel]
  have hL := ((hasDerivAt_id' s).const_sub (t+h)).log hv.ne'
  have hi := hL.const_sub (log (t+h))
  simp only [neg_div,neg_neg] at hi
  refine hi.congr_of_eventuallyEq ?_
  have hc : Continuous (fun r : ℝ => t+h-r) := by fun_prop
  filter_upwards [(hc.continuousAt (x := s)).eventually (lt_mem_nhds hv)] with r hr
  exact log_div hu.ne' (ne_of_gt hr)

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.four_parameters
#print axioms StableHeat.Growth.Sampling.exact_clock

