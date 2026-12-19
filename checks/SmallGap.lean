import checks.GapCost
import checks.Excursion

/-! Before the first upward crossing, (4.7) holds with an explicit
sufficient lower bound on log(1/h). -/
noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


def ell (h : ℝ) := log (1/h)
def nSteps (h : ℝ) := ⌈(ell h)^2⌉₊
def scale (a h : ℝ) := (1+StableHeat.F a 0) * h^(-p a) * exp (√(ell h)-(nSteps h : ℝ))

lemma gap_small (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (hr : h ≤ r)
    (ho : (η : Measure ℝ) ≤ (μ : Measure ℝ)) (hm : mass μ - mass η ≤ exp (√(ell h))*z)
    (hz : z ≤ exp (-(nSteps h : ℝ))) (x) :
    difference μ η (infiniteTest a r x) + r^(-p a)*(mass μ-mass η) ≤ scale a h := by
  have hp := neg_nonpos.mpr (zero_le_one.trans (one_lt_p ha).le)
  have hr' := hh.trans_le hr
  have hf := (spectral.1 a ha).positive 0
  have hu := diff_bound ho (infinite_data ha hr' x).toBB
    (show ∀ y, infiniteTest a r x y ≤ r^(-p a)*StableHeat.F a 0 by
      intro y; simpa only [cone,sub_zero] using pole_max ha hr' x y)
  have he := hm.trans (mul_le_mul_of_nonneg_left hz (exp_pos _).le)
  rw [← exp_add,← sub_eq_add_neg] at he
  refine le_trans (b := (1+StableHeat.F a 0) * r^(-p a) * (mass μ-mass η))
    (by linarith only [hu]) ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hh hr hp)
    (by positivity)) he (sub_nonneg.mpr (mass_le ho)) (by positivity)

lemma scale_le (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h)
    (hl : p a + 3 ≤ ell h) (hf : log (1+StableHeat.F a 0) ≤ ell h) :
    scale a h ≤ h := by
  have hl' : 1 ≤ ell h := by linarith only [hl,one_lt_p ha]
  have hl₀ := zero_le_one.trans hl'
  have hs : √(ell h) ≤ ell h := by
    nlinarith only [Real.sq_sqrt hl₀,hl',Real.sqrt_nonneg (ell h)]
  have ht := (spectral.1 a ha).positive 0
  have hn : (ell h)^2 ≤ (nSteps h:ℝ) := Nat.le_ceil _
  have he : log h = -ell h := by rw [ell,one_div,log_inv,neg_neg]
  rw [scale,← log_le_log_iff (by positivity) hh,
    log_mul (by positivity) (exp_pos _).ne',log_mul (by positivity) (by positivity),
    log_exp,log_rpow hh,he]
  linarith only [mul_le_mul_of_nonneg_right hl hl₀,hs,hf,hn]

lemma ell_top : Tendsto ell (𝓝[>] (0:ℝ)) atTop := by
  unfold ell
  simpa only [one_div,Function.comp_def] using
    Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))

theorem gsmall (ha : a ∈ Ioo (1:ℝ) 2) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), scale a h ≤ h ∧
      ∀ (μ η : State) (s t x z : ℝ), s ≤ t →
        (η : Measure ℝ) ≤ (μ : Measure ℝ) →
        mass μ-mass η ≤ exp (√(ell h))*z → z ≤ exp (-(nSteps h:ℝ)) →
        difference μ η (cone a (t+h) x s) +
          (t+h-s)^(-p a)*(mass μ-mass η) ≤ scale a h := by
  filter_upwards [self_mem_nhdsWithin,ell_top.eventually (eventually_ge_atTop (p a+3)),
    ell_top.eventually (eventually_ge_atTop (log (1+StableHeat.F a 0)))] with h hh hl hf
  exact ⟨scale_le ha hh hl hf,fun μ η s t x z hs ho hm hz =>
    gap_small ha hh (by linarith : h ≤ t+h-s) ho hm hz x⟩

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.gsmall

