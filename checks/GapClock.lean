import checks.StoppedIntegral
import checks.SmallGap

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Actual change of clock for the sampled test. It is useful to keep
the slack in the upper bound, independently of the spatial centre. -/

def spanTime (h t : ℝ) := log ((t+h)/h)
def age (h t u : ℝ) := t+h-(t+h)*exp (-u)

structure Wide (a h : ℝ) : Prop where
  alpha : a ∈ Ioo (1:ℝ) 2
  power : p a < 10/9
  step : h ∈ Ioo (0:ℝ) (1/4)
  lower : 100 ≤ ell h
  room : log (StableHeat.F a 0) + p a ≤ ell h/4

theorem wide_eventually (ha : a ∈ Ioo (1:ℝ) 2) (hp : p a < 10/9) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Wide a h := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/4),
    ell_top.eventually (eventually_ge_atTop 100),
    ell_top.eventually (eventually_ge_atTop (4*(log (StableHeat.F a 0)+p a)))]
    with h hh h₁ h₂
  exact ⟨ha,hp,hh,h₁,by linarith only [h₂]⟩

namespace Wide
variable {u : ℝ} (H : Wide a h)
include H

lemma placement (ht : t ∈ Icc (1/2:ℝ) 1) :
    log (t+h) ∈ Icc (-1:ℝ) 1 := by
  have hu : 0 < t+h := by linarith [ht.1,H.step.1]
  refine ⟨?_,(log_le_sub_one_of_pos hu).trans (by linarith [ht.2,H.step.2])⟩
  rw [← neg_le_neg_iff,← log_inv]
  exact (log_le_sub_one_of_pos (inv_pos.mpr hu)).trans
    (by have : (t+h)⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ hu).mpr (by linarith [ht.1,H.step.1])
        linarith)

lemma span (ht : t ∈ Icc (1/2:ℝ) 1) :
    spanTime h t ∈ Icc (ell h-1) (ell h+1) := by
  have ht' : 0 < t+h := by linarith [ht.1,H.step.1]
  have hh := H.step.1
  rw [spanTime,log_div ht'.ne' hh.ne',ell,one_div,log_inv]
  exact ⟨by linarith [(H.placement ht).1],by linarith [(H.placement ht).2]⟩

lemma actual (ht : t ∈ Icc (1/2:ℝ) 1) (hu : u ∈ Icc 0 (spanTime h t)) :
    age h t u ∈ Icc (0:ℝ) t ∧
    log (t+h-age h t u) = log (t+h)-u := by
  have hh := H.step.1
  have hₜ : 0 < t+h := by linarith [ht.1]
  have h₁ := mul_le_mul_of_nonneg_left
    (exp_le_one_iff.mpr (neg_nonpos.mpr hu.1)) hₜ.le
  have h₂ : h ≤ (t+h)*exp (-u) := by
    have he : exp (-spanTime h t) ≤ exp (-u) := exp_le_exp.mpr (neg_le_neg hu.2)
    rw [exp_neg,spanTime,exp_log (by positivity),inv_div] at he
    exact (div_le_iff₀' hₜ).mp he
  refine ⟨⟨by unfold age; linarith only [h₁],by unfold age; linarith only [h₂]⟩,?_⟩
  rw [age,sub_sub_cancel,log_mul hₜ.ne' (exp_pos _).ne',log_exp,sub_eq_add_neg]

lemma ceiling (ht : t ∈ Icc (1/2:ℝ) 1) (hz : 0 < z)
    (ho : (η : Measure ℝ) ≤ (μ : Measure ℝ))
    (hm : mass μ - mass η ≤ exp (√(ell h))*z)
    (hu : u ∈ Icc (ell h/2) (spanTime h t))
    (hp : 0 < Laplace.score a z (t+h) x (age h t u) μ η) :
    log (Laplace.score a z (t+h) x (age h t u) μ η) < 21/10*u := by
  have hl := H.lower
  have h₀ := H.step.1
  have h₁ := H.alpha
  have h₂ := H.power
  have hs := H.actual ht (show u ∈ Icc 0 (spanTime h t) from
    ⟨by linarith only [hl,hu.1],hu.2⟩)
  have hy : age h t u < t+h := by linarith only [hs.1.2,h₀]
  have hr := sub_pos.mpr hy
  have hF := (spectral.1 a h₁).positive 0
  let A := (t+h-age h t u)^(-p a)*StableHeat.F a 0
  have hA : 0 < A := by unfold A; positivity
  have he := diff_bound ho (infinite_data h₁ hr x).toBB
    (show ∀ y, infiniteTest a (t+h-age h t u) x y ≤ A by
      intro y
      simpa only [infiniteTest,cone,sub_zero,A] using pole_max h₁ hy x y)
  have hgap := (Laplace.score_bounds h₁ hz hy ho x).2
  have hd : Laplace.score a z (t+h) x (age h t u) μ η ≤ A*exp (√(ell h)) := by
    refine (mul_le_mul_iff_right₀ hz).mp ?_
    rw [mul_left_comm z, mul_comm z (exp _)]
    exact hgap.trans (he.trans (mul_le_mul_of_nonneg_left hm hA.le))
  refine lt_of_le_of_lt (log_le_log hp hd) ?_
  rw [log_mul hA.ne' (exp_pos _).ne',log_exp]
  unfold A
  rw [log_mul (by positivity) hF.ne',log_rpow hr,hs.2]
  have hu' : 0 ≤ u := by linarith only [hl,hu.1]
  have hₚ := zero_le_one.trans (one_lt_p h₁).le
  have hk : √(ell h) ≤ ell h/10 := by
    have hx := Real.sq_sqrt (show 0 ≤ ell h by linarith)
    nlinarith only [hl,hx]
  linarith only [hl,H.room,hu.1,hk,mul_le_mul_of_nonneg_left (H.placement ht).1 hₚ,
    mul_le_mul_of_nonneg_right h₂.le hu']

end Wide

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.wide_eventually
#print axioms StableHeat.Growth.Sampling.Wide.span
#print axioms StableHeat.Growth.Sampling.Wide.actual
#print axioms StableHeat.Growth.Sampling.Wide.ceiling

