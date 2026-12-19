import checks.ShotLimit

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Cut Cloud Heat Levy
variable {a d T t s r b x y h : ℝ} {μ η : SPDE.State} {ω : World} {p : Mark}

lemma shot_heat_test (a d μ) (hst : s < t) (x) :
    shot a d μ t x s = reward a d μ 0 s (backwards s (heatTest (t-s) x)) := by
  ext ω p
  unfold shot reward
  by_cases hp : p.1 ∈ Ioc 0 s
  · have he := P_K (sub_nonneg.mpr hp.2) (sub_pos.mpr hst) p.2.1 x
    rw [show s - p.1 + (t-s) = t - p.1 by ring] at he
    rw [ite_eq_left hp,ite_eq_left hp,interiorK,ite_eq_left (hp.2.trans_lt hst)]
    exact congrArg (_ * ·) he.symm
  simp only [ite_eq_right hp]

lemma shot_backward (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ : SPDE.State)
    (hs : 0 ≤ s) (hst : s < t) (x) :
    ∀ᵐ ω ∂base a, M (t-s) x (state a d μ s ω) - M t x μ =
      centered a (shot a d μ t x s) ω := by
  rw [shot_heat_test a d μ hst]
  have hh := sub_pos.mpr hst
  filter_upwards [mild ha hd μ le_rfl hs (heatTest_data hh x).toBB,Cut.initial ha hd μ]
    with ω he hi
  rw [increment,hi,sub_zero,heat_chain μ hs hh,add_sub_cancel] at he
  exact he

lemma preheat_limit (ha : 0 < a) (hd : 0 ≤ d) (hw : Good a d μ ω) (ht : 0 < t) (x) :
    Tendsto (fun s => M (t-s) x (state a d μ s ω)) (𝓝[<] t) (𝓝 (density a d μ t ω x)) := by
  obtain ⟨b,hb,he⟩ := Cut.Laplace.final_interval hw ht
  have hc : Tendsto (fun s => fade a d (t-s)) (𝓝[<] t) (𝓝 1) := by
    have hf : Continuous (fun s => fade a d (t-s)) := by unfold fade; fun_prop
    simpa [fade] using (hf.tendsto t).mono_left (nhdsWithin_le_nhds (s := Iio t))
  have hh := (tendsto_const_nhds (x := density a d μ t ω x)).div hc one_ne_zero
  rw [div_one] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hb.2)] with s hs hs'
  exact (div_eq_iff (fade_pos a d _).ne').mpr (by
    rw [mul_comm]; exact hw.density_flow ha hd (hb.1.trans (le_of_lt hs')) hs
      (fun _ hp h => (he _ hp h).trans (le_of_lt hs')) x)

end Details

end Manuscript

#print axioms Manuscript.Details.shot_heat_test
#print axioms Manuscript.Details.shot_backward
#print axioms Manuscript.Details.preheat_limit

