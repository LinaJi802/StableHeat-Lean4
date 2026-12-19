import StableHeat.Tilted.Forward

/-! First variation at the zero difference test. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


open Mix (grid grid_lim grid_pos grid_le)
lemma value_const (μ : State) (c : ℝ) : eval μ (fun _ => c) = c * mass μ := by
  simpa using eval_scale μ c (fun _ => 1)

lemma linear_scale (ha : a ∈ Ioo (1:ℝ) 2) (he : 0 < ε) (ht : 0 ≤ t)
    (ho : (η : Measure ℝ) ≤ (μ : Measure ℝ)) :
    gap (ε^2) (difference μ η (functionV a (fun _ => ε) t))/ε ∈
      Icc (((1-t*ε^(a-1))*(mass μ-mass η))/(1+ε*(mass μ-mass η))) (ε+(mass μ-mass η)) := by
  let e := functionV a (fun _ => ε) t
  have hd := constant_data he.le
  have hb := hd.sol ha t
  have hn := nonneg ho hb
  have hu := diff_bound ho hb.toBB (C := ε)
    (fun y => (hd.le ha t y).trans_eq (P_const ..))
  have hl : (1-t*ε^(a-1))*ε*(mass μ-mass η) ≤ difference μ η e := by
    let D := (1-t*ε^(a-1))*ε
    have hc : difference μ η (fun _ => D) = D*(mass μ-mass η) := by
      rw [difference,value_const,value_const,mul_sub]
    rw [← hc,difference_integral ho (BB.const _),difference_integral ho hb.toBB]
    exact integral_mono (integrable_const _) hb.toBB.integrable (fun y =>
      by simpa only [P_const] using react_cap ha hd (C := ε) (fun _ => le_rfl) ht y)
  constructor
  · have hm := sub_nonneg.mpr (mass_le ho)
    apply le_trans _ (div_le_div_of_nonneg_right (gap_lower (sq_pos_of_pos he) hn hu) he.le)
    rw [le_div_iff₀ he,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · rw [div_le_iff₀ he,gap]
    linarith [one_sub_le_exp_neg (difference μ η e)]

lemma linear_lim (ha : a ∈ Ioo (1:ℝ) 2) (ht : 0 ≤ t)
    (ho : (η : Measure ℝ) ≤ (μ : Measure ℝ)) :
    Tendsto (fun n => gap (grid n ^ 2) (difference μ η (functionV a (fun _ => grid n) t))/grid n)
      atTop (𝓝 (mass μ-mass η)) := by
  have hp := sub_pos.mpr ha.1
  have hc := grid_lim.rpow_const (p := a-1) (.inr hp.le)
  rw [zero_rpow hp.ne'] at hc
  let D := mass μ-mass η
  have hi := ((tendsto_const_nhds (x := (1:ℝ))).sub (hc.const_mul t)).mul_const D
  have hj := (grid_lim.mul_const D).const_add 1
  have hh := hi.div hj (by norm_num)
  simp only [zero_mul,mul_zero,add_zero,sub_zero,one_mul,div_one] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hh (by simpa using grid_lim.add_const D)
    (Eventually.of_forall fun n => (linear_scale ha (grid_pos n) ht ho).1)
    (Eventually.of_forall fun n => (linear_scale ha (grid_pos n) ht ho).2)

lemma vary_lim (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f) (t) (μ : State) :
    Tendsto (fun n => eval μ (functionV a (fun y => f y+grid n) t))
      atTop (𝓝 (eval μ (functionV a f t))) := by
  have h (n) := hf.add (constant_data (grid_pos n).le)
  have hl (n) := hf.ordered (h n) ha (fun _ => le_add_of_nonneg_right (grid_pos n).le) t
  have hu (n y) : functionV a (fun z => f z+grid n) t y ≤ functionV a f t y + grid n := by
    have hv := (h n).distance hf ha t y
    simp only [add_sub_cancel_left,abs_of_pos (grid_pos n),P_const] at hv
    exact sub_le_iff_le_add'.mp ((le_abs_self _).trans hv)
  have ht := (grid_lim.mul_const (mass μ)).const_add (eval μ (functionV a f t))
  rw [zero_mul,add_zero] at ht
  have hb := (hf.sol ha t).toBB
  have hi (n) : BB (functionV a (fun y => f y+grid n) t) := ((h n).sol ha t).toBB
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun n => integral_mono hb.integrable (hi n).integrable (hl n)) ?_
  filter_upwards with n
  rw [← value_const,← eval_add _ hb (BB.const _)]
  exact integral_mono (hi n).integrable (hb.add (BB.const _)).integrable (hu n)

end StableHeat.Growth
