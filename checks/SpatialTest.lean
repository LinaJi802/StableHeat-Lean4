import checks.ProfileQuotient

/-! Growth and generator bounds for the specific quotient test f₀.
Only its product with the profile and its weighted square are bounded. -/
noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


lemma bell_moment (x : ℝ) : x^2 * bell x ≤ 4 := by
  rw [bell,neg_div,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith only [add_one_le_exp (x^2/4)]

lemma bell_move_bb (a C : ℝ) : BB (move a (fun x => C*bell x)) := by
  have he : move a (fun x => C*bell x) = fun x => (p a-1/4-x^2/8)*(C*bell x) :=
    funext (bell_move a C)
  rw [he]
  refine ⟨by unfold bell; fun_prop, |C| * (|p a-1/4|+1/2),fun y => ?_⟩
  have hp : 0 < bell y := exp_pos _
  have hu : bell y ≤ 1 := exp_le_one_iff.mpr (by linarith [sq_nonneg y])
  have hh := mul_le_mul_of_nonneg_right (abs_sub (p a-1/4) (y^2/8)) hp.le
  rw [abs_of_nonneg (by positivity : 0 ≤ y^2/8)] at hh
  rw [abs_mul,abs_mul,abs_of_pos hp,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by
    linarith only [hh,bell_moment y,mul_le_of_le_one_right (abs_nonneg (p a-1/4)) hu])
    (abs_nonneg _)

lemma carrier_data (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 ≤ C) :
    Data (carrier a (spatial a C)) := by
  rw [carrier_spatial ha]
  exact bell_data.scale hc

lemma spatial_data (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 ≤ C) (hr : 0 < r) (x) :
    Data (fun y => infiniteTest a r x y * spatial a C (coord r x y)) := by
  have he : (fun y => infiniteTest a r x y * spatial a C (coord r x y)) =
      zoom a r x (carrier a (spatial a C)) := by
    funext y
    rw [infiniteTest,zoom,carrier,coord,mul_assoc]
  rw [he]
  exact zoom_data (carrier_data ha hc) hr _ _

lemma spatial_nn (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 ≤ C) (y) : 0 ≤ spatial a C y :=
  div_nonneg (mul_nonneg hc (bell_data.nn _)) ((spectral.1 a ha).positive _).le

lemma spatial_upper (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 ≤ C) (y) :
    spatial a C y ≤ (C/(γ a)^p a)*exp (y^2/4) := by
  have hp := gamma_pos ha
  have hl := (spectral.1 a ha).lower_bound y
  refine (div_le_div_of_nonneg_left (mul_nonneg hc (bell_data.nn _)) (by positivity) hl).trans_eq ?_
  rw [bell,div_eq_iff (by positivity)]
  have he : exp (-(y^2)/4) = exp (y^2/4) * exp (-(y^2)/2) := by rw [← exp_add]; congr 1;ring
  rw [he]
  field_simp

lemma spatial_lower (ha : a ∈ Ioo (1:ℝ) 2)
    (hc : ∀ y, StableHeat.F a y ≤ C*exp (-(3/8)*y^2)) (y) :
    exp (y^2/8) ≤ spatial a C y := by
  rw [spatial,le_div_iff₀ ((spectral.1 a ha).positive _)]
  refine (mul_le_mul_of_nonneg_left (hc y) (exp_pos _).le).trans_eq ?_
  rw [mul_left_comm,← exp_add,bell,show y^2/8 + -(3/8)*y^2 = -(y^2)/4 by ring]

lemma spatial_damping (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 < C) :
    ∃ K > 0, ∀ y, genF a (spatial a C) y ≤ K - (1/4) * spatial a C y * log (spatial a C y) := by
  let A := C/(γ a)^p a
  have hg := gamma_pos ha
  have hp : 0 < A := by unfold A; positivity
  let M := 1 + |p a| + |log A|
  have hm : 0 < M := by unfold M; positivity
  refine ⟨M*(A*exp (4*M)),by positivity,fun y => ?_⟩
  have hf := (spectral.1 a ha).positive y
  have hs : 0 < spatial a C y := div_pos (mul_pos hc (exp_pos _)) hf
  have h₁ : spatial a C y ≤ A * exp (y^2/4) := spatial_upper ha hc.le y
  have h₂ := Real.log_le_log hs h₁
  rw [Real.log_mul hp.ne' (exp_pos _).ne',Real.log_exp] at h₂
  have h₃ : 0 ≤ damp a y := Real.rpow_nonneg hf.le _
  have he : p a - damp a y - 1/4 - y^2/8 + (1/4)*log (spatial a C y) ≤ M-y^2/16 := by
    unfold M
    linarith only [h₂,h₃,le_abs_self (p a),le_abs_self (log A),abs_nonneg (log A)]
  rw [spatial_gen ha,le_sub_iff_add_le]
  have ht := mul_le_mul_of_nonneg_right he hs.le
  rcases le_total (y^2/16) M with h|h
  · have hu := h₁.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith : y^2/4 ≤ 4*M)) hp.le)
    linarith only [ht,mul_le_mul_of_nonneg_left hu hm.le,mul_nonneg (sq_nonneg y) hs.le]
  · linarith only [ht,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hs.le,
      mul_pos hm (mul_pos hp (exp_pos (4*M)))]

theorem spatial_test (ha : a ∈ Ioo (1:ℝ) 2) :
    ∃ C > 0, ∃ K > 0, ∀ y, exp (y^2/8) ≤ spatial a C y ∧
      spatial a C y ≤ C/(γ a)^p a*exp (y^2/4) ∧
      genF a (spatial a C) y ≤ K - (1/4)*spatial a C y*log (spatial a C y) := by
  obtain ⟨C,hc,hu⟩ := (spectral.1 a ha).upper_bound (3/8) (by norm_num) (by norm_num)
  obtain ⟨K,hk,h⟩ := spatial_damping ha hc
  exact ⟨C,hc,K,hk,fun y => ⟨spatial_lower ha hu y,spatial_upper ha hc.le y,h y⟩⟩

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.spatial_test

