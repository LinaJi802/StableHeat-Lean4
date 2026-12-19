import checks.PointSmoothing

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat
variable {a t T x y c B s h δ : ℝ} {f g : ℝ → ℝ} {n : ℕ}
open Mix
variable {L η d ε R : ℝ}

lemma point_dominant (hL : 0 ≤ L) (ht : 0 < t) (hs : t ≤ s) (hst : s ≤ 2*t) (x) :
    point L s x ≤ √2 * point L (2*t) x := by
  have hz := Form.Z_pos
  have hs' := ht.trans_le hs
  have he : √2 * (Form.Z / √(2*t)) = Form.Z / √t := by
    rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    field_simp
  unfold point K
  rw [mul_left_comm (√2) L,← mul_assoc (√2) _ _,he]
  refine mul_le_mul_of_nonneg_left (mul_le_mul
    (div_le_div_of_nonneg_left hz.le (by positivity) (sqrt_le_sqrt hs)) ?_
      (exp_pos _).le (by positivity)) hL
  rw [exp_le_exp,neg_div,neg_div,neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (mul_le_mul_of_nonneg_left hst (by norm_num))

theorem positive_L1_limit {u : ℝ → ℝ → ℝ} {G : ℝ → ℝ} (hG : Integrable G)
    (hu : ∀ᶠ η in 𝓝[>] (0:ℝ), Data (u η) ∧ ∀ x, u η x ≤ G x)
    (hf : Data f) (hb : ∀ x, f x ≤ G x)
    (he : ∀ x, Tendsto (fun η => u η x) (𝓝[>] 0) (𝓝 (f x))) :
    Tendsto (fun η => ∫ x, |u η x - f x|) (𝓝[>] 0) (𝓝 0) := by
  have hi : (∫ _x : ℝ, (0:ℝ)) = 0 := by simp
  rw [show 𝓝 (0:ℝ) = 𝓝 (∫ _x : ℝ, (0:ℝ)) by rw [hi]]
  refine tendsto_integral_filter_of_dominated_convergence G ?_ ?_ hG ?_
  · filter_upwards [hu] with η hη
    exact (hη.1.toBB.sub hf.toBB).norm.meas.aestronglyMeasurable
  · filter_upwards [hu] with η hη
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_abs,abs_le]
    constructor <;> linarith only [hη.1.nn x,hf.nn x,hη.2 x,hb x]
  filter_upwards with x
  simpa only [sub_self,abs_zero] using ((he x).sub_const (f x)).abs

theorem point_L1 (hL : 0 ≤ L) (ht : 0 < t) :
    Tendsto (fun η => ∫ x, |point L (t+η) x - point L t x|) (𝓝[>] 0) (𝓝 0) := by
  refine positive_L1_limit ((point_integrable L (show 0 < 2*t by positivity)).const_mul (√2)) ?_
    (point_data hL ht) (point_dominant hL ht le_rfl (by linarith)) ?_
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)]
      with η hη he
    have hη' : 0 < η := hη
    exact ⟨point_data hL (add_pos ht hη'),point_dominant hL ht
      (le_add_of_nonneg_right hη'.le) (by linarith)⟩
  intro x
  have hc : ContinuousAt (fun η => point L (t+η) x) 0 := by
    unfold point K
    fun_prop (disch := simp [ht.ne',(sqrt_pos_of_pos ht).ne'])
  simpa using hc.continuousWithinAt (s := Ioi (0:ℝ)) |>.tendsto

end Details

end Manuscript

#print axioms Manuscript.Details.point_dominant
#print axioms Manuscript.Details.positive_L1_limit
#print axioms Manuscript.Details.point_L1

