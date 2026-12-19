import StableHeat.Stability.Overlap
import StableHeat.Joint.Continuity

/-! Quantitative lower estimate on the overlap from heat predictions. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

variable {h r x y z : ℝ} {ϖ : World} {V W : Values}


variable {ε : ℝ}

lemma close_point (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ) (hs : 0 < s) (he : 0 < ε) :
    ∀ᵐ x, Budget (base a) (fun ω => |density a d μ s ω x - M s x μ|)
      (allowance ε (spread a μ s s)) := by
  filter_upwards [density_point ha hd μ hs] with x hx
  simpa only [state_zero,sub_zero] using density_error ha hd μ le_rfl hs hx he

lemma common_point (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ ν) (hs : 0 < s) (he : 0 < ε) :
    ∀ᵐ x, min (M s x μ) (M s x ν) -
      (allowance ε (spread a μ s s)+allowance ε (spread a ν s s)) ≤
        ∫ ω, overlap a d μ ν s (ω,x) ∂base a := by
  filter_upwards [close_point ha hd μ hs he,close_point ha hd ν hs he,
    (overlap_int ha hd μ ν hs).prod_left_ae] with x h₁ h₂ h₃
  have hh := h₁.add h₂
  rw [sub_le_iff_le_add]
  refine le_trans ?_ (add_le_add le_rfl hh.le)
  rw [← integral_add h₃ hh.int]
  rw [← show (∫ _ : World, min (M s x μ) (M s x ν) ∂base a) = min (M s x μ) (M s x ν) by simp]
  refine integral_mono (integrable_const _) (h₃.add hh.int) fun ω => ?_
  dsimp only [overlap,Pi.add_apply]
  rcases le_total (density a d μ s ω x) (density a d ν s ω x) with h|h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (by linarith [neg_le_abs (density a d μ s ω x - M s x μ), abs_nonneg (density a d ν s ω x - M s x ν)])
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans (by linarith [neg_le_abs (density a d ν s ω x - M s x ν), abs_nonneg (density a d μ s ω x - M s x μ)])

def heatOverlap (f : ℝ → ℝ) (s : ℝ) (μ ν : State) :=
  ∫ x, f x * min (M s x μ) (M s x ν)

lemma min_M_bound (hs : 0 < s) (μ ν x) :
    ‖min (M s x μ) (M s x ν)‖ ≤ ceiling μ s := by
  rw [norm_eq_abs,abs_of_nonneg (le_min (M_nn hs x μ) (M_nn hs x ν))]
  exact (min_le_left _ _).trans (M_ceiling μ hs le_rfl x)

lemma common_lower (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ ν) (hs : 0 < s) (hst : s ≤ t)
    (he : 0 < ε) (hi : Integrable f) (hn : ∀ x, 0 ≤ f x) (hl : ∀ x, f x ≤ 1) :
    heatOverlap f s μ ν -
      (∫ x, f x)*(allowance ε (spread a μ s s)+allowance ε (spread a ν s s)) ≤
      ∫ ω, blend a d μ ν t ω ∂base a := by
  have hm := hi.mul_bdd ((Joint.M_space hs μ).min
      (Joint.M_space hs ν)).aestronglyMeasurable (ae_of_all _ (min_M_bound hs μ ν))
  refine le_trans ?_ (blend_lower ha hd μ ν hs hst)
  rw [heatOverlap,← integral_mul_const,← integral_sub hm (hi.mul_const _)]
  refine integral_mono_ae (hm.sub (hi.mul_const _)) (overlap_int ha hd μ ν hs).integral_prod_right ?_
  filter_upwards [common_point ha hd μ ν hs he] with x hx
  rw [← mul_sub]
  refine le_trans (mul_le_mul_of_nonneg_left hx (hn x)) (mul_le_of_le_one_left ?_ (hl _))
  exact integral_nonneg fun ω => le_min (density_nn _ _ _ _ _ _) (density_nn _ _ _ _ _ _)

end StableHeat.Cut
