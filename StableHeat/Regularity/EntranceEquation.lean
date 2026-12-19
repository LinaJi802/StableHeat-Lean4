import StableHeat.Regularity.InteriorFlow
import StableHeat.Regularity.Rigidity

/-! Derive the profile equation from scaling and classical regularity. The Gaussian comparison selects the unique positive solution. -/
noncomputable section
namespace StableHeat.Entrance
open Set Real MeasureTheory Filter Topology Heat
variable {a t s x y L A B R : ℝ} {f g : ℝ → ℝ} (P : Profile a)

lemma U_time_one (he : Function.Even P.F) (x) :
    HasDerivAt (fun t => U a t x) (-p a * U a 1 x - x/2 * deriv (U a 1) x) 1 := by
  have hg : HasDerivAt (fun t : ℝ => x/√t) (-x/2) 1 := by
    apply ((hasDerivAt_const (1:ℝ) x).div
      (hasDerivAt_sqrt (by norm_num : (1:ℝ) ≠ 0)) (by simp)).congr_deriv
    norm_num
    ring
  have h : HasDerivAt (U a 1) (deriv (U a 1) x) (x/√1) := by
    simpa using (U_regular P he zero_lt_one x).1.hasDerivAt
  have hf : HasDerivAt (fun t : ℝ => t^(-p a)) (-p a) 1 := by
    simpa using (hasDerivAt_id' (1:ℝ)).rpow_const (p:=-p a) (.inl one_ne_zero)
  have hq := (hf.mul (h.comp 1 hg))
  refine (hq.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [Function.comp_apply,sqrt_one,div_one,one_rpow]
    ring
  filter_upwards [lt_mem_nhds (zero_lt_one : (0:ℝ)<1)] with t ht
  exact U_scaling P he ht x

theorem solves (he : Function.Even P.F) : Rigidity.Solves a (U a 1) := by
  refine ⟨U_positive P he,fun x => (U_regular P he zero_lt_one x).1.hasDerivAt,fun x => ?_⟩
  obtain ⟨_,hd,ht⟩ := U_regular P he zero_lt_one x
  apply hd.hasDerivAt.congr_deriv
  linarith only [ht.unique (U_time_one P he x)]

lemma profile_upper : ∃ C > 0, Rigidity.gaussianBound P.F C := by
  obtain ⟨C,hC,h⟩ := P.above (3/8) (by norm_num) (by norm_num)
  refine ⟨C,hC,fun x => (h x).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg x))) hC.le

theorem identify (he : Function.Even P.F) : U a 1 = P.F := by
  obtain ⟨C,_,hC⟩ := profile_upper P
  apply Rigidity.positive_unique P.range_a.1 (solves P he) (Rigidity.of_profile P)
    (A:=C) _ hC
  intro x
  have h := U_upper P he zero_lt_one x
  rw [P.self_one] at h
  exact h.trans (hC x)

theorem point_limit (he : Function.Even P.F) (x) :
    Tendsto (fun L : ℝ => pointV a L 1 x) atTop (𝓝 (P.F x)) := by
  simpa only [identify P he] using tendsto_U P he zero_lt_one x

end StableHeat.Entrance
