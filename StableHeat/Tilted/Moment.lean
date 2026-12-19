import StableHeat.Tilted.Variation

/-! Dominated differentiation of the conditional joint Laplace bound. -/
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


open Mix (grid grid_lim grid_pos grid_le)

omit [IsProbabilityMeasure P] in
lemma Twin.obs (H : Twin N μ η X Y u u') (hs : 0 ≤ s) (hf : BB f) :
    Measurable[ℱ s] (fun ω => observe (Y s ω) f) :=
  ((eval_meas hf).comp (H.low.adapted _ hs)).neg.exp

lemma obs_int {Z : Ω → State} (hm : Measurable Z) (hf : Data f) :
    Integrable (fun ω => observe (Z ω) f) P :=
  Integrable.of_bound ((eval_meas hf.toBB).comp hm).neg.exp.aestronglyMeasurable 1
    (ae_of_all _ fun ω => by
      change ‖observe (Z ω) f‖ ≤ 1
      rw [Real.norm_eq_abs,abs_of_nonneg (obs_mem _ hf).1]
      exact (obs_mem _ hf).2)

lemma Twin.quote_lim (H : Twin N μ η X Y u u') (hr : r ∈ Icc (0:ℝ) t) (ht : t ≤ 1)
    (hf : Data f) (hc : Continuous f) (A : Set Ω) :
    Tendsto (fun n => ∫ ω in A, quote a (grid n) t f X Y r ω ∂P) atTop
      (𝓝 (∫ ω in A, capital X Y r ω * observe (Y r ω) (functionV a f (t-r)) ∂P)) := by
  have hd n := constant_data (grid_pos n).le
  have hg n := hf.add (hd n)
  have hi (n) : Measurable (quote a (grid n) t f X Y r) :=
    ((H.read _ 1 (rev_absorbs H.ha (hd n) continuous_const t)
      (rev_absorbs H.ha (hg n) (hc.add continuous_const) t) hr).div_const _).mono (ℱ.le _) le_rfl
  have he (n ω) : quote a (grid n) t f X Y r ω =
      gap (grid n^2) (difference (X r ω) (Y r ω) (functionV a (fun _ => grid n) (t-r)))/grid n *
        observe (Y r ω) (functionV a (fun y => f y + grid n) (t-r)) := by
    rw [quote,score,tilt,rpow_one,observe,revFlow,revFlow]
    ring
  have ho := H.order.mono (fun _ h => h r ⟨hr.1,hr.2.trans ht⟩)
  refine tendsto_integral_of_dominated_convergence (fun ω => 1+capital X Y r ω)
    (fun n => (hi n).aestronglyMeasurable)
    (((integrable_const _).add (H.cap_int ⟨hr.1,hr.2.trans ht⟩)).integrableOn) ?_ ?_
  · intro n
    filter_upwards [ae_restrict_of_ae ho] with ω hw
    rw [he,Real.norm_eq_abs]
    have hn := nonneg hw ((hd n).sol H.ha (t-r))
    have hp := (gap_pos (sq_pos_of_pos (grid_pos n)) hn)
    have hu := obs_mem (Y r ω) ((hg n).sol H.ha (t-r))
    rw [abs_of_nonneg (mul_nonneg (div_nonneg hp.le (grid_pos n).le) hu.1)]
    refine (mul_le_of_le_one_right (div_nonneg hp.le (grid_pos n).le) hu.2).trans ?_
    exact (linear_scale H.ha (grid_pos n) (sub_nonneg.mpr hr.2) hw).2.trans
      (add_le_add_left (grid_le n) _)
  · filter_upwards [ae_restrict_of_ae ho] with ω hw
    simp only [he]
    exact (linear_lim H.ha (sub_nonneg.mpr hr.2) hw).mul
      (Real.continuous_exp.continuousAt.tendsto.comp (vary_lim H.ha hf (t-r) (Y r ω)).neg)

namespace Share
variable (q₀ : Share H m₀)
local notation "Q₀" => shifted P X Y m₀
include q₀

lemma forward (hs : 0 ≤ s) (hle : s ≤ t) (ht : t ≤ 1)
    (hA : MeasurableSet[ℱ s] A) (hf : Data f) (hc : Continuous f) (hb : ∀ y, f y ≤ C) :
    (∫ ω in A, observe (Y t ω) f ∂Q₀) ∈
      Icc (exp (-((t-s)*C^(a-1)))*(∫ ω in A, observe (Y s ω) (functionV a f (t-s)) ∂Q₀))
        (∫ ω in A, observe (Y s ω) (functionV a f (t-s)) ∂Q₀) := by
  have h₁ := H.quote_lim ⟨hs,hle⟩ ht hf hc A
  have h₂ := H.quote_lim (t := t) ⟨hs.trans hle,le_rfl⟩ ht hf hc A
  rw [sub_self,functionV_nonpos le_rfl] at h₂
  have h₃ := (grid_lim.const_add C).rpow_const (p := a-1) (.inr (sub_nonneg.mpr H.ha.1.le))
  rw [add_zero] at h₃
  have hi n := H.forward hs hle ht hA (grid_pos n) hf hc hb
  rw [q₀.restrict ⟨hs.trans hle,ht⟩ (H.obs (hs.trans hle) hf.toBB) (ℱ.mono hle _ hA),
    q₀.restrict ⟨hs,hle.trans ht⟩ (H.obs hs (hf.sol H.ha _).toBB) hA,← mul_div_assoc]
  exact ⟨div_le_div_of_nonneg_right (le_of_tendsto_of_tendsto
    ((Real.continuous_exp.continuousAt.tendsto.comp (h₃.const_mul (t-s)).neg).mul h₁) h₂ (Eventually.of_forall fun n => (hi n).1))
      q₀.positive.le,div_le_div_of_nonneg_right (le_of_tendsto_of_tendsto h₂ h₁
        (Eventually.of_forall fun n => (hi n).2)) q₀.positive.le⟩

end Share
end StableHeat.Growth
