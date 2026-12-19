import checks.FadeSpeed

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {b : ℝ} {j H g : ℝ → ℝ}
variable (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 < C) (hb : 1 < b)
include ha hc hb

omit ha hc hb in
lemma fade_meas (a C b u : ℝ) :
    Measurable (fade a C b u) ∧ Measurable (fadeRate a C b u) := by
  have hf : Measurable (fade a C b u) :=
    (survival_meas a C b).comp (measurable_const.sub measurable_id)
  refine ⟨hf,Measurable.mul (f := fun v => lossRate a C b (u-v)) ?_ hf⟩
  unfold lossRate ceilingRate denom
  fun_prop

lemma survival_rule (u s) :
    WeightRule s u (fade a C b u s) (weightAt a C b u s) (weightRate a C b u s) := by
  refine ⟨fun j => by rw [weightAt,chi_start,mul_one],?_,?_⟩
  · let R := fun q : ℝ × ℝ × ℝ => 1 - q.2.1 / price a b
    have hr : Measurable R := by unfold R; fun_prop
    refine ⟨fun q => fadeRate a C b u q.1 * max 0 (R q) +
      fade a C b u q.1 * (if 0 < R q then -((1+q.2.2)/price a b) else 0),?_,fun _ _ => rfl⟩
    obtain ⟨hf,hg⟩ := fade_meas a C b u
    exact ((hg.comp measurable_fst).mul (measurable_const.max hr)).add
      ((hf.comp measurable_fst).mul (Measurable.ite (measurableSet_lt measurable_const hr)
        (by fun_prop) measurable_const))
  intro t j hst htu hi hn
  have hp := zero_lt_one.trans hb
  have hh := weight_scalar hc hb hst htu hi hn a
  have hf := fade_scalar hc hp hst htu a
  have hχ := chi_scalar (price_pos hb a) hst hi hn
  refine ⟨hh,(integral_mono_ae (hh.int hst).abs ((hf.int hst).sub (hχ.int hst)) ?_).trans ?_⟩
  · filter_upwards [hn,ae_restrict_mem measurableSet_Ioc] with x hx hv
    exact fade_bound ha hc hb (hv.2.trans htu)
      (hn.filter_mono (ae_mono (Measure.restrict_mono_set volume (Ioc_subset_Ioc_right hv.2)))) hx
  rw [integral_sub' (hf.int hst) (hχ.int hst),hf.integral hst,hχ.integral hst,chi_start]
  have h₀ : 0 < fade a C b u s := exp_pos _
  have h₁ : fade a C b u t ≤ 1 := (surv_range ha hc hp (sub_nonneg.mpr htu)).2
  linarith only [h₀,h₁,(chi_range (price_pos hb a) hn).1]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.fade_meas
#print axioms StableHeat.Growth.Sampling.Quadratic.survival_rule

