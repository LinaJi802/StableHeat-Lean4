import StableHeat.Approx.Dense
import StableHeat.Poisson.Adapted

/-! Converting summable deviations into simultaneous a.e. convergence
and a single integrable dominating function. -/
noncomputable section
namespace StableHeat
open Set MeasureTheory Filter Topology
open scoped ENNReal
variable {S : Type*} [MeasurableSpace S] {μ : Measure S}
  {F : ℕ → S → ℝ}

def dime (n : ℕ) := ((2:ℝ≥0∞)⁻¹)^n
lemma dime_pos (n) : 0 < dime n := pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by norm_num)))

theorem series (hm : ∀ n, Measurable (F n)) (hn : ∀ n x, 0 ≤ F n x)
    (hb : ∀ n, (∫⁻ x, ENNReal.ofReal (F n x) ∂μ) ≤ dime n) :
    ∃ B, Integrable B μ ∧ ∀ᵐ x ∂μ, (∀ n, F n x ≤ B x) ∧
      Tendsto (fun n => F n x) atTop (𝓝 0) := by
  let g := fun n x => ENNReal.ofReal (F n x)
  let b := fun x => ∑' n, g n x
  have mg (n) : Measurable (g n) := (hm n).ennreal_ofReal
  have mb : Measurable b := Measurable.tsum mg
  have hi : (∫⁻ x, b x ∂μ) < ∞ := by
    unfold b
    rw [lintegral_tsum fun n => (mg n).aemeasurable]
    exact (tsum_le_tsum (g := dime) (f := fun n => ∫⁻ x, g n x ∂μ) hb).trans_lt (ENNReal.tsum_geometric_two.trans_lt
      (by norm_num))
  refine ⟨fun x => (b x).toReal,⟨mb.ennreal_toReal.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => ENNReal.toReal_nonneg)).mpr
    ((lintegral_mono fun _ => ENNReal.ofReal_toReal_le).trans_lt hi)⟩,?_⟩
  filter_upwards [ae_lt_top mb hi.ne] with x hx
  constructor
  · intro n
    have he : g n x ≤ b x := le_tsum (fun n => g n x) n
    simpa only [g,ENNReal.toReal_ofReal (hn _ _)] using ENNReal.toReal_mono hx.ne he
  · have hh := (ENNReal.summable_toReal (f := fun n => g n x) hx.ne).tendsto_atTop_zero
    simpa only [g,ENNReal.toReal_ofReal (hn _ _)] using hh

theorem dev_series {f : S → ℝ} (hf : Measurable f) (hi : Integrable f μ)
    (hm : ∀ n, Measurable (F n)) (hb : ∀ n, dev μ f (F n) ≤ dime n) :
    (∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x))) ∧
    ∃ B, Integrable B μ ∧ ∀ n, ∀ᵐ x ∂μ, ‖F n x‖ ≤ B x := by
  obtain ⟨B,hB,h⟩ := series (μ := μ) (F := fun n x => |f x - F n x|)
    (fun n => continuous_abs.measurable.comp (hf.sub (hm n))) (fun _ _ => abs_nonneg _)
    (fun n => by simpa only [dev,Real.eNorm_eq_ofReal_abs] using hb n)
  refine ⟨h.mono fun x hx => tendsto_iff_dist_tendsto_zero.mpr ?_,
    fun x => |f x| + B x,hi.abs.add hB,fun n => ?_⟩
  · simp only [Real.dist_eq,abs_sub_comm (F _ _)]; exact hx.2
  · filter_upwards [h] with x hx
    rw [Real.norm_eq_abs]
    have he := abs_sub (f x) (f x - F n x)
    rw [sub_sub_cancel] at he
    exact he.trans (add_le_add le_rfl (hx.1 n))
end StableHeat
