import StableHeat.SPDE.Duhamel

/-! Time reversal of bounded fields and integration against a finite state. -/
noncomputable section
namespace StableHeat.SPDE
open Real Set Filter MeasureTheory Topology Heat
variable {u F : Surface} {B T s t : ℝ}

def reverse (T : ℝ) (u : Surface) : Surface := fun r => u (T-r)
def forcing (u F : Surface) : Surface := fun r x => F r x - 1/2 * Lap u r x

namespace Field
lemma regular (h : Field u) (T : ℝ) : Regular T u := by
  obtain ⟨B,hB,hb⟩ := h.bound
  exact ⟨fun r _ => h.space r,fun x => (h.time x).continuousOn,B,hB,fun r _ => hb r⟩

lemma turn (h : Field u) (T) : Field (reverse T u) := by
  obtain ⟨B,hB,hb⟩ := h.bound
  exact ⟨h.meas.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd),
    fun _ => h.space _,fun x => (h.time x).comp (continuous_const.sub continuous_id),
    B,hB,fun _ => hb _⟩

lemma force (hl : Field (Lap u)) (hF : Field F) : Field (forcing u F) := by
  obtain ⟨B,hB,hb⟩ := hl.bound
  obtain ⟨C,hC,hc⟩ := hF.bound
  refine ⟨hF.meas.sub (measurable_const.mul hl.meas),
    fun r => (hF.space r).sub (continuous_const.mul (hl.space r)),
    fun x => (hF.time x).sub (continuous_const.mul (hl.time x)),
    C+1/2*B,by positivity,fun r x => ?_⟩
  apply (abs_sub _ _).trans
  apply add_le_add (hc _ _)
  rw [abs_mul,abs_of_pos (show (0:ℝ) < 1/2 by norm_num)]
  exact mul_le_mul_of_nonneg_left (hb _ _) (by norm_num)

lemma evaluate (h : Field u) (hF : Field F)
    (he : ∀ y, u t y - u s y = ∫ r in Ioc s t, F r y) (μ : State) :
    eval μ (u t) - eval μ (u s) = ∫ r in Ioc s t, eval μ (F r) := by
  obtain ⟨B,_,hb⟩ := hF.bound
  have hi : Integrable (Function.uncurry F) ((volume.restrict (Ioc s t)).prod (μ : Measure ℝ)) :=
    Integrable.of_bound hF.meas.aestronglyMeasurable B (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]; exact hb _ _)
  unfold eval
  rw [← integral_sub (h.bb t).integrable (h.bb s).integrable,integral_integral_swap hi]
  exact integral_congr_ae (ae_of_all _ he)

lemma reverse_primitive (hl : Field (Lap u)) (hF : Field F)
    (he : ∀ t ≥ 0, ∀ x, (∫ r in Ioc 0 t, 1/2 * Lap u r x - F r x) = u t x - u 0 x)
    (hst : s ≤ t) (ht : t ≤ T) (x) :
    reverse T u t x - reverse T u s x = ∫ r in Ioc s t, reverse T (forcing u F) r x := by
  let H := fun r => 1/2 * Lap u r x - F r x
  have hc : Continuous H := (continuous_const.mul (hl.time x)).sub (hF.time x)
  have h (v : ℝ) (hv : 0 ≤ v) : (∫ r in 0..v, H r) = u v x - u 0 x := by
    rw [intervalIntegral.integral_of_le hv]; exact he _ hv _
  have h₁ := sub_nonneg.mpr ht
  have h₂ := sub_nonneg.mpr (hst.trans ht)
  have e := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 (T-t)) (hc.intervalIntegrable _ (T-s))
  rw [h _ h₁,h _ h₂] at e
  have eq : (fun r => reverse T (forcing u F) r x) = fun r => - H (T-r) := by
    ext r; simp only [H,reverse,forcing,neg_sub]
  rw [eq,← intervalIntegral.integral_of_le hst,intervalIntegral.integral_neg,
    intervalIntegral.integral_comp_sub_left H T]
  unfold reverse
  linarith

end Field
end StableHeat.SPDE
