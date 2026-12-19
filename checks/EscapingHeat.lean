import checks.EscapingGaussian

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE
variable {a b c d l s t r T L ε δ h x y z C D R : ℝ} {f g : ℝ → ℝ} {μ : State}
variable {U V : SpaceTime} {ι : Type*} {L' : Filter ι} {X Y τ : ι → ℝ}

lemma AtInfinity.add (h : AtInfinity f) (k : AtInfinity g) :
    AtInfinity (fun z => f z + g z) := by
  simpa only [AtInfinity,add_zero] using! Tendsto.add h k

lemma escape_sum (hx : Tendsto (fun i => |X i|) L' atTop) (hy : Tendsto Y L' (𝓝 y)) :
    Tendsto (fun i => |X i + Y i|) L' atTop := by
  apply tendsto_atTop_mono _ (hx.atTop_add hy.abs.neg)
  intro i
  simpa only [sub_eq_add_neg,neg_neg,abs_neg] using abs_sub_abs_le_abs_sub (X i) (-Y i)

lemma heat_escape [L'.IsCountablyGenerated] (hf : BB f) (hc : AtInfinity f)
    (hx : Tendsto (fun i => |X i|) L' atTop) (hτ : Tendsto τ L' (𝓝 t)) :
    Tendsto (fun i => P (τ i) f (X i)) L' (𝓝 0) := by
  obtain ⟨D,hD⟩ := hf.bound
  have hi : (∫ _ : ℝ, (0:ℝ) ∂Form.m) = 0 := integral_zero _ _
  rw [← hi]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => D)
    (.of_forall fun i => (hf.integral _ _).aestronglyMeasurable) _ (integrable_const _) _
  · exact .of_forall fun i => ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hD _
  · exact ae_of_all _ fun y =>
      Tendsto.comp hc (tendsto_comap_iff.mpr (escape_sum hx (hτ.sqrt.mul_const y)))

lemma Input.Y_escape [L'.IsCountablyGenerated] (H : Input a L f) (hc : AtInfinity f)
    (hx : Tendsto (fun i => |X i|) L' atTop) (hτ : Tendsto τ L' (𝓝 t)) (ht : 0 < t) :
    Tendsto (fun i => Mix.Y a L f (τ i) (X i)) L' (𝓝 0) := by
  have hh := ((kernel_escape hx hτ ht).const_mul L).add (heat_escape H.hf.toBB hc hx hτ)
  rw [mul_zero,zero_add] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
  · filter_upwards [hτ.eventually (lt_mem_nhds ht)] with i h
    exact H.nn h _
  · filter_upwards [hτ.eventually (lt_mem_nhds ht)] with i h
    exact H.le h _

end StableHeat.Mix

#print axioms StableHeat.Mix.AtInfinity.add
#print axioms StableHeat.Mix.heat_escape
#print axioms StableHeat.Mix.Input.Y_escape

