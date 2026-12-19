import checks.VariationTrace

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Smoothing
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D ε δ : ℝ} {f g : ℝ → ℝ} {u v F G : SpaceTime}
variable (H : Input a L f)
include H

theorem Input.B_trace (hg : BB g) (hc : Continuous g) :
    Tendsto (fun t => ∫ x, B a L f t x * g x) (𝓝[>] 0) (𝓝 (g 0)) := by
  obtain ⟨c,hc',he⟩ := H.B_gaussian
  obtain ⟨D,hD⟩ := hg.bound
  have h₁ := ((P_time hg hc 0).continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have h₂ := (((E_cont c).continuousWithinAt (x := 0) (s := Ioi 0)).tendsto.sub_const 1).mul_const D
  rw [P_zero] at h₁
  rw [E_zero,sub_self,zero_mul] at h₂
  have hl := h₁.sub h₂
  have hr := h₁.add h₂
  rw [sub_zero] at hl
  rw [add_zero] at hr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hr ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have hh := (abs_le.mp (H.B_error hg hD hc' (he _ ht) ht)).1
    linarith only [hh]
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hh := (abs_le.mp (H.B_error hg hD hc' (he _ ht) ht)).2
  linarith only [hh]

theorem Input.linearization (hL : 0 < L) :
    (∀ t > 0, ∀ x, HasDerivAt (fun b => Y a b f t x) (B a L f t x) L) ∧
    Pointwise (B a L f) (variation a L f) ∧
    (∀ t > 0, ∀ x, B a L f t x ∈ Icc 0 (K t x)) ∧
    (∀ g, BB g → Continuous g →
      Tendsto (fun t => ∫ x, B a L f t x * g x) (𝓝[>] 0) (𝓝 (g 0))) :=
  ⟨fun _ ht => H.differentiate_by_series hL ht,H.B_classical hL,
    fun _ ht => H.B_bounds ht,fun _ => H.B_trace⟩

end StableHeat.Mix

#print axioms StableHeat.Mix.Input.B_trace
#print axioms StableHeat.Mix.Input.linearization

