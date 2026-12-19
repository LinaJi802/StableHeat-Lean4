import checks.StrictControl

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Heat Bands
variable {a b c d e h s t τ T r x y z C Q L : ℝ}
  {f g : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Poisson.Noise a P ℱ} {X Y : SPDE.Path Ω} {u v : SPDE.Density Ω}
  {U V R : Ω → ℝ} {w : Ω}
open Both Geometric
variable {k B H₀ ε ξ δ : ℝ}

theorem strict_average (θ : Measure ℝ) [IsFiniteMeasure θ] (T : ℝ) (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (E : Ground a) (hτ : 0 < τ) (hk : 1 ≤ k) (hξ : 0 < ξ) :
    ∃ C > 0, ∀ h > 0,
      ENNReal.ofReal (h^(-Rr a)) * (∫⁻ w, ENNReal.ofReal (restricted a k h u v w) ∂zone θ P τ T)
        ≤ ENNReal.ofReal ξ + ENNReal.ofReal C * I θ P τ T E u v h := by
  obtain ⟨B,hB,hb⟩ := cost_average θ T hx hy ha hτ hk (exponent_pos ha)
  have he := div_pos hξ hB
  obtain ⟨C,hC,hc⟩ := strict_control ha E (zero_lt_one.trans_le hk) he
  refine ⟨C,hC,fun h hh => ?_⟩
  have H := ((hb h hh).scale he.le).scale (rpow_nonneg hh.le (-Rr a))
  have hb' : h^(-Rr a)*(ξ/B*(B*h^Rr a)) = ξ := by
    rw [rpow_neg hh.le]
    have hr := rpow_pos_of_pos hh (Rr a)
    field_simp
  have h' := H.bigger hb'.le
  have hL : (∫⁻ w, ENNReal.ofReal (restricted a k h u v w) ∂zone θ P τ T) ≤
      (∫⁻ w, ENNReal.ofReal (ξ/B*truncatedProfileCost a (exponent a) k h u v w) ∂zone θ P τ T) +
        ENNReal.ofReal C * ∫⁻ w, Geometric.integrand E u v h w ∂zone θ P τ T := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_add_left' ((hb h hh).scale he.le).int.aemeasurable.ennreal_ofReal]
    apply lintegral_mono_ae
    filter_upwards [site_slices θ hx hτ.le T,site_slices θ hy hτ.le T] with w hs ht
    exact hc _ _ (rescaled_slice a hh w.1 hs.slice) (rescaled_slice a hh w.1 ht.slice)
  refine (mul_le_mul_right hL _).trans ?_
  rw [mul_add,mul_left_comm _ (ENNReal.ofReal C),I]
  apply add_le_add_left
  have hd := h'.cap
  simpa only [ENNReal.ofReal_mul (rpow_nonneg hh.le (-Rr a)),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] using hd

end Details

end Manuscript

#print axioms Manuscript.Details.strict_average
