import checks.TotalRectangle

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Function
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D δ : ℝ} {f g : ℝ → ℝ} {u v F G V : SpaceTime}
  {A b : ℝ → ℝ} {i j n : ℕ}

open SPDE Poisson
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {μ : State} {X : Path Ω} {w : Density Ω}
variable {h c R τ ε : ℝ}

lemma invert_pulse (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) (hL : pulse a τ ≤ L) :
    ∃ ε ∈ Ioc 0 τ, pulse a ε = L ∧ L^(-q a (Lambda a)) = ε^ρ a (Lambda a) := by
  have hp := (pulse_pos a hτ).trans_le hL
  have hg := gamma_pos ha
  let ε := L^(-γ a)⁻¹
  have he : 0 < ε := rpow_pos_of_pos hp _
  have hh : pulse a ε = L := by
    rw [pulse,show ε = L^(-γ a)⁻¹ from rfl,← rpow_mul hp.le,
      inv_mul_cancel₀ (neg_ne_zero.mpr hg.ne'),rpow_one]
  have h₁ : ε ≤ τ := by
    by_contra! hv
    have hx : pulse a ε < pulse a τ := rpow_lt_rpow_of_neg hτ hv (neg_neg_of_pos hg)
    exact (hh.symm.trans_lt hx).not_ge hL
  refine ⟨ε,⟨he,h₁⟩,hh,?_⟩
  rw [← hh,pulse,← rpow_mul he.le,neg_mul_neg,gamma_q ha]

def weightedPoint (P : Measure Ω) (w : Density Ω) (t x L : ℝ) :=
  ∫ ω, L * w t ω x * exp (-(L * w t ω x)) ∂P

theorem weighted_box (S : Solution N μ X w) (ha : a ∈ Ioo (1:ℝ) 2) (hμ : μ ≠ 0)
    (hτ : 0 < τ) (hT : τ ≤ T) (R : ℝ) :
    ∃ c > 0, ∃ C > 0, ∀ {t x L}, DensityPoint P X w t x →
      t ∈ Icc τ T → |x| ≤ R → pulse a τ ≤ L →
      weightedPoint P w t x L ∈ Icc (c*L^(-q a (Lambda a))) (C*L^(-q a (Lambda a))) := by
  obtain ⟨M⟩ := model ha
  obtain ⟨c,hc,C,hC,h⟩ := M.total_on_box hμ S hτ hT R
  refine ⟨c,hc,C,hC,?_⟩
  intro t x L hx ht hz hL
  obtain ⟨ε,he,hh,heq⟩ := invert_pulse ha hτ hL
  rw [heq,← hh]
  exact h hx ht hz he.1 (he.2.trans ht.1)

end StableHeat.Mix

#print axioms StableHeat.Mix.invert_pulse
#print axioms StableHeat.Mix.weighted_box

