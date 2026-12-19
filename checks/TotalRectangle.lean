import checks.TerminalStrip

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

/-- Uniform in time and space, and in the entire interval 0 < ε ≤ t.
No mass assumption on the spatial rectangle itself is needed. -/
theorem Model.total_on_box (M : Model a) (hμ : μ ≠ 0) (S : Solution N μ X w)
    (hτ : 0 < τ) (hT : τ ≤ T) (R : ℝ) :
    ∃ c > 0, ∃ C > 0, ∀ {ε t x}, DensityPoint P X w t x →
      t ∈ Icc τ T → |x| ≤ R → 0 < ε → ε ≤ t →
      total P a ε w t x ∈ Icc (c*ε^ρ a (Lambda a)) (C*ε^ρ a (Lambda a)) := by
  obtain ⟨D,hD,hd⟩ := M.terminal_strip hμ hτ R
  obtain ⟨B,_,hb⟩ := dirac_on_strip M.ha hτ
  have hp := amp_pos (Lambda a) (hτ.trans_le hT)
  let c := amp (Lambda a) T * exp (-(B*mass μ)) * D
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,amp (Lambda a) τ * (Gap.normCeiling M * mass μ),
    mul_pos (amp_pos _ hτ) (mul_pos (Gap.ceiling_pos M) (mass_pos hμ)),?_⟩
  intro ε t x hX ht hx he hs
  have ht' := hτ.trans_le ht.1
  have H : Input a (pulse a ε) zero := ⟨M.ha,(pulse_pos _ he).le,data_zero⟩
  have hv := rpow_pos_of_pos he (ρ a (Lambda a))
  have hlo := hd he hs ht.1 hx
  have hhi := M.terminal_ceiling he hs data_zero μ x
  have hZ := Z_bd μ x (H.evolved ht')
  have hn : -(Lambda a+1/2) ≤ 0 := by linarith [M.lam]
  rw [total_terminal S hX M.ha he ht']
  constructor
  · rw [mul_comm c,show c = amp (Lambda a) T * exp (-(B*mass μ)) * D from rfl,
      ← mul_assoc,← mul_assoc]
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_nonpos ht' ht.2 hn) hv.le)
      (exp_le_exp.mpr (neg_le_neg (obs_sup μ x (H.evolved ht')
        (hb _ (pulse_pos _ he).le _ ht.1)))) (exp_pos _).le
        (mul_nonneg hv.le (amp_pos _ ht').le)) hlo hD.le
          (mul_nonneg (mul_nonneg hv.le (amp_pos _ ht').le) hZ.1.le)
  rw [mul_comm _ (ε^ρ a (Lambda a)),← mul_assoc _ _ (Gap.normCeiling M * mass μ)]
  exact mul_le_mul ((mul_le_of_le_one_right (mul_nonneg hv.le (amp_pos _ ht').le)
    hZ.2).trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hτ ht.1 hn) hv.le))
      hhi.2 hhi.1 (mul_nonneg hv.le (amp_pos _ hτ).le)

end StableHeat.Mix

#print axioms StableHeat.Mix.Model.total_on_box

