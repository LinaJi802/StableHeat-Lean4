import checks.TiltFactor

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D ε δ : ℝ} {f g : ℝ → ℝ} {u v F G : SpaceTime}
open SPDE Poisson
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {μ : State} {X : Path Ω} {w : Density Ω}
variable {h b c R : ℝ} {I : Window h l}

lemma total_terminal (S : Solution N μ X w) (hd : DensityPoint P X w T x)
    (ha : a ∈ Ioo (1:ℝ) 2) (he : 0 < ε) (ht : 0 < T) :
    total P a ε w T x =
      ε^ρ a (Lambda a) * amp (Lambda a) T *
        Z μ x (Y a (pulse a ε) zero T) * terminal μ a ε T x zero := by
  rw [← amount_zero P X,amount_terminal S hd ha he ht data_zero
    (by exact continuous_const),damping_zero,one_mul]

theorem Model.total_asymp (M : Model a) (hμ : μ ≠ 0) (S : Solution N μ X w) :
    ∃ c > 0, ∃ C > 0, ∀ {ε T x}, DensityPoint P X w T x →
      T ∈ Icc (1:ℝ) 2 → |x| ≤ 1 → ε ∈ Ioc (0:ℝ) 1 →
      total P a ε w T x ∈ Icc (c*ε^ρ a (Lambda a)) (C*ε^ρ a (Lambda a)) ∧
      Spot N μ X w ε T x := by
  obtain ⟨D,hD,hd⟩ := M.terminal_lower hμ
  obtain ⟨B,_,hb⟩ := dirac_bound M.ha
  have hp := amp_pos (Lambda a) (show (0:ℝ) < 2 by norm_num)
  let c := amp (Lambda a) 2 * exp (-(B*mass μ)) * D
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,M.edge * mass μ,mul_pos M.edge_pos (mass_pos hμ),?_⟩
  intro ε T x hT ht hx he
  have ht' := zero_lt_one.trans_le ht.1
  have H : Input a (pulse a ε) zero := ⟨M.ha,(pulse_pos _ he.1).le,data_zero⟩
  have hv := rpow_pos_of_pos he.1 (ρ a (Lambda a))
  have hlo := hd ε he T ht.1 x hx
  have hhi := M.terminal_upper he (he.2.trans ht.1) data_zero μ x
  have hZ := Z_bd μ x (H.evolved ht')
  have heq := total_terminal S hT M.ha he.1 ht'
  have hl : c*ε^ρ a (Lambda a) ≤ total P a ε w T x := by
    rw [heq,mul_comm c,show c = amp (Lambda a) 2 * exp (-(B*mass μ)) * D from rfl,← mul_assoc,← mul_assoc]
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_nonpos ht' ht.2 (by linarith [M.lam] : -(Lambda a+1/2) ≤ 0)) hv.le)
      (exp_le_exp.mpr (neg_le_neg (obs_sup μ x (H.evolved ht')
        (hb _ (pulse_pos _ he.1).le _ ht.1)))) (exp_pos _).le
        (mul_nonneg hv.le (amp_pos _ ht').le)) hlo hD.le
          (mul_nonneg (mul_nonneg hv.le (amp_pos _ ht').le) hZ.1.le)
  refine ⟨⟨hl,?_⟩,S,M.ha,hT,ht,hx,he,(mul_pos hc hv).trans_le hl⟩
  rw [heq,mul_comm (M.edge * mass μ)]
  exact mul_le_mul ((mul_le_of_le_one_right (mul_nonneg hv.le (amp_pos _ ht').le)
    hZ.2).trans (mul_le_of_le_one_right hv.le (amp_bound M.ha ht.1))) hhi.2 hhi.1 hv.le

end StableHeat.Mix

#print axioms StableHeat.Mix.total_terminal
#print axioms StableHeat.Mix.Model.total_asymp

