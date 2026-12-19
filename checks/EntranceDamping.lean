import checks.TwoScaleBound

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D ε δ : ℝ} {f g : ℝ → ℝ} {u v F G : SpaceTime}
open SPDE Poisson
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {μ : State} {X : Path Ω} {w : Density Ω}
variable {h b c R : ℝ} {I : Window h l}

lemma bound_small_power (ha : a ∈ Ioo (1:ℝ) 2) (hC : 0 < C)
    (hh : 0 < h) (ht : h ≤ T) (hL : L ∈ Ioc (0:ℝ) 1) :
    C*L*(h/T)^ρ a (Lambda a) ≤ C*L^(a-1) := by
  have hw := (omega_bounds ha).1.le.trans (omega_le_rho ha)
  have hp := hh.trans_le ht
  have hu := rpow_le_one (div_pos hh hp).le ((div_le_one hp).mpr ht) hw
  refine (mul_le_of_le_one_right (mul_nonneg hC.le hL.1.le) hu).trans
    (mul_le_mul_of_nonneg_left ?_ hC.le)
  exact (rpow_one L).symm.le.trans
    (rpow_le_rpow_of_exponent_ge hL.1 hL.2 (by linarith [ha.2]))

lemma lower_amount_ratio (ha : a ∈ Ioo (1:ℝ) 2) (he : 0 < ε) (hh : 0 < h) (ht : h ≤ T)
    (hL : L ∈ Ioc (0:ℝ) 1) (hC : 0 < C)
    (hy : obs μ x (fun z => Y a (pulse a ε) f T z - Y a (pulse a ε) zero T z) ≤
      C*L*(h/T)^ρ a (Lambda a))
    (hv : exp (-(C*L^(a-1))) * obs μ x (B a (pulse a ε) zero T) ≤
      obs μ x (B a (pulse a ε) f T))
    (hp : 0 < terminal μ a ε T x zero) :
    exp (-(2*C*L^(a-1))) ≤
      damping μ a ε T x f * terminal μ a ε T x f / terminal μ a ε T x zero := by
  have ht' := hh.trans_le ht
  have hd : exp (-(C*L^(a-1))) ≤ damping μ a ε T x f :=
    exp_le_exp.mpr (neg_le_neg (hy.trans (bound_small_power ha hC hh ht hL)))
  have hb : exp (-(C*L^(a-1))) * terminal μ a ε T x zero ≤ terminal μ a ε T x f := by
    rw [terminal_eq ht',terminal_eq ht',mul_left_comm]
    exact mul_le_mul_of_nonneg_left hv (termFactor_pos he ht').le
  rw [le_div_iff₀ hp,show -(2*C*L^(a-1)) = -(C*L^(a-1)) + -(C*L^(a-1)) by ring,
    exp_add,mul_assoc]
  exact mul_le_mul hd hb (mul_pos (exp_pos _) hp).le (exp_pos _).le

end StableHeat.Mix

#print axioms StableHeat.Mix.bound_small_power
#print axioms StableHeat.Mix.lower_amount_ratio

