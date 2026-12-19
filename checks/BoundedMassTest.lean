import checks.JointEnergyRise

noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d h s t r T L K ε δ k x y C : ℝ} {f g : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u v} {D : ℝ → Ω → ℝ} {m₀ : ℝ} {U : Ω → ℝ}


namespace Dyadic
open Mix (grid grid_pos grid_le grid_anti grid_succ grid_zero grid_ratio)
variable {z V B ξ j₀ : ℝ} {φ ψ : ℝ → ℝ} {F G : Surface} {J i j : ℕ}


def massTest (k x : ℝ) := (1-exp (-(k*x)))/k

lemma massTest_mem (hk : 0 < k) (hx : 0 ≤ x) :
    massTest k x ∈ Icc (0:ℝ) x := by
  refine ⟨div_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg hk.le hx)))) hk.le,(div_le_iff₀ hk).mpr ?_⟩
  linarith only [add_one_le_exp (-(k*x))]

lemma massTest_limit (x) :
    Tendsto (fun k => massTest k x) (𝓝[>] (0:ℝ)) (𝓝 x) := by
  have h := ((hasDerivAt_const (0:ℝ) (1:ℝ)).sub
    (((hasDerivAt_id' (0:ℝ)).mul_const x).neg.exp)).tendsto_slope_zero
  simpa [massTest,div_eq_inv_mul] using h.mono_left (nhdsGT_le_nhdsNE (0:ℝ))

lemma fade (hx : 0 ≤ x) : exp (-x) ∈ Icc (0:ℝ) 1 :=
  ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr hx)⟩

lemma damped (x : ℝ) : exp (-x)*x ≤ 1 := by
  rw [exp_neg,mul_comm,← div_eq_mul_inv,div_le_one (exp_pos _)]
  linarith only [add_one_le_exp x]

lemma seen_bound (S : Scene f g) (ha : 1 < a) (hφ : Data φ) (hb : ∀ y, φ y ≤ C) :
    exp (-pair g φ)*ownTerm a φ g ∈ Icc (0:ℝ) (C^(a-1)) := by
  have hc := (hφ.nn 0).trans (hb 0)
  refine ⟨mul_nonneg (exp_pos _).le (ownTerm_nn S ha hφ),
    (mul_le_mul_of_nonneg_left (ownTerm_bound S ha hφ hb) (exp_pos _).le).trans ?_⟩
  rw [mul_left_comm]
  exact mul_le_of_le_one_right (rpow_nonneg hc _) (damped _)

end Dyadic

end StableHeat.Growth

#print axioms StableHeat.Growth.Dyadic.massTest_mem
#print axioms StableHeat.Growth.Dyadic.massTest_limit
#print axioms StableHeat.Growth.Dyadic.fade
#print axioms StableHeat.Growth.Dyadic.damped
#print axioms StableHeat.Growth.Dyadic.seen_bound

