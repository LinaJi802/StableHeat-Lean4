import checks.DominatedSecant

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


def ownTerm (a : ℝ) (φ g : ℝ → ℝ) := pair g (Growth.source a φ)

lemma energy_zero_term (φ f g : ℝ → ℝ) (a k) (x) (hg : 0 ≤ g x) (hv : 0 ≤ φ x)
    (ha : 1 < a) :
    amp a (fun _ => k) φ f g x ^ a - g x * φ x ^ a =
      (k * root a (f x) + φ x * root a (g x))^a - (φ x * root a (g x))^a := by
  rw [amp,mul_rpow hv (root_nonneg _ hg),root_pow (zero_lt_one.trans ha) hg,mul_comm (φ x ^ a)]

variable (S : Scene f g) (ha : 1 < a) (hφ : Data φ) (hb : ∀ y, φ y ≤ C)

include S ha hφ hb

lemma energy_expand (hk : k ∈ Ioc (0:ℝ) 1) :
    Dynkin.energy a (fun _ => k) φ f g =
      ownTerm a φ g + k * ∫ x, dPower a k φ f g x := by
  have hi := (dPower_budget S ha hφ hb hk).int
  have hj := S.low.integral (power_data hφ (zero_lt_one.trans ha).le).toBB
  rw [Dynkin.energy,ownTerm,pair,← integral_const_mul,← integral_add hj (hi.const_mul k)]
  apply integral_congr_ae
  filter_upwards with x
  rw [dPower,powerSlope,mul_div_cancel₀ _ hk.1.ne']
  exact (sub_eq_iff_eq_add'.mp (energy_zero_term φ f g a k x (S.low.nn x) (hφ.nn x) ha))

omit hb in
lemma ownTerm_nn : 0 ≤ ownTerm a φ g :=
  S.low.pair_nn (power_data hφ (zero_lt_one.trans ha).le).nn

lemma ownTerm_bound : ownTerm a φ g ≤ C^(a-1) * pair g φ := by
  have hn := sub_pos.mpr ha
  have hi := S.low.integral (power_data hφ (zero_lt_one.trans ha).le).toBB
  have hj := S.low.integral hφ.toBB
  rw [ownTerm,pair,pair,← integral_const_mul]
  apply integral_mono hi (hj.const_mul _)
  intro x
  change g x * φ x^a ≤ C^(a-1) * (g x * φ x)
  rw [show φ x^a = (φ x)^(a-1)*φ x from by
    rcases (hφ.nn x).eq_or_lt with he|he
    · rw [← he,zero_rpow (zero_lt_one.trans ha).ne',mul_zero]
    rw [← rpow_add_one he.ne', sub_add_cancel]]
  rw [mul_left_comm (C^(a-1))]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (rpow_le_rpow (hφ.nn x) (hb x) hn.le) (hφ.nn x)) (S.low.nn x)

end Dyadic

end StableHeat.Growth

#print axioms StableHeat.Growth.Dyadic.energy_expand
#print axioms StableHeat.Growth.Dyadic.ownTerm_nn
#print axioms StableHeat.Growth.Dyadic.ownTerm_bound

