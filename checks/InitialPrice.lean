import checks.ComparisonAtZero
import checks.LocalStrengthCost

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Function
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D δ : ℝ} {f g : ℝ → ℝ} {u v F G V : SpaceTime}
  {A b : ℝ → ℝ} {i j n : ℕ}

variable {c h ε η R m : ℝ} {Q W : SpaceTime} {S : Set ℝ}

lemma free_initial (h : Free Q) : FromZero Q (fun _ _ => 0) Q := by
  refine ⟨h,⟨h.meas,h.nonneg,fun _ _ _ => le_rfl⟩,
    ⟨0,h,le_rfl,measurable_const,fun _ _ _ => le_rfl,fun _ _ _ => by simp [k]⟩,?_⟩
  intro t ht x
  have hz : insertPotential (fun _ _ => 0) Q = fun _ _ => 0 := by
    funext t x; simp [insertPotential]
  simp [hz,J,back]

def initialPrice (a : ℝ) := priceConstant a / ((3-a)/2)

theorem pulse_cost (ha : a ∈ Ioo (1:ℝ) 2) (he : 0 < ε) :
    (∫ r in 0..ε, pointPrice a (pulse a ε) 0 r) = initialPrice a := by
  have hb := point_budget ha (pulse_pos a he).le (le_refl 0)
  rw [hb.factor.integral he.le,hb.start,sub_zero,pointPrimitive,powerPrimitive,
    zero_rpow (sub_pos.mpr ha.1).ne',mul_zero,zero_mul,add_zero,abs_of_pos he,
    pulse,← rpow_mul he.le,neg_mul,gamma_mul ha.1,show (1-a)/2+1 = (3-a)/2 by ring,
    div_mul_eq_mul_div,mul_assoc,← rpow_add he,neg_add_cancel,rpow_zero,mul_one]
  rfl

theorem initial_comparison (ha : a ∈ Ioo (1:ℝ) 2) (he : 0 < ε) (x) :
    exp (-(initialPrice a)) * K ε x ≤ B a (pulse a ε) zero ε x := by
  have hp := pulse_pos a he
  have H : Input a (pulse a ε) zero := ⟨ha,hp.le,data_zero⟩
  have h := (free_initial Free.kernel).compare_integrable H.B_initial
    (point_budget ha hp.le (le_refl 0)).rate
    (by
      intro t ht y
      rw [sub_zero]
      exact H.source_budget (by linarith) (by simp [Mix.zero]) ht y) he x
  rw [pulse_cost ha he] at h
  rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)]
  exact h

end StableHeat.Mix

#print axioms StableHeat.Mix.free_initial
#print axioms StableHeat.Mix.pulse_cost
#print axioms StableHeat.Mix.initial_comparison

