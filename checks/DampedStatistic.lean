import checks.DeficitByHolder

noncomputable section
namespace StableHeat.Selection
open Set Real MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Mix (grid grid_pos grid_le grid_lim grid_anti pulse pulse_pos Bounds Pass ledger)
open scoped ENNReal NNReal
variable {a b c d s t r h ε x y z η L C B β k D R : ℝ} {μ ν : State} {j i : ℕ}
  {ω : World} {p q : Mark} {H : Bounds} {u : ℕ → State} {e : ℕ → ℝ}

local notation "p₀" => StableHeat.p
local notation "q₀" => StableHeat.q
local notation "ρ₀" => ρ a (Lambda a)
variable {δ l : ℝ} {f g : ℝ → ℝ}



lemma damp_power (hz : 0 ≤ z) (hb : 0 ≤ b) (hy : 0 ≤ y) (he : y ≤ b * z)
    (hk : k ∈ Ioo (0:ℝ) (1/2)) : exp (-z) * y^(2*k) ≤ 1+b := by
  have ht : 2*k ∈ Icc (0:ℝ) 1 := ⟨by linarith [hk.1],by linarith [hk.2]⟩
  refine (mul_le_mul_of_nonneg_left ((young hy ht).trans (add_le_add le_rfl he))
    (exp_pos _).le).trans ?_
  rw [mul_add,mul_one,mul_left_comm _ b]
  exact add_le_add (exp_le_one_iff.mpr (neg_nonpos.mpr hz))
    (mul_le_of_le_one_right hb (absorb_one hz))

lemma mass_power (hk : criterion a k η) (ht : t ∈ Ioc (0:ℝ) 1) (hm : mass μ ≤ B) :
    (t^(-p₀ a) * mass μ)^(1-2*k) ≤ t^(-η) * (1+B) := by
  have hh : 1-2*k ∈ Icc (0:ℝ) 1 :=
    ⟨by linarith [hk.1.2],by linarith [hk.1.1]⟩
  rw [mul_rpow (rpow_nonneg ht.1.le _) (mass_nn _),← rpow_mul ht.1.le,neg_mul]
  exact mul_le_mul (rpow_le_rpow_of_exponent_ge ht.1 ht.2 (neg_le_neg hk.2.le))
    ((young (mass_nn μ) hh).trans (add_le_add le_rfl hm))
    (rpow_nonneg (mass_nn μ) _) (rpow_nonneg ht.1.le _)

lemma pulse_gap (ha : a ∈ Ioo (1:ℝ) 2) (hL : 0 ≤ L) (ht : 0 < t) (μ x) :
    transform (diracTest a L t x) μ - transform (diracTest a (2*L) t x) μ ≤
      exp (-eval μ (diracTest a L t x)) * pointGap μ a L t x :=
  damp (eval_nn _ (dirac_data ha hL ht _).nn) (integral_mono (dirac_data ha hL ht _).integrable
    (dirac_data ha (mul_nonneg two_pos.le hL) ht _).integrable fun _ =>
      point_mono ha hL (by linarith) ht _)

end StableHeat.Selection

#print axioms StableHeat.Selection.damp_power
#print axioms StableHeat.Selection.mass_power
#print axioms StableHeat.Selection.pulse_gap

