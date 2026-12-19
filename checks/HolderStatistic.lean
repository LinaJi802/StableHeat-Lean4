import checks.GaussianStatistic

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



lemma holder_gaussian (μ : State) (t x) (hk : k ∈ Ioo (0:ℝ) (1/2)) :
    eval μ (gaussianAt t x k) ≤
      (eval μ (gaussianAt t x (1/2)))^(2*k) * mass μ ^ (1-2*k) := by
  let g := gaussianAt t x (1/2)
  have hb : Budget (μ : Measure ℝ) g (eval μ g) :=
    ⟨ae_of_all _ fun _ => (exp_pos _).le,
      (gaussianAt_bb _ _ (by norm_num : (0:ℝ) ≤ 1/2)).integrable,le_rfl⟩
  have hp : 0 < 2*k := mul_pos two_pos hk.1
  have hh := (Manuscript.Details.holder_finite
    (show 1 < 1/(2*k) by rw [lt_div_iff₀ hp]; linarith [hk.2]) hb).le
  have hm : (μ : Measure ℝ).real univ = mass μ := by
    rw [measureReal_def,← FiniteMeasure.ennreal_mass,ENNReal.coe_toReal]; rfl
  rw [one_div_one_div,hm] at hh
  refine le_trans (le_of_eq ?_) hh
  apply integral_congr_ae
  filter_upwards with y
  unfold g gaussianAt
  rw [← Real.exp_mul]
  congr 1
  ring

theorem holder_statistic (μ : State) (a x) (ht : 0 < t) (hk : k ∈ Ioo (0:ℝ) (1/2)) :
    spread μ a t x k ≤
      statistic μ a t x ^ (2*k) * (t^(-p₀ a) * mass μ) ^ (1-2*k) := by
  have hp := rpow_pos_of_pos ht (-p₀ a)
  unfold statistic spread
  rw [mul_rpow hp.le (mass_nn μ),mul_rpow hp.le
    (eval_nn μ (φ := gaussianAt t x (1/2)) fun _ => (exp_pos _).le),
    mul_mul_mul_comm,← rpow_add hp,
    show 2*k+(1-2*k) = 1 by ring,rpow_one]
  exact mul_le_mul_of_nonneg_left (holder_gaussian μ t x hk) hp.le

end StableHeat.Selection

#print axioms StableHeat.Selection.holder_gaussian
#print axioms StableHeat.Selection.holder_statistic

