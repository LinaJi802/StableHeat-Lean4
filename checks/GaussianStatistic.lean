import checks.HolderGeneral
import checks.FinitePulseFloor
import checks.PreservedWeight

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



def gaussianAt (t x k y : ℝ) := exp (-k*((y-x)/√t)^2)

def spread (μ : State) (a t x k : ℝ) := t^(-p₀ a) * eval μ (gaussianAt t x k)

def statistic (μ : State) (a t x : ℝ) := spread μ a t x (1/2)

lemma statistic_eq (μ : State) (a t x : ℝ) (ht : 0 < t) :
    statistic μ a t x = t^(-(1/(a-1))) *
      ∫ y, exp (-|x-y|^2/(2*t)) ∂(μ : Measure ℝ) := by
  unfold statistic spread
  refine congrArg (_ * ·) (integral_congr_ae (ae_of_all _ fun y => ?_))
  unfold gaussianAt
  rw [sq_abs,div_pow,sq_sqrt ht.le]
  congr 1
  ring

lemma gaussianAt_bb (t x) (hk : 0 ≤ k) : BB (gaussianAt t x k) := by
  refine ⟨by unfold gaussianAt; fun_prop,1,fun y => ?_⟩
  rw [gaussianAt,abs_of_pos (exp_pos _),exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) (sq_nonneg _)

lemma spread_nn (μ a x k) (ht : 0 < t) : 0 ≤ spread μ a t x k :=
  mul_nonneg (rpow_nonneg ht.le _) (eval_nn μ fun _ => (exp_pos _).le)

lemma statistic_lower (ha : a ∈ Ioo (1:ℝ) 2) :
    ∃ b > 0, ∀ μ : State, ∀ ε > 0, ∀ t ≥ ε, ∀ x,
      statistic μ a t x ≤ b * eval μ (diracTest a (pulse a ε) t x) := by
  obtain ⟨b,hb,h⟩ := Mix.floor_by_kernel ha
  refine ⟨b,hb,fun μ ε he t ht x => ?_⟩
  rw [statistic,spread,← eval_scale,← eval_scale]
  refine integral_mono ((gaussianAt_bb t x (by norm_num : (0:ℝ) ≤ 1/2)).integrable.const_mul _)
    ((dirac_data ha (pulse_pos a he).le (he.trans_le ht) x).integrable.const_mul _) fun y => ?_
  convert h ε he t ht x y using 1
  unfold gaussianAt StableHeat.weight
  ring_nf

end StableHeat.Selection

#print axioms StableHeat.Selection.statistic_eq
#print axioms StableHeat.Selection.gaussianAt_bb
#print axioms StableHeat.Selection.statistic_lower

