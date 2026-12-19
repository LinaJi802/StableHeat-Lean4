import checks.HolderTransform
import checks.TwoPoints

noncomputable section
namespace StableHeat.Cut.Laplace
open Set Filter Topology Real MeasureTheory ProbabilityTheory SPDE Cloud Heat Levy
open scoped ENNReal NNReal

variable {a d T L t b x : ℝ} {μ : State} {ω : World} {p : Mark}
  {F G : ℝ → ℝ → ℝ} {f g : ℝ → ℝ}
open Selection
open Mix (pulse pulse_pos Bounds grid grid_pos grid_le)
variable {ε k B C η D : ℝ}
local notation "ρ₀" => ρ a (Lambda a)

def supremum (f : ℝ → ℝ) := ⨆ y, |f y|

def cutoffFactor (a : ℝ) := cAlpha a * (1/(2-a)+1/(a-1))

lemma coefficient (a d) : mixed a d = cutoffFactor a * d^(2-a) := by
  unfold mixed cutoffFactor
  ring

lemma dominates (hf : BB f) (x) : f x ≤ supremum f := by
  obtain ⟨B,hB⟩ := hf.bound
  exact (le_abs_self _).trans (le_ciSup (f := fun y => |f y|) ⟨B,by
    rintro _ ⟨y,rfl⟩
    exact hB y⟩ x)

theorem drift_norm (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (ν : State)
    (hf : BB f) (hn : ∀ y, 0 ≤ f y) :
    0 ≤ exp (-eval ν f) * eval ν (discount a d f) ∧
      exp (-eval ν f) * eval ν (discount a d f) ≤ cutoffFactor a * d^(2-a) * supremum f := by
  rw [← coefficient]
  let C := supremum f
  have hC : ∀ y, f y ≤ C := dominates hf
  have hi := (hf.pow (zero_lt_one.trans ha.1).le hn).sub (bb_ψ ha hd hf hn)
  have hn' : 0 ≤ exp (-eval ν f) := (exp_pos _).le
  have hk := (mixed_pos ha hd).le
  have hc := (hn 0).trans (hC 0)
  refine ⟨mul_nonneg hn' (eval_nn ν fun x => (ψ_bounds ha hd (hn x)).2.1),?_⟩
  have h : eval ν (discount a d (f)) ≤ mixed a d * C * eval ν (f) := by
    rw [← eval_scale]
    refine integral_mono hi.integrable (hf.scale _).integrable fun x => ?_
    refine (ψ_bounds ha hd (hn x)).2.2.trans ?_
    calc
      _ = mixed a d * f x * f x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC x) hk) (hn x)
  refine (mul_le_mul_of_nonneg_left h hn').trans ?_
  change exp (-eval ν (f)) * _ ≤ _
  rw [exp_neg,inv_mul_le_iff₀ (exp_pos _),mul_comm (exp _)]
  exact mul_le_mul_of_nonneg_left (by linarith only [add_one_le_exp (eval ν (f))])
    (mul_nonneg hk hc)

end StableHeat.Cut.Laplace

#print axioms StableHeat.Cut.Laplace.coefficient
#print axioms StableHeat.Cut.Laplace.dominates
#print axioms StableHeat.Cut.Laplace.drift_norm

