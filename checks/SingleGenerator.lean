import checks.TransitImpulse

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {μ : State} {φ ψ m : ℝ → ℝ}

def gen (a : ℝ) (φ ψ : ℝ → ℝ) (μ : State) :=
  transform φ μ * (SPDE.eval μ (Growth.source a φ) - SPDE.eval μ ψ)
def genSq (a : ℝ) (φ ψ : ℝ → ℝ) (μ : State) :=
  transform φ μ ^ 2 * ((2:ℝ)^a * SPDE.eval μ (Growth.source a φ) - 2 * SPDE.eval μ ψ)

lemma base_power (ha : 0 < a) (hf : Data φ) (hm : Slice m) (y : ℝ) :
    bg a φ m y ^ a = m y * Growth.source a φ y := by
  rw [bg,base,mul_rpow (hf.nn y) (root_nonneg a (hm.nn _)),
    root_pow ha (hm.nn _),mul_comm]; rfl

lemma force_one (ha : 0 < a) (hf : Data φ) (hm : Represents μ m) (ψ : ℝ → ℝ) :
    Dynkin.force a φ (fun _ => 0) ψ (fun _ => 0) m m = gen a φ ψ μ := by
  have he : Dynkin.energy a φ (fun _ => 0) m m = pair m (Growth.source a φ) := by
    unfold Dynkin.energy pair
    apply integral_congr_ae
    filter_upwards with y
    rw [Dynkin.amp,zero_mul,add_zero]
    exact base_power ha hf hm.slice y
  have hz : pair m (fun _ => 0) = 0 := by simp [pair]
  rw [Dynkin.force,Dynkin.rate,Dynkin.weight,he,hz,add_zero,add_zero,gen,transform,hm.eval,hm.eval,hm.eval]

lemma force_two (ha : 0 < a) (hf : Data φ) (hm : Represents μ m) (ψ : ℝ → ℝ) :
    Dynkin.force a φ φ ψ ψ m m = genSq a φ ψ μ := by
  have he : Dynkin.energy a φ φ m m = (2:ℝ)^a * pair m (Growth.source a φ) := by
    unfold Dynkin.energy pair
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    have hn := mul_nonneg (hf.nn y) (root_nonneg a (hm.nn y))
    rw [Dynkin.amp,← two_mul,mul_rpow (by norm_num : (0:ℝ) ≤ 2) hn,← base_power ha hf hm.slice y]
    rfl
  rw [Dynkin.force,Dynkin.rate,Dynkin.weight,he,genSq,transform,hm.eval,hm.eval,hm.eval,neg_add,exp_add,
    sq,two_mul]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.base_power
#print axioms StableHeat.Growth.Sampling.Quadratic.force_one
#print axioms StableHeat.Growth.Sampling.Quadratic.force_two

