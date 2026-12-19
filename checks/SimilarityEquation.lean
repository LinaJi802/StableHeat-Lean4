import checks.SimilarityDerivatives

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


lemma magnify_power (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f) (t x : ℝ) :
    (magnify a f t x)^a = exp (p a*t) *
      ((functionV a f (exp t-1) (exp (t/2)*x))^a * exp t) := by
  rw [magnify,mul_rpow (exp_pos _).le ((hf.sol ha _).nn _),← exp_mul,
    show p a*t*a=p a*t+t by linear_combination t*(p_mul ha.1),exp_add]
  ring

theorem similarity_equation (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f)
    (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => magnify a f s x)
      (move a (magnify a f t) x - (magnify a f t x)^a) t := by
  refine (magnify_time ha hf ht x).congr_deriv ?_
  rw [move,gen,← lap,magnify_laplace ha hf ht,magnify_space ha hf ht,
    magnify_power ha hf]
  dsimp only
  ring

theorem enlarged_equation (ha : a ∈ Ioo (1:ℝ) 2) (hb : 0 ≤ b) (hd : 0 < δ)
    (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => enlarged a b δ s x)
      (move a (enlarged a b δ t) x - (enlarged a b δ t x)^a) t :=
  similarity_equation ha (plus_data ha hb hd) ht x

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.magnify_power
#print axioms StableHeat.Growth.Sampling.similarity_equation
#print axioms StableHeat.Growth.Sampling.enlarged_equation

