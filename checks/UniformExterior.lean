import checks.BarrierLimit

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


theorem normalized_wall (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f)
    (hd : 0 < d) (hb : 0 < b) (hl : 0 ≤ log b) (hc : 0 ≤ C)
    (hi : ∀ y, f y ≤ C*b*halo d y) (ht : 0 < t) (x : ℝ) :
    functionV a f t x ≤
      shield (1/2) (1/2) d (C*√(2*d)/b) 0 t x +
      wall a*t^(-p a)*exp (-(3/8)*(Metric.infDist x (Icc (-radius d b) (radius d b)))^2/t) := by
  exact ge_of_tendsto ((offset_limit ht a (radius d b) x).const_add
    (shield (1/2) (1/2) d (C*√(2*d)/b) 0 t x))
    ((all_offsets ha hf hd hb hl hc hi).mono fun _ hk => hk.2.2 t ht x)

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.normalized_wall

