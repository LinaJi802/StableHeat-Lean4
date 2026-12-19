import checks.SpatialCutoffLimits


noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

universe υ
variable {B K ρ σ : ℝ}

def SpatialBounds (a b D r x c C : ℝ) (f g : ℝ → ℝ) : Prop :=
    let φ := guardTest a c
    let V := infiniteTest a r x
    let m := ratio a D r x f g (spatial a C)
    let Δ := increment a D V f g (centered r x (spatial a C)) m
    let I := dIH a b D r V f g
    ScreenLimit a (StableHeat.F a) ∧ ScreenLimit a φ ∧
      ScreenLimit a (carrier a (spatial a C)) ∧
      SpatialL2 I r x Δ ∧ SpatialL2 I r x (fun q => logShift m (Δ q)) ∧
      SpatialL2 I r x (fun q => bg a (zoom a r x φ) g q.1 * q.2)
theorem spatial_bounds (H : Confining a C K)
    (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2)
    (hp : p a < 10/9) (hb : b ∈ Icc (0:ℝ) 1) (hr : 0 < r)
    (he : D = spread (infiniteTest a r x) f g) (hD : 0 < D) (hc : 0 ≤ c) :
    SpatialBounds a b D r x c C f g :=
  spatial_cutoffs H S ha hp hb hr he hD hc

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.spatial_bounds

