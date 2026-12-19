import checks.MixedPowers

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Densities in the physical coordinate and their pushforwards to ξ.
The factor r^{-p} occurs before the pushforward. There is no missing
Jacobian in the ratio of the two resulting measures. -/

def scaledX (a r : ℝ) (f : ℝ → ℝ) (y : ℝ) := r^(-p a) * f y
def scaledPi (a D r x : ℝ) (f g : ℝ → ℝ) (y : ℝ) :=
  excess (infiniteTest a r x) f g y / D
def massRatio (a D r x : ℝ) (f g : ℝ → ℝ) (v : ℝ) :=
  let y := x + √r*v
  StableHeat.F a v / D * ((f y - g y) / f y)
def transported (r x : ℝ) (f : ℝ → ℝ) :=
  (volume.withDensity (fun y => ENNReal.ofReal (f y))).map (coord r x)

lemma coord_meas (r x) : Measurable (coord r x) := by unfold coord; fun_prop

lemma coord_inv (hr : 0 < r) (x y) : x + √r*coord r x y = y := by
  rw [coord,mul_div_cancel₀ _ (sqrt_pos_of_pos hr).ne']
  ring

lemma ratio_zero (hy : f (x+√r*v) = 0) (a D g) :
    massRatio a D r x f g v = 0 := by simp [massRatio,hy]

lemma ratio_meas (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (D r x) :
    Measurable (massRatio a D r x f g) := by
  have hf := S.high.meas
  have hg := S.low.meas
  have hF := (spectral.1 a ha).smooth.continuous.measurable
  unfold massRatio
  fun_prop

lemma scaled_identity (S : Scene f g) (hr : 0 < r) (a D x) :
    ∀ᵐ y, scaledPi a D r x f g y =
      scaledX a r f y * massRatio a D r x f g (coord r x y) := by
  filter_upwards [S.order] with y hy
  unfold massRatio scaledPi scaledX excess infiniteTest
  dsimp only
  rw [coord_inv hr,coord]
  by_cases hf : f y = 0
  · have hg : g y = 0 := le_antisymm (hy.trans_eq hf) (S.low.nn y)
    simp [hf,hg]
  rw [mul_mul_mul_comm (r^(-p a)) (f y),
    mul_div_cancel₀ _ hf]
  ring

lemma transported_density (hf : Measurable f) (hf₀ : ∀ y, 0 ≤ f y)
    (hv : Measurable V) (he : ∀ᵐ y, g y = f y * V (coord r x y)) :
    transported r x g = (transported r x f).withDensity (fun v => ENNReal.ofReal (V v)) := by
  have hh := coord_meas r x
  have H : Measurable (fun y => ENNReal.ofReal (V (coord r x y))) := (hv.comp hh).ennreal_ofReal
  have h₁ : (fun y => ENNReal.ofReal (g y)) =ᵐ[volume]
      ((fun y => ENNReal.ofReal (f y)) * fun y => ENNReal.ofReal (V (coord r x y))) := by
    filter_upwards [he] with y hy
    simp only [Pi.mul_apply,hy,ENNReal.ofReal_mul (hf₀ y)]
  ext s hs
  rw [transported,transported,withDensity_congr_ae h₁,withDensity_mul _ hf.ennreal_ofReal H,
    Measure.map_apply hh hs,withDensity_apply _ (hh hs),withDensity_apply _ hs,
    Measure.restrict_map hh hs,lintegral_map hv.ennreal_ofReal hh]

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.ratio_zero
#print axioms StableHeat.Growth.Sampling.scaled_identity
#print axioms StableHeat.Growth.Sampling.transported_density

