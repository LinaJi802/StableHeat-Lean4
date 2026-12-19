import checks.SpatialTest

/-! Equation (4.12) for f₀. Both heat rates in the quotient are written
with the rescaled numerator and denominator before cancellation. -/
noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {φ : ℝ → ℝ}

def centered (r x : ℝ) (φ : ℝ → ℝ) (y : ℝ) := φ (coord r x y)
def heatPart (a D r x : ℝ) (f g φ : ℝ → ℝ) :=
  (∫ y, excess (zoom a r x (move a φ)) f g y)/D
def piDrift (a b D r x : ℝ) (f g φ : ℝ → ℝ) :=
  heatPart a D r x f g (carrier a φ) -
    ratio a D r x f g φ * heatPart a D r x f g (StableHeat.F a) +
  r * ∫ q, ratioJump a b D (infiniteTest a r x) f g (centered r x φ) q ∂marks a

lemma base_heat (ha : a ∈ Ioo (1:ℝ) 2) (D r x f g) :
    heatPart a D r x f g (StableHeat.F a) = PiD D (infiniteTest a r x) f g (potential a r x) := by
  rw [heatPart,PiD]
  refine congrArg (· / D) (integral_congr_ae (ae_of_all _ fun y => ?_))
  simp only [excess,zoom,profile_move ha,infiniteTest,damp,potential,coord]
  ring

lemma site_heat (ha : a ∈ Ioo (1:ℝ) 2) (hφ : ContDiff ℝ 2 φ) (r x f g y) :
    excess (zoom a r x (move a (carrier a φ))) f g y -
      excess (infiniteTest a r x) f g y * (potential a r x y * centered r x φ y) =
        excess (infiniteTest a r x) f g y * genF a φ (coord r x y) := by
  simp only [excess,zoom,conjugate ha hφ,infiniteTest,centered,damp,potential,coord]
  ring

lemma carrier_heat (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hr : 0 < r)
    (hφ : ContDiff ℝ 2 φ) (hc : Data (carrier a φ)) (hm : BB (move a (carrier a φ))) (x D) :
    heatPart a D r x f g (carrier a φ) =
      ratio a D r x f g (genF a φ) + PiD D (infiniteTest a r x) f g
        (fun y => potential a r x y * centered r x φ y) := by
  have hv := zoom_bb hm a r x
  have hj : Integrable (excess (zoom a r x (move a (carrier a φ))) f g) := by
    refine ((S.high.integral hv).sub (S.low.integral hv)).congr (ae_of_all _ fun y => ?_)
    exact (sub_mul _ _ _).symm
  have h₁ := prod_data (potential_data ha r x) (zoom_data hc hr a x)
  have hi : Integrable (fun y => excess (infiniteTest a r x) f g y *
      (potential a r x y * centered r x φ y)) := by
    refine (excess_int S h₁).1.congr (ae_of_all _ fun y => ?_)
    dsimp only [excess,zoom,carrier,centered,infiniteTest,coord]
    ring
  rw [← sub_eq_iff_eq_add,heatPart,PiD,← sub_div,← integral_sub hj hi,ratio,PiD]
  exact congrArg (· / D) (integral_congr_ae (ae_of_all _ (site_heat ha hφ r x f g)))

theorem gpi (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hb : b ∈ Icc (0:ℝ) 1)
    (hr : 0 < r) (he : D = spread (infiniteTest a r x) f g) (hD : 0 < D) (hu : D ≤ 1)
    (hc : 0 ≤ C) :
    let φ := spatial a C
    let V := infiniteTest a r x
    Integrable (ratioJump a b D V f g (centered r x φ)) (marks a) ∧
      piDrift a b D r x f g φ ≤ ratio a D r x f g (genF a φ) +
        ratioConstant a * (1+J a D r V f g)*ratio a D r x f g φ := by
  have hφ := spatial_smooth ha C
  have hm : BB (move a (carrier a (spatial a C))) := by
    rw [carrier_spatial ha]
    exact bell_move_bb _ _
  have h₁ := carrier_heat S ha hr hφ (carrier_data ha hc) hm x D
  have h₂ := base_heat ha D r x f g
  have hA : Measurable (centered r x (spatial a C)) :=
    hφ.continuous.measurable.comp (show Measurable (coord r x) by unfold coord; fun_prop)
  obtain ⟨hi,h₃⟩ := ratio_error S ha hb hr he hD hu hA
    (fun _ => spatial_nn ha hc _) (spatial_data ha hc hr x)
  refine ⟨hi,?_⟩
  rw [piDrift,h₁,h₂]
  change (_ + _ - PiD D _ _ _ (centered r x (spatial a C)) * _ + _) ≤
    _ + _ * PiD D _ _ _ (centered r x (spatial a C))
  linarith only [h₃]

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.gpi

