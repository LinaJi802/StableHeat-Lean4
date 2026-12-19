import checks.TransportDensity

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Actual probability and Radon--Nikodym identities in the rescaled coordinate. -/

lemma transported_mass (hf : Integrable f) (hn : ∀ᵐ y, 0 ≤ f y) (r x) :
    transported r x f univ = ENNReal.ofReal (∫ y, f y) := by
  rw [transported,Measure.map_apply (coord_meas _ _) MeasurableSet.univ,
    preimage_univ,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ofReal_integral_eq_lintegral_ofReal hf hn]

lemma transported_integral (hf : Measurable f) (hn : ∀ᵐ y, 0 ≤ f y)
    (hv : Measurable V) (r x) :
    (∫ v, V v ∂transported r x f) = ∫ y, f y * V (coord r x y) := by
  rw [transported,integral_map (coord_meas _ _).aemeasurable hv.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [hn] with y hy
  rw [ENNReal.toReal_ofReal hy,smul_eq_mul]

lemma scaledX_meas (S : Scene f g) (a r) : Measurable (scaledX a r f) :=
  measurable_const.mul S.high.meas

lemma scaledX_nn (S : Scene f g) (hr : 0 < r) (a y) : 0 ≤ scaledX a r f y :=
  mul_nonneg (rpow_nonneg hr.le _) (S.high.nn y)

theorem relative_mass (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hr : 0 < r)
    (he : D = spread (infiniteTest a r x) f g) (hD : 0 < D) :
    let X := transported r x (scaledX a r f)
    let πmeasure := transported r x (scaledPi a D r x f g)
    IsFiniteMeasure X ∧ IsProbabilityMeasure πmeasure ∧ πmeasure ≪ X ∧
      πmeasure.rnDeriv X =ᵐ[X] fun v => ENNReal.ofReal (massRatio a D r x f g v) := by
  let X := transported r x (scaledX a r f)
  let πmeasure := transported r x (scaledPi a D r x f g)
  have hx : IsFiniteMeasure X := by
    constructor
    change transported r x (scaledX a r f) univ < ∞
    rw [transported_mass (f := scaledX a r f) (S.high.int.const_mul _) (ae_of_all _ (scaledX_nn S hr a))]
    exact ENNReal.ofReal_lt_top
  have hπ : IsProbabilityMeasure πmeasure := by
    constructor
    obtain ⟨hi,hs⟩ := excess_int S (infinite_data ha hr x)
    have hn := excess_nn S (infinite_data ha hr x)
    change transported r x (scaledPi a D r x f g) univ = 1
    rw [transported_mass (f := scaledPi a D r x f g) (hi.div_const D) (hn.mono fun _ hy => div_nonneg hy hD.le)]
    unfold scaledPi
    rw [integral_div,hs,← he,div_self hD.ne',ENNReal.ofReal_one]
  have hh := ratio_meas S ha D r x
  have hm : πmeasure = X.withDensity (fun v => ENNReal.ofReal (massRatio a D r x f g v)) :=
    transported_density (scaledX_meas S a r) (scaledX_nn S hr a) hh (scaled_identity S hr a D x)
  refine ⟨hx,hπ,?_,?_⟩
  · change πmeasure ≪ X
    rw [hm]
    exact withDensity_absolutelyContinuous _ _
  · change πmeasure.rnDeriv X =ᵐ[X] _
    rw [hm]
    exact Measure.rnDeriv_withDensity X hh.ennreal_ofReal

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.transported_integral
#print axioms StableHeat.Growth.Sampling.relative_mass

