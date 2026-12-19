import checks.MomentReduction

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

lemma enlarged_meas (ha : a ∈ Ioo (1:ℝ) 2) (hb : 0 ≤ b) (hd : 0 < δ) :
    Measurable (Function.uncurry (enlarged a b δ)) := by
  have hF := ((plus_data ha hb hd).mild ha).meas
  have he : Measurable (fun q : ℝ × ℝ => (exp q.1-1,exp (q.1/2)*q.2)) := by fun_prop
  exact (measurable_const.mul measurable_fst).exp.mul (hF.comp he)

lemma moving_test_meas {I : Type*} [MeasurableSpace I] {r x t : I → ℝ}
    (a : ℝ) {ψ : ℝ → ℝ → ℝ} (hf : Measurable (Function.uncurry ψ))
    (hr : Measurable r) (hx : Measurable x) (ht : Measurable t) :
    Measurable (Function.uncurry (fun i => zoom a (r i) (x i) (ψ (t i)))) := by
  have hu : Measurable (fun q : I × ℝ => (t q.1,coord (r q.1) (x q.1) q.2)) := by
    unfold coord; fun_prop
  have hz : Measurable (fun q : I × ℝ => (r q.1)^(-p a)) :=
    (hr.comp measurable_fst).pow_const (-p a)
  have hF : Measurable (fun q : I × ℝ =>
      ψ (t q.1) (coord (r q.1) (x q.1) q.2)) :=
    hf.comp hu
  unfold Function.uncurry zoom
  exact hz.mul hF

lemma moving_meas {I : Type*} [MeasurableSpace I] {r x t : I → ℝ}
    (ha : a ∈ Ioo (1:ℝ) 2) (hb : 0 ≤ b) (hd : 0 < δ)
    (hr : Measurable r) (hx : Measurable x) (ht : Measurable t) :
    Measurable (Function.uncurry (fun i => moving a b δ (t i) (r i) (x i))) :=
  moving_test_meas a (ψ := enlarged a b δ) (enlarged_meas ha hb hd) hr hx ht

lemma hvalue_meas {I : Type*} [MeasurableSpace I] {V W g : I → ℝ → ℝ}
    (hV : Measurable (Function.uncurry V)) (hW : Measurable (Function.uncurry W))
    (hg : Measurable (Function.uncurry g)) :
    Measurable (fun i => hValue (V i) (W i) (g i)) :=
  ((((hg.mul hW).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.sub
    ((hg.mul hV).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable).neg).exp

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.enlarged_meas
#print axioms StableHeat.Growth.Sampling.moving_meas
#print axioms StableHeat.Growth.Sampling.hvalue_meas

