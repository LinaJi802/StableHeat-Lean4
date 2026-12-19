import checks.ExpectedFloor

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Turning pathwise bounds into the time average of expectations.
We use a.e. measurable versions throughout. -/
variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} {ν : Measure S} {F W : Ω → S → ℝ} {B : Ω → ℝ}

lemma joint_int [SFinite ν] [SFinite P] (hm : AEMeasurable (Function.uncurry W) (P.prod ν))
    (hB : Budget P B b) (h : ∀ᵐ w ∂P, Budget ν (W w) (B w)) :
    Integrable (Function.uncurry W) (P.prod ν) ∧
    (∫ q, Function.uncurry W q ∂P.prod ν) ≤ b := by
  have hf := hm.aestronglyMeasurable
  have hi : Integrable (Function.uncurry W) (P.prod ν) := by
    refine (integrable_prod_iff hf).mpr ⟨h.mono fun _ h => h.int,
      hB.int.mono' hf.norm.integral_prod_right' ?_⟩
    filter_upwards [h] with w hw
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (integral_congr_ae (hw.nn.mono fun _ hv => Real.norm_of_nonneg hv)).le.trans hw.le
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi]
  exact (integral_mono_ae hi.integral_prod_left hB.int (h.mono fun _ h => h.le)).trans hB.le

lemma integrate_floor [SFinite ν] [SFinite P]
    (hi : Integrable (Function.uncurry F) (P.prod ν))
    (hw : Integrable (Function.uncurry W) (P.prod ν))
    (hb : (∫ q, Function.uncurry W q ∂P.prod ν) ≤ b)
    (hc : Integrable (fun _ => c) ν)
    (hh : ∀ᵐ t ∂ν, c ≤ (∫ w, F w t ∂P) + ∫ w, W w t ∂P) :
    ν.real univ * c ≤ (∫ t, ∫ w, F w t ∂P ∂ν) + b := by
  have he := integral_mono_ae hc (hi.integral_prod_right.add hw.integral_prod_right) hh
  rw [integral_add' hi.integral_prod_right hw.integral_prod_right,integral_const,smul_eq_mul] at he
  rw [integral_prod_symm _ hw] at hb
  exact he.trans (add_le_add le_rfl hb)

lemma finite_joint [IsFiniteMeasure ν] [IsFiniteMeasure P]
    (hm : AEMeasurable (Function.uncurry F) (P.prod ν))
    (h : ∀ᵐ w ∂P, ∀ᵐ t ∂ν, F w t ∈ Icc 0 1) :
    Integrable (Function.uncurry F) (P.prod ν) := by
  have hb := Budget.constant P (show 0 ≤ ν.real univ from ENNReal.toReal_nonneg)
  have he := hm.aestronglyMeasurable.prodMk_left
  exact (joint_int hm hb ((h.and he).mono fun _ hv => unit_budget hv.2.aemeasurable hv.1)).1

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.joint_int
#print axioms StableHeat.Growth.Sampling.integrate_floor
#print axioms StableHeat.Growth.Sampling.finite_joint

