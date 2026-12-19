import checks.StoppedDrift

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! The same product rule controls the drift in the survival estimate
and in the discounted ratio estimate. It applies up to each cutoff. -/
variable {F H j : ℝ → ℝ} {M : ℝ}

lemma weight_integrable (hst : s ≤ t) (hF : Scalar s t F f)
    (hg : IntegrableOn g (Ioc s t)) (hm : AEStronglyMeasurable H (volume.restrict (Ioc s t)))
    (hH : ∀ᵐ v ∂volume.restrict (Ioc s t), |H v| ≤ M) :
    IntegrableOn (fun v => f v*H v + F v*g v) (Ioc s t) := by
  have hf : IntegrableOn (fun v => f v * H v) (Ioc s t) :=
    (hF.int hst).mul_bdd hm (hH.mono fun v hv => (Real.norm_eq_abs _).trans_le hv)
  have hh : ContinuousOn F (Icc s t) := by
    simpa only [uIcc_of_le hst] using hF.ac.continuousOn
  have ht : IntegrableOn g (Icc s t) :=
    (integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).mpr hg
  exact hf.add ((IntegrableOn.continuousOn_mul hh ht isCompact_Icc).mono_set Ioc_subset_Icc_self)

lemma reduced_int (hc : 0 ≤ C)
    (hi : IntegrableOn j (Ioc s t)) (hn : ∀ᵐ v ∂volume.restrict (Ioc s t), 0 ≤ j v)
    (hg : IntegrableOn g (Ioc s t)) (hm : AEStronglyMeasurable H (volume.restrict (Ioc s t)))
    (hH : ∀ᵐ v ∂volume.restrict (Ioc s t), exp (H v) ≤ M) :
    IntegrableOn (reducedDrift C s j H g) (Ioc s t) := by
  rcases le_total s t with h|h
  · exact weight_integrable h (reduction_scalar hc h hi hn) hg
      (Real.continuous_exp.comp_aestronglyMeasurable hm)
      (hH.mono fun _ he => (abs_of_pos (exp_pos _)).le.trans he)
  simp [Ioc_eq_empty_of_le h]

lemma product_int (a : ℝ) (hc : 0 < C) (hb : 1 < b) (htu : t ≤ z)
    (hi : IntegrableOn j (Ioc s t)) (hn : ∀ᵐ v ∂volume.restrict (Ioc s t), 0 ≤ j v)
    (hg : IntegrableOn g (Ioc s t)) (hm : AEStronglyMeasurable H (volume.restrict (Ioc s t)))
    (hH : ∀ᵐ v ∂volume.restrict (Ioc s t), H v ∈ Icc 0 1) :
    IntegrableOn (productDrift a C b z s j H g) (Ioc s t) := by
  rcases le_total s t with h|h
  · exact weight_integrable h (weight_scalar hc hb h htu hi hn a) hg hm
      (hH.mono fun _ he => (abs_of_nonneg he.1).le.trans he.2)
  simp [Ioc_eq_empty_of_le h]

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.weight_integrable
#print axioms StableHeat.Growth.Sampling.reduced_int
#print axioms StableHeat.Growth.Sampling.product_int

