import checks.MeasurableGapKernel

noncomputable section
namespace StableHeat.Growth.Laplace
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u u'} 

open scoped ProbabilityTheory
open ProbabilityTheory (IsMarkovKernel)
abbrev centerLaw (μ η : State) (a z h : ℝ) :=
  sample.withDensity fun b => ENNReal.ofReal (initial μ η a z h b / normGap μ η a z h)

lemma kernel_markov (q : Share H z) (hh : 0 < h)
    (hb : ∀ b ∈ rect, 0 < initial μ η a z h b) :
    IsMarkovKernel (sampledKernel H z h) := by
  constructor
  intro b
  change IsProbabilityMeasure (pointLaw P X Y μ η a z h b)
  by_cases hv : b ∈ rect
  · rw [pointLaw_eq _ _ _ _ _ _ _ _ hv]
    exact fiber_prob q ⟨le_trans (by norm_num) hv.1.1,hv.1.2⟩ hh (hb b hv)
  rw [pointLaw,ite_eq_right hv]
  infer_instance

lemma kernel_disintegrates (q : Share H z) (hh : 0 < h)
    (hc : 0 < normGap μ η a z h) (hb : ∀ b ∈ rect, 0 < initial μ η a z h b) :
    jointLaw P X Y μ η a z h = centerLaw μ η a z h ⊗ₘ sampledKernel H z h := by
  have := kernel_markov q hh hb
  apply Measure.ext
  intro E hE
  rw [disintegrate H hc hb hE,centerLaw,Measure.compProd_apply hE,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _
      (((initial_meas H.ha μ η z h).div_const _).ennreal_ofReal)
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  refine lintegral_congr_ae ?_
  filter_upwards [rectangle] with b hv
  have he : sampledKernel H z h b = fiber P X Y μ η a z h b.1 b.2 :=
    pointLaw_eq _ _ _ _ _ _ _ _ hv
  rw [Pi.mul_apply,he]
  rfl

/-- A regular conditional law for the sample in (4.5). The density of
every section up to time s is the one asserted in the text. -/
theorem conditional_kernel (q : Share H z) (hd : Roof a D) (hz : z ≤ 1)
    (hy : eval η (window (1/32) 1 0) ≤ R) (hm : second μ η z R)
    (hh : h ∈ Ioo (0:ℝ) (1/4)) :
    let J := jointLaw P X Y μ η a z h
    IsMarkovKernel (sampledKernel H z h) ∧ IsProbabilityMeasure J ∧
    J.fst = centerLaw μ η a z h ∧ J = J.fst ⊗ₘ sampledKernel H z h ∧
    ∀ b ∈ rect, ∀ s ∈ Icc 0 b.1, ∀ A, MeasurableSet[ℱ s] A →
      (sampledKernel H z h b).real A =
        ∫ w in A, G X Y a z h b.1 b.2 s w / initial μ η a z h b ∂P := by
  obtain ⟨hc,hb⟩ := uniform q hd hz hy hm hh
  have hk := kernel_markov q hh.1 hb
  have he := kernel_disintegrates q hh.1 hc hb
  have hf := congrArg Measure.fst he
  rw [Measure.fst_compProd] at hf
  refine ⟨hk,probability q hd hz hy hm hh,hf,?_,?_⟩
  · exact he.trans (congrArg (fun m => m ⊗ₘ sampledKernel H z h) hf.symm)
  intro b hv s hs A ha
  have he' : sampledKernel H z h b = fiber P X Y μ η a z h b.1 b.2 :=
    pointLaw_eq _ _ _ _ _ _ _ _ hv
  rw [he']
  exact fiber_past q ⟨le_trans (by norm_num) hv.1.1,hv.1.2⟩ hh.1 (hb b hv) hs ha

end StableHeat.Growth.Laplace

#print axioms StableHeat.Growth.Laplace.kernel_markov
#print axioms StableHeat.Growth.Laplace.kernel_disintegrates
#print axioms StableHeat.Growth.Laplace.conditional_kernel

