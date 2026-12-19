import checks.StoppedLikelihoodPath


noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

universe υ
variable {B K ρ σ : ℝ}

namespace LogSample
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {S : Ω → LogSample}

theorem SecondMoments.likelihood_boundary (hM : SecondMoments P S l C) (hl : 0 < l) :
    P.real {w | hitR l (S w)} ≤ (1024/9)/l := by
  let A := {w | ((3/32)*l)^2 ≤ (S w).mr l ^ 2}
  have ha : P.real A ≤ (1/(3/32)^2)/l := hM.like.bound
    (hM.law.mono fun w hw => by simpa only [one_mul] using hw.estimates.2.2.2.1) hl (by norm_num)
  have hs : {w | hitR l (S w)} ≤ᵐ[P] A := by
    filter_upwards [hM.law] with w hw he
    exact pow_le_pow_left₀ (by positivity) (contact_r hw he).2.2 _
  exact (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hs)).trans (ha.trans_eq (by ring))

theorem SecondMoments.cost_boundary (hM : SecondMoments P S l C) (hl : 0 < l) :
    P.real {w | hitJ l (S w)} ≤ P.real (lowStart l S) + (2000*C)/l := by
  let B := {w | ((1/10)*l)^2 ≤ (S w).mg l ^ 2}
  have hb : P.real B ≤ (20*C/(1/10)^2)/l := hM.gap.bound
    (hM.law.mono fun w hw => hw.estimates.2.2.2.2) hl (by norm_num)
  have hs : {w | hitJ l (S w)} ≤ᵐ[P] lowStart l S ∪ B := by
    filter_upwards [hM.law] with w hw he
    rcases contact_j hw he with h|h
    · exact Or.inl h
    refine Or.inr ?_
    change ((1/10)*l)^2 ≤ (S w).mg l ^ 2
    rw [← neg_sq ((S w).mg l)]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [h]) 2
  exact (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hs)).trans
    ((measureReal_union_le _ B).trans (add_le_add le_rfl (hb.trans_eq (by ring))))

omit [IsProbabilityMeasure P] in
lemma separate (hM : SecondMoments P S l C) :
    premature l S ≤ᵐ[P] leaves S ∪ {w | hitR l (S w)} ∪ {w | hitJ l (S w)} := by
  filter_upwards [hM.law] with w hw he
  by_cases hh : (S w).E < (S w).T
  · exact Or.inl (Or.inl hh)
  have hu : (S w).stop l < (S w).E := lt_of_lt_of_le he (le_of_not_gt hh)
  obtain ⟨ht,h|h⟩ := hw.law.gstops.2.2.2 hu
  · exact Or.inr ⟨_,⟨ht.le,le_rfl⟩,hu,h.ge⟩
  · exact Or.inl (Or.inr ⟨_,⟨ht.le,le_rfl⟩,h.ge⟩)

theorem premature_separate_bound (hM : SecondMoments P S l C) (hl : 0 < l) :
    P.real (premature l S) ≤ P.real (leaves S) + P.real (lowStart l S) +
      (1024/9+2000*C)/l ∧
    ∀ᵐ w ∂P, (S w).total l ≤ 9*(S w).T := by
  have h := ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae (separate hM))
  refine ⟨h.trans ((measureReal_union_le _ _).trans ?_),hM.law.mono fun _ hw => hw.estimates.1⟩
  refine (add_le_add ((measureReal_union_le _ _).trans
    (add_le_add le_rfl (hM.likelihood_boundary hl))) (hM.cost_boundary hl)).trans_eq ?_
  ring

end LogSample

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.LogSample.SecondMoments.likelihood_boundary
#print axioms StableHeat.Growth.Sampling.LogSample.SecondMoments.cost_boundary
#print axioms StableHeat.Growth.Sampling.LogSample.separate
#print axioms StableHeat.Growth.Sampling.LogSample.premature_separate_bound

