import checks.EquationsFromProbes

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson ProbabilityTheory Function Space
variable {a d s t r T h ξ z : ℝ} {μ η : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}

variable [IsProbabilityMeasure P] {I : Type*} [MeasurableSpace I] {B : Ω → I}

/-- Apply the same countable sequence of bounded sums to each side
of the conditional equation, then extend in the test and the time. -/
theorem RandomTwin.split_by_bands (H : RandomTwin N X Y u v)
    (hb : Measurable[ℱ 0] B) {x y : I → State} (hx : Measurable x) (hy : Measurable y)
    (he : X 0 =ᵐ[P] x ∘ B) (hf : Y 0 =ᵐ[P] y ∘ B) :
    ∀ᵐ i ∂P.map B, Conditioned a (branch N X Y B i) (x i) (y i) := by
  have hx' := H.high.observed
  have hy' := H.low.observed
  have hz := mencode N hx' hy'
  have hu := hb.mono (ℱ.le _) le_rfl
  have hm := matches_encode Side.high N X Y H.high.cadlag
  have hk := matches_encode Side.low N X Y H.low.cadlag
  obtain ⟨k,hk',hs⟩ := H.probes
  filter_upwards [branch_good N hx' hy' hb,transfer_regular hz hu (hm.regular hz H.high.toInput),
    transfer_regular hz hu (hk.regular hz H.low.toInput),hm.start hz hu hx he,hk.start hz hu hy hf,
    transfer_ae hz hu (ordered_map zero_le_one hz hm hk H.order),transfer_ae hz hu hs]
    with i hl h₁ h₂ h₃ h₄ ho hh
  exact ⟨hl,H.ha,Side.segment_from_probes H.ha zero_le_one hl h₁ h₃ hk'
    (hh.mono fun _ h => h Side.high),Side.segment_from_probes H.ha zero_le_one hl h₂ h₄ hk'
    (hh.mono fun _ h => h Side.low),ho⟩

end StableHeat.Restart

#print axioms StableHeat.Restart.RandomTwin.split_by_bands

