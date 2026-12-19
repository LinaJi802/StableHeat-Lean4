import checks.RecordOrder

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson ProbabilityTheory Function Space
variable {a d s t r T h ξ z : ℝ} {μ η : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}
variable {j : Side} {Q : Measure Record} {Z : Ω → Record}
open Side Growth

structure RandomTwin (N : Noise a P ℱ) (X Y : Path Ω) (u v : Density Ω) : Prop where
  ha : a ∈ Ioo (1:ℝ) 2
  high : Evolution N X u 1
  low : Evolution N Y v 1
  order : ∀ᵐ w ∂P, ∀ t ∈ Icc (0:ℝ) 1, (Y t w : Measure ℝ) ≤ X t w

structure Conditioned (a : ℝ) (Q : Measure Record) [IsProbabilityMeasure Q] (μ η : State) :
    Prop where
  law : Law a Q
  twin : Twin law.noise μ η (Side.high.live Q) (Side.low.live Q)
    (Side.high.liquid Q) (Side.low.liquid Q)

variable [IsProbabilityMeasure P] {I : Type*} [MeasurableSpace I] {B : Ω → I}

theorem pair_ae (hz : Measurable Z) (hb : Measurable B) {C : I × Record → Prop}
    (hc : MeasurableSet {p | C p}) (he : ∀ᵐ w ∂P, C (B w,Z w)) :
    ∀ᵐ i ∂P.map B, ∀ᵐ R ∂condDistrib Z B P i, C (i,R) := by
  refine Measure.ae_ae_of_ae_compProd (κ := condDistrib Z B P) (p := C) ?_
  rw [compProd_map_condDistrib hb.aemeasurable hz.aemeasurable]
  exact (ae_map_iff (hb.prodMk hz).aemeasurable hc).mpr he

lemma Matches.start (h : Matches P j Z X) {x : I → State} (hz : Measurable Z) (hb : Measurable B)
    (hx : Measurable x) (he : X 0 =ᵐ[P] x ∘ B) :
    ∀ᵐ i ∂P.map B, ∀ᵐ R ∂condDistrib Z B P i, j.trace 0 R = x i := by
  refine pair_ae hz hb (C := fun p => j.trace 0 p.2 = x p.1)
    (measurableSet_eq_fun ((j.mtrace 0).comp measurable_snd) (hx.comp measurable_fst)) ?_
  filter_upwards [h,he] with w hw ht
  rw [hw.2,max_self]
  exact ht

/-- Disintegration through any observed key determining the initial states.
No structure on the original probability space beyond the noise axioms is used. -/
theorem RandomTwin.split (H : RandomTwin N X Y u v)
    (hb : Measurable[ℱ 0] B) {x y : I → State} (hx : Measurable x) (hy : Measurable y)
    (he : X 0 =ᵐ[P] x ∘ B) (hf : Y 0 =ᵐ[P] y ∘ B) :
    ∀ᵐ i ∂P.map B, Conditioned a (branch N X Y B i) (x i) (y i) := by
  have hx' := H.high.observed
  have hy' := H.low.observed
  have hz := mencode N hx' hy'
  have hp := respects_encode N hx' hy'
  have hn := recover_marks N X Y
  have hu := hb.mono (ℱ.le _) le_rfl
  have hm := matches_encode Side.high N X Y H.high.cadlag
  have hk := matches_encode Side.low N X Y H.low.cadlag
  filter_upwards [branch_good N hx' hy' hb,
    H.high.branches zero_le_one hm hz hp hn hu,H.low.branches zero_le_one hk hz hp hn hu,
    hm.start hz hu hx he,hk.start hz hu hy hf,
    transfer_ae hz hu (ordered_map zero_le_one hz hm hk H.order)] with i hl h₁ h₂ h₃ h₄ ho
  exact ⟨hl,H.ha,h₁.segment H.ha zero_le_one hl h₃,h₂.segment H.ha zero_le_one hl h₄,ho⟩

end StableHeat.Restart

#print axioms StableHeat.Restart.pair_ae
#print axioms StableHeat.Restart.Matches.start
#print axioms StableHeat.Restart.RandomTwin.split

