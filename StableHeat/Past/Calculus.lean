import StableHeat.Past.Mild

/-! Conditional law for finite arrays of mild tests. -/
noncomputable section
namespace StableHeat.SPDE.Ito
open Real Set Filter Topology MeasureTheory Heat Dynkin
open Jet (Vec dot)
variable {ι Ω : Type*} [Fintype ι] [m : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ℱ : Filtration ℝ m} {a s t : ℝ} {N : Poisson.Noise a P ℱ}
  {f g d e : ι → Surface} {u v : Density Ω} {X Y : Path Ω} {μ η : State} {l : Vec ι}

variable {Q : Measure Ω} {T : ℝ} {A : Set Ω}

omit [IsProbabilityMeasure P] in
lemma marks_le (h : Q ≤ P) {s t a : ℝ} : marks Q a s t ≤ marks P a s t :=
  Measure.prod_mono (clock_le h) le_rfl

lemma valid_on (h : Q ≤ P) [IsFiniteMeasure Q]
    (hx : Segment N μ X u t) (hy : Segment N η Y v t)
    (ha : a ∈ Ioo (1:ℝ) 2) (hf : Family f d) (hg : Family g e) (hs : 0 ≤ s) :
    (sample Q a s t f g d e X Y u v).Valid := by
  have k := valid_segment hx hy ha hf hg hs
  exact ⟨by change IsFiniteMeasure Q; infer_instance,
    ae_mono h k.left,ae_mono h k.right,ae_mono (clock_le h) k.state,
    ae_mono (marks_le h) k.pre,ae_mono (marks_le h) k.jump,
    k.driftInt.mono_measure (clock_le h),k.jumpInt.mono_measure (marks_le h)⟩

lemma exponential_on (h : Q ≤ P) [IsFiniteMeasure Q] (hx : Segment N μ X u t) (hy : Segment N η Y v t)
    (ha : a ∈ Ioo (1:ℝ) 2) (hf : Family f d) (hg : Family g e) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hl : 0 ≤ l) (he : Identity Q X Y u v a s t
      (combo l f) (combo l g) (combo l d) (combo l e)) :
    (sample Q a s t f g d e X Y u v).Law (Jet.expon l) := by
  have hi := (expon_drift hx hy hf hg hs hl).mono_measure (clock_le h)
  have hj := (expon_jump hx hy ha hf hg hs hl).mono_measure (marks_le h)
  refine ⟨(expon_end (P := P) hx hy hf hg hs hl).mono_measure h,
    (expon_end (P := P) hx hy hf hg ht hl).mono_measure h,hi,hj,?_⟩
  simp only [sample,dot_endpoint_obs l hf.base hg.base,marks]
  rw [integral_prod _ hj,← integral_add hi hj.integral_prod_left]
  refine (Increment.value he).symm.trans ?_
  apply integral_congr_ae
  filter_upwards [hj.prod_right_ae,ae_mono (clock_le h) (hx.slices hs),ae_mono (clock_le h) (hy.slices hs)] with w hw hu hv
  exact (exponential_marks hl ha hf hg w.2 hu.slice hv.slice hw).symm


theorem mild_on (hA : MeasurableSet[ℱ s] A) (hx : Segment N μ X u t) (hy : Segment N η Y v t)
    (ha : a ∈ Ioo (1:ℝ) 2) (hf : ∀ i, Flow (f i) (d i)) (hg : ∀ i, Flow (g i) (e i))
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) {F : Jet.Test ι} (hF : Jet.Generated F) :
    (sample (P.restrict A) a s t (turn T f) (turn T g) (turn T d) (turn T e) X Y u v).Law F := by
  refine Jet.Sample.functional (valid_on Measure.restrict_le_self hx hy ha (family hf T)
    (family hg T) hs) (fun l hl => exponential_on Measure.restrict_le_self hx hy ha
    (family hf T) (family hg T) hs (hs.trans hst) hl ?_) hF
  rw [combo_turn,combo_turn,combo_turn,combo_turn]
  exact Dynkin.mild_on hA hx hy ha (combo_flow hf hl) (combo_flow hg hl) hs hst ht

end StableHeat.SPDE.Ito

