import checks.PredictableGap

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q Q' : Measure Ω} 
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω}
  {M : Ω → Measure Mark} {D₀ : Set Mark} {K F : Ω × Mark → ℝ≥0∞}
  {B : ℝ≥0∞} {A : Set Ω} {Z : ℝ → Ω → ℝ≥0∞} {n j : ℕ}
open Joint
variable {ρ β W : Ω × Mark → ℝ≥0∞}
variable [IsProbabilityMeasure P] {H : Twin N μ η X Y u u'}
open Laplace

abbrev Entry (Ω : Type*) := (ℝ × Ω) × ℝ × ℝ

def MarkReal (ℱ : Filtration ℝ m) (F : Ω × Mark → ℝ) :=
  @Measurable (Entry Ω) ℝ ((pred ℱ).prod inferInstance) _
    (fun p => F (p.1.2,p.1.1,p.2))

omit [IsProbabilityMeasure P] in
lemma field_meas (hu : Predictable ℱ u) (a) :
    @Measurable (Entry Ω) ℝ ((pred ℱ).prod inferInstance) _
      (fun p => root a (u p.1.1 p.1.2 p.2.1)) := by
  let _ := pred ℱ
  unfold Predictable at hu
  exact (hu.comp (measurable_fst.prodMk (measurable_snd (β := ℝ × ℝ)).fst)).pow_const (1/a)

lemma cone_mark (ha : a ∈ Ioo (1:ℝ) 2) (ℱ : Filtration ℝ m) (h t x : ℝ) :
    @Measurable (Entry Ω) ℝ ((pred ℱ).prod inferInstance) _
      (fun p => cone a (t+h) x p.1.1 p.2.1) := by
  let _ := pred ℱ
  exact profile_meas ha ((measurable_const (a := t+h)).sub ((past_time ℱ).comp measurable_fst))
    (measurable_const (a := x)) measurable_snd.fst

omit [IsProbabilityMeasure P] in
lemma earlyB_meas (H : Twin N μ η X Y u u') (h t x : ℝ) :
    MarkReal ℱ (earlyB X Y u u' a h t x) := by
  let _ := pred ℱ
  have hr := (cone_mark H.ha ℱ h t x).mul ((field_meas H.high.predictable a).sub
    (field_meas H.low.predictable a))
  have he : Measurable (fun q : Entry Ω => earlyGap X Y a h t x q.1) :=
    (earlyGap_meas H h t x).comp measurable_fst
  exact ((measurable_const (a := (1:ℝ))).sub (hr.mul measurable_snd.snd).neg.exp).div
    (he.exp.sub (measurable_const (a := (1:ℝ))))

omit [IsProbabilityMeasure P] in
lemma earlyChange_mark (H : Twin N μ η X Y u u') (b h t x : ℝ) :
    MarkTest ℱ (earlyChange X Y u u' a b h t x) := by
  let _ := pred ℱ
  have hr := (cone_mark H.ha ℱ h t x).mul (field_meas H.low.predictable a)
  have hb := earlyB_meas H h t x
  unfold MarkReal at hb
  exact ((hr.mul measurable_snd.snd).neg.exp.mul
    ((measurable_const (a := (1:ℝ))).add ((measurable_const (a := b)).mul hb))).ennreal_ofReal

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.earlyB_meas
#print axioms StableHeat.Growth.Sampling.earlyChange_mark

