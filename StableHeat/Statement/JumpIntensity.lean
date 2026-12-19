import StableHeat.Statement.Atoms
import StableHeat.Cut.Effective

/-! Compensation in the physical mass coordinate r. The test can depend
predictably on time, history, position, and actual jump mass. It vanishes
at zero, so that marks giving no jump are ignored. -/
noncomputable section
namespace StableHeat.Statement
open Set Real MeasureTheory ProbabilityTheory Function Filter Topology SPDE HalfLine
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {𝓖 : Filtration ℝ≥0 m}
  {a d T τ L R : ℝ} {μ : State} {N : Rain a P 𝓖} {X : Process Ω} {u : SpaceDensity Ω}

open Poisson
abbrev JumpTest (Ω : Type*) := ℝ≥0 → Ω → ℝ → ℝ → ℝ≥0∞
variable {G : JumpTest Ω}

def PredictableJumpTest (𝓖 : Filtration ℝ≥0 m) (G : JumpTest Ω) :=
  Measurable[𝓖.predictable.prod inferInstance] (fun q : (ℝ≥0 × Ω) × (ℝ × ℝ) =>
    G q.1.1 q.1.2 q.2.1 q.2.2)

def massTest (G : JumpTest Ω) (u : SpaceDensity Ω) (a : ℝ) (q : Ω × Mark) :=
  G q.2.1.toNNReal q.1 q.2.2.1 (u q.2.1.toNNReal q.1 q.2.2.1 ^ (1/a)*q.2.2.2)

lemma massTest_meas (h : PredictableDensity 𝓖 u) (hg : PredictableJumpTest 𝓖 G) (a) :
    Measurable[predict (extendTime 𝓖)] (massTest G u a) := by
  let _ := predict (extendTime 𝓖)
  let _ := pred (extendTime 𝓖)
  let _ := 𝓖.predictable
  have hu := predict_field (predictable_iff.mp h)
  have hm := predict_mark (extendTime 𝓖)
  exact Measurable.comp hg (((pred_clip 𝓖).comp (predict_time _)).prodMk
    (hm.snd.fst.prodMk ((hu.pow (measurable_const (a := 1/a))).mul hm.snd.snd)))

lemma jumpTest_space (hg : PredictableJumpTest 𝓖 G) (t w) :
    Measurable (uncurry (G t w)) := by
  let _ := 𝓖.predictable
  exact Measurable.comp hg ((measurable_const (a := (t,w))).prodMk measurable_id')

variable [IsProbabilityMeasure P]

theorem jump_intensity (S : WeakEquation N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hg : PredictableJumpTest 𝓖 G) (hz : ∀ t w y, G t w y 0 = 0) :
    AEMeasurable (fun w => ∫⁻ p, G p.1.toNNReal w p.2.1
      (u p.1.toNNReal w p.2.1 ^ (1/a)*p.2.2) ∂N.N w) P ∧
    (∫⁻ w, ∫⁻ p, G p.1.toNNReal w p.2.1
      (u p.1.toNNReal w p.2.1 ^ (1/a)*p.2.2) ∂N.N w ∂P) =
      ∫⁻ w, ∫⁻ t in Ioi (0:ℝ), ∫⁻ y, ∫⁻ r,
        G t.toNNReal w y r ∂nu a ∂(preState X t w : Measure ℝ) ∂volume ∂P := by
  have hm := massTest_meas S.1.predictable hg a
  have hk := hm.mono (predict_le (extendTime 𝓖)) le_rfl
  obtain ⟨hi,he⟩ := N.extend.toNoise.compensation hm
  refine ⟨hi,he.trans ?_⟩
  rw [lintegral_prod _ hk.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [pre_density S ha] with w hw
  have hw' : Measurable (fun p => massTest G u a (w,p)) := hk.comp measurable_prodMk_left
  rw [intensity,lintegral_prod _ hw'.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [hw] with t ht
  have hu := S.1.extend.predictable.space t w
  have ht' : Measurable (fun p : ℝ × ℝ => massTest G u a (w,t,p)) :=
    hw'.comp (measurable_const.prodMk measurable_id')
  have hg' := jumpTest_space hg t.toNNReal w
  have mh : Measurable (fun y => ∫⁻ r, G t.toNNReal w y r ∂nu a) :=
    hg'.lintegral_prod_right'
  rw [lintegral_prod _ ht'.aemeasurable,ht,
    lintegral_withDensity_eq_lintegral_mul _ hu.ennreal_ofReal mh]
  refine lintegral_congr (fun y => ?_)
  exact Cut.rescale (zero_lt_one.trans ha.1) (S.1.nonneg t.toNNReal w y)
    (f := G t.toNNReal w y) (hg'.comp measurable_prodMk_left) (hz _ _ _)

end StableHeat.Statement
