import StableHeat.Statement.JumpIntensity
import StableHeat.Statement.CutJumps
import StableHeat.Cut.Branch

/-! The compensator of effective jumps in the regularization. -/
noncomputable section
namespace StableHeat.Statement
open Set Real MeasureTheory ProbabilityTheory Function Filter Topology SPDE HalfLine
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {𝓖 : Filtration ℝ≥0 m}
  {a d T τ L R : ℝ} {μ : State} {N : Rain a P 𝓖} {X : Process Ω} {u : SpaceDensity Ω}
variable [IsProbabilityMeasure P]

open Poisson

def cutMeasure (a d : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (0:ℝ))).withDensity
    fun r => ENNReal.ofReal (cAlpha a * (r+d)^(-1-a))

instance (a d : ℝ) : SigmaFinite (cutMeasure a d) := by unfold cutMeasure; infer_instance

variable {G : JumpTest Ω}
lemma cut_image (ha : 0 < a) (hd : 0 < d) {x : ℝ} (hx : 0 ≤ x) {f : ℝ → ℝ≥0∞}
    (hm : Measurable f) (hf : f 0 = 0) :
    (∫⁻ z, f (max (x ^ (1/a)*z-d) 0) ∂nu a) =
      ENNReal.ofReal x * ∫⁻ r, f r ∂cutMeasure a d := by
  rw [cutMeasure,lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hm]
  exact Cut.image_law ha hd hx hm hf

theorem cutoff_pre_density (N : Rain a P 𝓖) (ha : a ∈ Ioo (1:ℝ) 2)
    (hd : 0 < d) (μ : State) :
    ∀ᵐ w ∂P, ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      (preState (cutoffPath N μ d) t w : Measure ℝ) =
        volume.withDensity (fun y => ENNReal.ofReal (cutoffDensity N μ d t.toNNReal w y)) := by
  filter_upwards [cutoff_jumps N ha hd μ,no_mark_ae N,
    Measure.ae_ae_of_ae_prod (cutoff_equation N ha hd μ).1.represents] with w hj hw he
  filter_upwards [hw,he,ae_restrict_mem measurableSet_Ioi] with t hm ht hp
  rw [← hj.2.1 t hp hm]
  exact ht

theorem cutoff_intensity (N : Rain a P 𝓖) (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ : State)
    (hg : PredictableJumpTest 𝓖 G) (hz : ∀ t w y, G t w y 0 = 0) :
    AEMeasurable (fun w => ∫⁻ p, G p.1.toNNReal w p.2.1
      (max (cutoffDensity N μ d p.1.toNNReal w p.2.1 ^ (1/a)*p.2.2-d) 0) ∂N.N w) P ∧
    (∫⁻ w, ∫⁻ p, G p.1.toNNReal w p.2.1
      (max (cutoffDensity N μ d p.1.toNNReal w p.2.1 ^ (1/a)*p.2.2-d) 0) ∂N.N w ∂P) =
      ∫⁻ w, ∫⁻ t in Ioi (0:ℝ), ∫⁻ y, ∫⁻ r,
        G t.toNNReal w y r ∂cutMeasure a d ∂(preState (cutoffPath N μ d) t w : Measure ℝ)
          ∂volume ∂P := by
  let u := cutoffDensity N μ d
  have S := cutoff_equation N ha hd μ
  let G' : JumpTest Ω := fun t w y r => G t w y (max (r-d) 0)
  have hg' : PredictableJumpTest 𝓖 G' := by
    let _ := 𝓖.predictable
    exact Measurable.comp hg (measurable_fst.prodMk (measurable_snd.fst.prodMk
      ((measurable_snd.snd.sub measurable_const).max measurable_const)))
  have hm := massTest_meas S.1.predictable hg' a
  have hk := hm.mono (predict_le (extendTime 𝓖)) le_rfl
  obtain ⟨hi,he⟩ := N.extend.toNoise.compensation hm
  refine ⟨hi,he.trans ?_⟩
  rw [lintegral_prod _ hk.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [cutoff_pre_density N ha hd μ] with w hw
  have hw' : Measurable (fun p => massTest G' u a (w,p)) := hk.comp measurable_prodMk_left
  rw [intensity,lintegral_prod _ hw'.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [hw] with t ht
  have hu := S.1.extend.predictable.space t w
  have ht' : Measurable (fun p : ℝ × ℝ => massTest G' u a (w,t,p)) :=
    hw'.comp (measurable_const.prodMk measurable_id')
  have hg' := jumpTest_space hg t.toNNReal w
  have mh : Measurable (fun y => ∫⁻ r, G t.toNNReal w y r ∂cutMeasure a d) :=
    hg'.lintegral_prod_right'
  rw [lintegral_prod _ ht'.aemeasurable,ht,
    lintegral_withDensity_eq_lintegral_mul _ hu.ennreal_ofReal mh]
  refine lintegral_congr (fun y => ?_)
  exact cut_image (zero_lt_one.trans ha.1) hd (S.1.nonneg t.toNNReal w y)
    (f := G t.toNNReal w y) (hg'.comp measurable_prodMk_left) (hz _ _ _)

end StableHeat.Statement

