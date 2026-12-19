import checks.ScanPredictable
import checks.TransferScans

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Cloud Poisson SPDE
variable {a d v u x y z r t b s T R C : ℝ} {μ η : State} {ω : World} {p : Mark}
  {τ : World → WithTop ℝ} {A : Set World} {B : Set (Measure Mark)}
open Cut
namespace FindMark
variable {D F : Set Mark} {m : Measure Mark} {p q : Mark}
open Joint Counting
variable {Ω : Type*} [ms : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ ms} {R : Counting.Rain a P ℱ}
  {X Y : SPDE.Path Ω} {v₁ v₂ : SPDE.Density Ω} {f : ℝ → ℝ}

lemma transfer_cut (h : CutSolution R d μ X v₁)
    (he : ∀ᵐ w ∂P, (∀ r ≥ 0, X r w = Y r w) ∧ ∀ r x, v₁ r w x = v₂ r w x)
    (had : ∀ t ≥ 0, Measurable[ℱ t] (Y t)) (hn : ∀ t w x, 0 ≤ v₂ t w x)
    (hp : Predictable ℱ v₂) : CutSolution R d μ Y v₂ := by
  refine ⟨⟨had,?_,?_,hn,hp,?_⟩,?_,fun s hs t ht f hf =>
    transfer_integral hs ht (h.equation s hs t ht f hf) he⟩
  · filter_upwards [h.cadlag,he] with w hw hx
    rw [show (fun t => Y (max t 0) w) = (fun t => X (max t 0) w) from
      funext fun t => (hx.1 _ (le_max_right t 0)).symm]
    exact hw
  · filter_upwards [h.initial,he] with w hw hx
    exact (hx.1 0 le_rfl).symm.trans hw
  · have hh : ∀ᵐ z ∂P.prod (volume.restrict (Ioi (0:ℝ))), 0 < z.2 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [h.represents,Measure.quasiMeasurePreserving_fst.ae he,hh] with z hz hx ht
    simpa only [hx.1 z.2 ht.le,hx.2] using hz
  · intro T
    filter_upwards [h.finite T,he] with w hw hx
    rw [show panel v₂ w = panel v₁ w from funext fun z => (hx.2 z.1 z.2).symm]
    exact hw

def countPath (R : Counting.Rain a P ℱ) (F : Set Mark) (μ : State) (d : ℝ) : SPDE.Path Ω :=
  fun t w => byCounts a d F μ t (R.config w)

def countField (R : Counting.Rain a P ℱ) (F : Set Mark) (μ : State) (d : ℝ) : SPDE.Density Ω :=
  fun t w => beforeCounts a d F μ t (R.config w)

lemma count_agreement (R : Counting.Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hf : MeasurableSet F) (hF : intensity a F < ∞) (μ) :
    ∀ᵐ w ∂P, (∀ r ≥ 0, R.path d μ r w = countPath R F μ d r w) ∧
      ∀ r x, R.field d μ r w x = countField R F μ d r w x := by
  filter_upwards [R.config_law.quasiMeasurePreserving.ae (run_ae ha hd μ hf hF)] with w hw
  exact ⟨fun _ hr => (hw.byCounts_eq hr).symm,fun t x => (hw.beforeCounts_eq t x).symm⟩

theorem equation_by_counts (R : Counting.Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hf : MeasurableSet F) (hF : intensity a F < ∞) (μ) :
    CutSolution R d μ (countPath R F μ d) (countField R F μ d) :=
  transfer_cut (R.regular ha hd μ) (count_agreement R ha hd hf hF μ)
    (fun t _ => (byCounts_adapted _ _ _ _ hf).comp (R.config_adapted t))
    (fun t w x => beforeCounts_nn _ _ _ _ t (R.config w) x)
    (predictable_pull (j := R.config) (u := beforeCounts a d F μ) R.config_adapted (beforeCounts_pred a d μ hf))

end FindMark

end Details

end Manuscript

#print axioms Manuscript.Details.FindMark.transfer_cut
#print axioms Manuscript.Details.FindMark.count_agreement
#print axioms Manuscript.Details.FindMark.equation_by_counts

