import checks.SignedEquation

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson
variable {a T s t r B : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ : SPDE.State} {ℱ : Filtration ℝ m}
  {N₀ : Poisson.Noise a P ℱ} {X : SPDE.Path Ω} {u : SPDE.Density Ω}
  {f g d : SPDE.Surface} {φ : ℝ → ℝ}

lemma backward_limit (hf : SPDE.Backward a T f) {q : ℝ → SPDE.State}
    (hq : SPDE.Cad q) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    Tendsto (fun k => movingI q T (hf.F k) (hf.D k) s t) atTop
      (𝓝 (endpoint q T f s t - movingQ q T (SPDE.power a f) s t)) := by
  obtain ⟨C,_,hc⟩ := hf.bound
  have hT := hs.trans (hst.trans ht)
  have h (r) (hr : r ∈ Icc (0:ℝ) T) :=
    eval_limit (q r) (fun k => ((hf.curve k).base.space r hr).measurable)
      (fun k y => (hc k _ hr y).1) (fun y => (hf.limits r hr y).1)
  have hl := (h _ ⟨le_min (hs.trans hst) hT,min_le_right t T⟩).sub
    (h _ ⟨le_min hs hT,min_le_right s T⟩)
  have hu := movingQ_limit (g := SPDE.power a f) hq hs ht hT hf.regular
    (fun k _ hr y => (hc k _ hr y).2) (fun r hr y => (hf.limits r hr y).2)
  exact (hl.sub hu).congr' (.of_forall fun k =>
    ((hf.curve k).stop hq hT hs hst ht (hf.equation k)).symm)

theorem backward_integral (hx : SPDE.Solution N₀ μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hf : SPDE.Backward a T f) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    LocalIntegral N₀ s t (movingSource a u f s t)
      (fun w => endpoint (SPDE.path X w) T f s t -
        movingQ (SPDE.path X w) T (SPDE.power a f) s t) := by
  obtain ⟨C,_,hc⟩ := hf.bound
  have he : Ioc s t ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc hs ht)
  exact moving_closed hx ha hs hst (F := hf.F) (B := C)
    (fun k => curve_test hx ha (hf.curve k) hs hst ht)
    (fun k _ hr x => (hc k _ (he hr) x).1)
    (fun r hr x => (hf.limits _ (he hr) x).1)
    (hx.cadlag.mono fun w hw => backward_limit hf (q := SPDE.path X w) hw hs hst ht)

end Details

end Manuscript

#print axioms Manuscript.Details.backward_limit
#print axioms Manuscript.Details.backward_integral

