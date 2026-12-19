import checks.KnownCoefficient
import checks.TaggedFees
import StableHeat.Picard.History

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open SPDE Counting Joint
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d T s t x y h ε C c : ℝ} {μ : SPDE.State} {u : SPDE.Density Ω} {R : Rain a P ℱ}
  {L D : Set (ℝ × ℝ)} {e z q : ℝ × ℝ} {f g : ℝ × ℝ → ℝ}
  {U : Ω → ℝ × ℝ → ℝ}
variable {i j : ℤ × ℤ} {k b : ℤ} {l n : ℕ} {S : Finset (ℤ × ℤ)}
  {r : ℝ × ℝ} {v : ℝ}
variable {X Y : Joint.Lone T}
variable {δ : ℝ} {F : Ω → Lone T}

lemma predictable_block (l : ℕ) (j : ℤ × ℤ) (V : Ω → ℝ)
    (hm : Measurable[ℱ (left (step l) j)] V) :
    SPDE.Predictable ℱ (fun t w x =>
      (cell (step l) j).indicator (fun _ => V w) (t,x)) := by
  classical
  let _ := SPDE.pred ℱ
  have hf : Measurable (Prod.fst : (ℝ × Ω) × ℝ → ℝ × Ω) := measurable_fst
  have ht := (Cut.pred_time ℱ).comp hf
  have hb := (ht.prodMk measurable_snd) (cell_meas (step l) j)
  have hv := (Growth.Sampling.Quadratic.prior_weight hm).comp hf
  unfold SPDE.Predictable
  convert hv.indicator hb using 1
  ext q
  simp only [indicator_apply,mem_preimage,comp_apply]
  by_cases hx : (q.1.1,q.2) ∈ cell (step l) j
  · have hy : left (step l) j < q.1.1 := hx.1.1
    simp [hx,hy]
  · simp [hx]

theorem historyAverage_pred (hp : PastField ℱ F) (l) :
    SPDE.Predictable ℱ (historyAverage l F) := by
  unfold SPDE.Predictable historyAverage
  simp only [blocks_sum (step_pos l),Finset.sum_apply]
  exact Finset.measurable_sum _ fun j hj =>
    predictable_block l j _ (cellValue_meas hp hj)

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.predictable_block
#print axioms Manuscript.Mesh.historyAverage_pred

