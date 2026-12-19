import checks.PairLaws

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open SPDE Counting Joint Poisson
variable {Ω Δ E : Type*} [m : MeasurableSpace Ω] [m' : MeasurableSpace Δ]
  [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {P : Measure Ω} {Q : Measure Δ} {ℱ : Filtration ℝ m} {ℋ : Filtration ℝ m'}
  {a c T ε : ℝ} {φ : ℝ → ℝ} {μ : SPDE.State} {δ : ℕ → ℝ}
  {N : Noise a P ℱ} {F : Ω → Lone T} {R : Rain a Q ℋ}
  {ρ : ProbabilityMeasure E} {ρs : ℕ → ProbabilityMeasure E}
  {V : E → Lone T} {Y : E → Measure StableHeat.Mark}
  {l : ℕ}

lemma mean_loss {W : Ω → Measure StableHeat.Mark} (ha : 0 < a) (hT : 0 ≤ T)
    (μ : SPDE.State) (hφ : SPDE.Test φ) (l)
    (hv : Continuous V) (hy : Vague Y) (hf : Measurable F) (hn : Measurable W)
    (hc : (ρ : Measure E).map (coordinates V Y) = P.map (coordinates F W)) :
    (∫ z, residualTest ha μ hT hφ l z ∂((ρ.map fun x =>
      (V x,cellVector a T l φ (Y x))) : Measure (Lone T × VectorPaths T l))) =
      ∫ w, loss a μ φ l (F w,W w) ∂P := by
  have h₁ : Measurable (coordinates V Y) := hv.measurable.prodMk hy.measurable
  have h₂ : Measurable (coordinates F W) := hf.prodMk hn
  have hm := loss_meas ha μ hT hφ l
  rw [ProbabilityMeasure.toMeasure_map,integral_map (φ := fun x => (V x,cellVector a T l φ (Y x)))
    (hv.measurable.prodMk ((cellVector_meas a T l hφ.meas).comp hy.measurable)).aemeasurable
    (residualTest ha μ hT hφ l).continuous.measurable.aestronglyMeasurable]
  exact (integral_map h₁.aemeasurable hm.aestronglyMeasurable).symm.trans
    ((congrArg (fun ν => ∫ z, loss a μ φ l z ∂ν) hc).trans
    (integral_map h₂.aemeasurable hm.aestronglyMeasurable))

variable [IsProbabilityMeasure Q]

theorem PairLaws.converge_loss (h : PairLaws R μ δ F N ρs ρ V Y)
    (ha : 0 < a) (hT : 0 ≤ T) (hφ : SPDE.Test φ) (l) :
    Tendsto (fun i => ∫ w, loss a μ φ l (sampleField R μ T (δ i) w,R.N w) ∂Q)
      atTop (𝓝 (∫ w, loss a μ φ l (F w,N.N w) ∂P)) := by
  have hh := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (h.loss_law hφ.meas l)
    (residualTest ha μ hT hφ l)
  rw [mean_loss ha _ _ _ _ h.field_cont h.marks h.field_meas (noise_meas N) h.after] at hh
  exact hh.congr' (Eventually.of_forall fun i => mean_loss ha hT μ hφ l h.field_cont h.marks
    (sampleField_meas _ _ _ _) R.measurable (h.before i))

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.mean_loss
#print axioms Manuscript.Mesh.PairLaws.converge_loss

