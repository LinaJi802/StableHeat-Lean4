import checks.WeakResidual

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
variable [IsProbabilityMeasure Q]

theorem PairLaws.loss_vanish (h : PairLaws R μ δ F N ρs ρ V Y)
    (ha : a ∈ Ioo (1:ℝ) 2) (hT : 0 ≤ T) (hφ : SPDE.Test φ) :
    Tendsto (fun l => ∫ w, loss a μ φ l (F w,N.N w) ∂P) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact Eventually.of_forall fun _ =>
      hb.trans_le (integral_nonneg fun _ => (loss_range _ _ _ _ _ _).1)
  intro b hb
  have he : 0 < b/(T+1) := by positivity
  have ht : T * (b/(T+1)) < b := by
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    nlinarith
  filter_upwards [sample_loss R ha μ hT hφ he] with l hl
  exact (le_of_tendsto (h.converge_loss (zero_lt_one.trans ha.1) hT hφ l)
    ((h.cutoff_limit.eventually hl).mono fun _ hd => hd.le)).trans_lt ht

lemma PairLaws.field_before (h : PairLaws R μ δ F N ρs ρ V Y) (i) :
    (ρs i : Measure E).map V = Q.map (sampleField R μ T (δ i)) := by
  have he := congrArg (Measure.map Prod.fst) (h.before i)
  rw [Measure.map_map measurable_fst
      (show Measurable (coordinates V Y) from h.field_cont.measurable.prodMk h.marks.measurable),
    Measure.map_map measurable_fst
      (show Measurable (coordinates (sampleField R μ T (δ i)) R.N) from
        (sampleField_meas _ _ _ _).prodMk R.measurable)] at he
  exact he

omit [IsProbabilityMeasure Q] in
lemma PairLaws.field_after (h : PairLaws R μ δ F N ρs ρ V Y) :
    (ρ : Measure E).map V = P.map F := by
  have he := congrArg (Measure.map Prod.fst) h.after
  rw [Measure.map_map measurable_fst
      (show Measurable (coordinates V Y) from h.field_cont.measurable.prodMk h.marks.measurable),
    Measure.map_map measurable_fst
      (show Measurable (coordinates F N.N) from h.field_meas.prodMk (noise_meas N))] at he
  exact he

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.PairLaws.loss_vanish
#print axioms Manuscript.Mesh.PairLaws.field_before
#print axioms Manuscript.Mesh.PairLaws.field_after

