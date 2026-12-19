import checks.SimultaneousMarginals

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

namespace Coupled
set_option synthInstance.maxSize 512
open SPDE Counting Joint Poisson
open scoped StableHeat.Restart.Space
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t T ε d e ξ : ℝ} {R : Rain a P ℱ} {δ η : ℕ → ℝ} {μ : SPDE.State}
  {i j n : ℕ} {κ : ℕ → ℕ}

abbrev PairFields := SequenceFields × SequenceFields

def both (s : ℝ) (z : Space) : PairFields :=
  (views s first z,views s second z)

lemma both_cont (s) : Continuous (both s) :=
  (views_cont s first_cont).prodMk (views_cont s second_cont)

lemma both_meas (s) : Measurable (both s) :=
  (views_meas s (fun i => (first_cont i).measurable)).prodMk
    (views_meas s (fun i => (second_cont i).measurable))

variable [IsProbabilityMeasure P]
variable {ρ : ProbabilityMeasure Space} {ρs : ℕ → ProbabilityMeasure Space}

lemma sampled_past (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2) (μ : SPDE.State)
    (hd : 0 < d) (hs : 0 ≤ s) :
    Measurable[ℱ s] (views s (fun i => sampleField R μ i d)) :=
  @Measurable.of_eval Ω ℕ (fun i => Lone i) (ℱ s) _ _ fun i => past_sample R ha hd μ i s hs

theorem split_before (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2) (μ : SPDE.State)
    (hd : 0 < d) (he : 0 < e) (hs : 0 ≤ s) :
    splitAtTime s (law R μ d e : Measure Space) (both s) marks := by
  let G := both s ∘ draw R μ d e
  have hm := (both_meas s).comp (draw_meas R μ d e)
  have hp : Measurable[ℱ s] G :=
    (sampled_past R ha μ hd hs).prodMk (sampled_past R ha μ he hs)
  have hh : (law R μ d e : Measure Space).map (fun z => (both s z, marks z)) =
      P.map (fun w => (G w,R.N w)) := by
    rw [law_measure,Measure.map_map ((both_meas s).prodMk vague.measurable) (draw_meas ..)]
    exact Measure.map_congr ((rain_enclosed R ha).mono fun w hw => Prod.ext rfl hw)
  exact (split_transfer s (both_meas s) vague.measurable hm R.measurable hh).mpr
    (split_of_past R hs hp)

theorem CoupledLaw.noise (h : CoupledLaw R μ δ η ρ) :
    (ρ : Measure Space).map marks = Counting.shared a :=
  vague.marginal h.joint_limit h.left.shared

theorem CoupledLaw.independent (h : CoupledLaw R μ δ η ρ) (s) (hs : 0 ≤ s) :
    splitAtTime s (ρ : Measure Space) (both s) marks := by
  let := TopologicalSpace.metrizableSpaceMetric PairFields
  exact vague.split_limit h.joint_limit h.left.shared (both_cont s)
    (fun k => split_before R h.range_a μ (h.left_pos k) (h.right_pos k) hs)

end Coupled

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.Coupled.both_cont
#print axioms Manuscript.Mesh.Coupled.sampled_past
#print axioms Manuscript.Mesh.Coupled.split_before
#print axioms Manuscript.Mesh.Coupled.CoupledLaw.noise
#print axioms Manuscript.Mesh.Coupled.CoupledLaw.independent

