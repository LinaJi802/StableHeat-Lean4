import checks.LimitExtraction

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

namespace Coupled
open SPDE Counting Joint Poisson
open scoped StableHeat.Restart.Space
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t T ε d e ξ : ℝ} {R : Rain a P ℱ} {δ η : ℕ → ℝ} {μ : SPDE.State}
  {i j n : ℕ} {κ : ℕ → ℕ}

abbrev Space := SampleSpace × SampleSpace

def first (n : ℕ) (z : Space) := limitProjection n z.1
def second (n : ℕ) (z : Space) := limitProjection n z.2
def marks (z : Space) := limitMarks z.1

lemma first_cont (n) : Continuous (first n) := (projection_cont n).comp continuous_fst
lemma second_cont (n) : Continuous (second n) := (projection_cont n).comp continuous_snd
lemma vague : Vague marks := marks_vague.comp continuous_fst

def draw (R : Rain a P ℱ) (μ : SPDE.State) (d e : ℝ) (w : Ω) : Space :=
  (sampling R μ d w,sampling R μ e w)

variable [IsProbabilityMeasure P]

lemma draw_meas (R : Rain a P ℱ) (μ d e) : Measurable (draw R μ d e) :=
  (sampling_meas R μ d).prodMk (sampling_meas R μ e)

def law (R : Rain a P ℱ) (μ : SPDE.State) (d e : ℝ) : ProbabilityMeasure Space :=
  ProbabilityMeasure.map (⟨P,inferInstance⟩ : ProbabilityMeasure Ω) (draw R μ d e)

lemma law_measure (R : Rain a P ℱ) (μ d e) :
    (law R μ d e : Measure Space) = P.map (draw R μ d e) :=
  ProbabilityMeasure.toMeasure_map (⟨P,inferInstance⟩ : ProbabilityMeasure Ω)

theorem draw_compact (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2) (μ : SPDE.State) (hε : 0 < ε) :
    ∃ K : Set Space, IsCompact K ∧
      ∀ d > 0, ∀ e > 0, P.real {w | draw R μ d e w ∉ K} ≤ ε := by
  obtain ⟨C,hC,h⟩ := samples_compact R ha μ (half_pos hε)
  refine ⟨C ×ˢ C,hC.prod hC,fun d hd e he => ?_⟩
  have hs : {w | draw R μ d e w ∉ C ×ˢ C} ⊆
      {w | sampling R μ d w ∉ C} ∪ {w | sampling R μ e w ∉ C} := by
    intro w hw
    by_contra hn
    exact hw ⟨Classical.byContradiction fun hh => hn (.inl hh),
      Classical.byContradiction fun hh => hn (.inr hh)⟩
  exact (measureReal_mono hs).trans ((measureReal_union_le _ _).trans
    ((add_le_add (h _ hd) (h _ he)).trans_eq (add_halves ε)))

end Coupled

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.Coupled.vague
#print axioms Manuscript.Mesh.Coupled.draw_meas
#print axioms Manuscript.Mesh.Coupled.law_measure
#print axioms Manuscript.Mesh.Coupled.draw_compact

