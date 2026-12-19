import checks.AveragedBounds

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

lemma packed_cell_formula (hi : Integrable f (strip T)) (l : ℕ) (j) :
    cellValue l j (pack T f) = min
      ((∫ z in cell (step l) (earlier j), (band T).indicator f z) / step l ^ 2) (l:ℝ) := by
  change min (average (extend (pack T f)) (step l) (previous l) j) (l:ℝ) = _
  rw [previous_average,integral_congr_ae (ae_restrict_of_ae (extend_pack hi))]

omit m in
lemma averaged_on_cell (F : Ω → Lone T) (w) (hj : j ∈ cells T l)
    (hz : z ∈ cell (step l) j) :
    Joint.panel (historyAverage l F) w z = cellValue l j (F w) := by
  simp only [Joint.panel,historyAverage,blocks,Prod.mk.eta,
    (cell_iff (step_pos l)).mp hz,ite_eq_left hj]

theorem sample_formula [IsProbabilityMeasure P] (R : Rain a P ℱ)
    (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ T) (l : ℕ) :
    SPDE.Predictable ℱ (historyAverage l (sampleField R μ T d)) ∧
    (∀ t w x, historyAverage l (sampleField R μ T d) t w x ∈ Icc (0:ℝ) l) ∧
    ∀ᵐ w ∂P, ∀ j ∈ cells T l, ∀ z ∈ cell (step l) j,
      Joint.panel (historyAverage l (sampleField R μ T d)) w z = min
        ((∫ q in cell (step l) (earlier j),
          (band T).indicator (Joint.panel (R.field d μ) w) q) / step l ^ 2) (l:ℝ) := by
  have h := R.regular ha hd μ
  refine ⟨historyAverage_pred (past_sample R ha hd μ T) _,
    fun t w x => history_bounds w (packed_positive (fun z => h.nonneg z.1 w z.2)) _ _ _,?_⟩
  filter_upwards [h.finite T] with w hw j hj z hz
  exact (averaged_on_cell _ w hj hz).trans (packed_cell_formula hw _ _)

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.packed_cell_formula
#print axioms Manuscript.Mesh.averaged_on_cell
#print axioms Manuscript.Mesh.sample_formula

