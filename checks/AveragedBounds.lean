import checks.FiltrationOfField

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

def Positive (X : Lone T) := ∀ᵐ z ∂strip T, 0 ≤ X z

lemma packed_positive (hf : ∀ z, 0 ≤ f z) : Positive (pack T f) := by
  by_cases hi : Integrable f (strip T)
  · exact (pack_coe hi).mono fun z he => he.symm ▸ hf z
  rw [pack,dite_eq_right hi]
  exact (Lp.coeFn_zero ℝ 1 (strip T)).mono fun z hz => by rw [hz]; exact le_rfl

lemma extend_positive (hp : Positive X) : ∀ᵐ z ∂volume, 0 ≤ extend X z := by
  have hh : ∀ᵐ z ∂volume.restrict (band T), 0 ≤ X z := by rw [band_measure]; exact hp
  filter_upwards [(ae_restrict_iff' (band_meas T)).mp hh] with z hz
  by_cases hb : z ∈ band T
  · rw [extend,indicator_of_mem hb]
    exact hz hb
  · rw [extend,indicator_of_notMem hb]

lemma cellValue_bounds (hp : Positive X) (l : ℕ) (j) : cellValue l j X ∈ Icc (0:ℝ) l := by
  refine ⟨le_min ?_ (Nat.cast_nonneg _),min_le_right _ _⟩
  change 0 ≤ average (extend X) _ _ _
  rw [previous_average]
  exact div_nonneg (integral_nonneg_of_ae (ae_restrict_of_ae (extend_positive hp))) (sq_nonneg _)

omit m in
lemma history_bounds (w) (hp : Positive (F w)) (l : ℕ) (t x) :
    historyAverage l F t w x ∈ Icc (0:ℝ) l := by
  unfold historyAverage blocks
  split
  · exact cellValue_bounds hp _ _
  · exact ⟨le_rfl,Nat.cast_nonneg _⟩

omit m in
lemma history_outside (F : Ω → Lone T) (l : ℕ) (t w) (hx : x ∉ Ioc (-(l:ℝ)) l) :
    historyAverage l F t w x = 0 := by
  refine ite_eq_right fun hh => hx (((covered_grid T l (t,x)).mp hh).2)

omit m in
lemma history_first (F : Ω → Lone T) (l w x) (ht : t ∈ Ioc (0:ℝ) (step l)) :
    historyAverage l F t w x = 0 := by
  have h : t ∈ row (step l) 1 := by simpa [row] using ht
  unfold historyAverage blocks
  split
  · exact cellValue_first l ((row_iff (step_pos l)).mp h) _
  · rfl

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.packed_positive
#print axioms Manuscript.Mesh.extend_positive
#print axioms Manuscript.Mesh.cellValue_bounds
#print axioms Manuscript.Mesh.history_bounds
#print axioms Manuscript.Mesh.history_outside
#print axioms Manuscript.Mesh.history_first

