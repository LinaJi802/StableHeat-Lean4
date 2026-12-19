import checks.PastObservation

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

def PastField (ℱ : Filtration ℝ m) (F : Ω → Lone T) : Prop :=
  ∀ s ≥ 0, Measurable[ℱ s] (fun w => pastView s (F w))

lemma left_nn (hj : j ∈ cells T l) : 0 ≤ left (step l) j := by
  have ht := (Finset.mem_Ioc.mp (Finset.mem_product.mp hj).1).1
  have he : (1:ℝ) ≤ (j.1:ℝ) := by exact_mod_cast (show (1:ℤ) ≤ j.1 by omega)
  exact mul_nonneg (sub_nonneg.mpr he) (step_pos l).le

def cellValue (l : ℕ) (j : ℤ × ℤ) (X : Lone T) := min (reader T l j X) (l:ℝ)

lemma cellValue_cont (T l j) : Continuous (cellValue l j : Lone T → ℝ) :=
  (reader T l j).continuous.min continuous_const

lemma cellValue_meas (hp : PastField ℱ F) (hj : j ∈ cells T l) :
    Measurable[ℱ (left (step l) j)] (fun w => cellValue l j (F w)) := by
  have he := (cellValue_cont T l j).measurable.comp (hp _ (left_nn hj))
  simpa only [comp_def,cellValue,reader_past] using he

lemma cellValue_first (l) (hj : j.1 = 1) (X : Lone T) : cellValue l j X = 0 := by
  change min (average (extend X) (step l) (previous l) j) (l:ℝ) = 0
  rw [first_average (T := T) (f := extend X) (fun _ h => indicator_of_notMem h _) _ hj,
    min_eq_left (Nat.cast_nonneg _)]

def historyAverage (l : ℕ) (F : Ω → Lone T) : SPDE.Density Ω :=
  fun s w y => blocks (step l) (cells T l) (fun j => cellValue l j (F w)) (s,y)

omit m in
lemma historyAverage_eq (l) (F : Ω → Lone T) (w z) :
    Joint.panel (historyAverage l F) w z =
      min (grid T l (previous l) (extend (F w)) z) (l:ℝ) := by
  simp only [Joint.panel,historyAverage,grid,approx,blocks,Prod.mk.eta]
  split
  · rfl
  · exact (min_eq_left (Nat.cast_nonneg _)).symm

omit m in
lemma historyAverage_ae (l) (F : Ω → Lone T) (w) :
    Joint.panel (historyAverage l F) w =ᵐ[strip T] delayed l (F w) :=
  by
    filter_upwards [delayed_formula (F w) l] with z hz
    exact (historyAverage_eq l F w z).trans hz.symm

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.left_nn
#print axioms Manuscript.Mesh.cellValue_cont
#print axioms Manuscript.Mesh.cellValue_meas
#print axioms Manuscript.Mesh.cellValue_first
#print axioms Manuscript.Mesh.historyAverage_eq
#print axioms Manuscript.Mesh.historyAverage_ae

