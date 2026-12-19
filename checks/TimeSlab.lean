import checks.UniformTranslation
import StableHeat.Law.Lone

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

def band (T : ℝ) : Set (ℝ × ℝ) := Ioc (0:ℝ) T ×ˢ univ

lemma band_meas (T) : MeasurableSet (band T) := measurableSet_Ioc.prod MeasurableSet.univ

lemma band_mem : z ∈ band T ↔ z.1 ∈ Ioc (0:ℝ) T := by simp [band]

lemma band_measure (T) : volume.restrict (band T) = strip T := by
  rw [Measure.volume_eq_prod]
  exact (Measure.restrict_prod_eq_prod_univ _).symm

def padded (T : ℝ) (u : SPDE.Density Ω) (w : Ω) := (band T).indicator (Joint.panel u w)
def heatBox (T : ℝ) (μ : SPDE.State) :=
  (band T).indicator (fun z : ℝ × ℝ => M z.1 z.2 μ)

lemma padded_meas (T) (hu : SPDE.Predictable ℱ u) :
    Measurable (uncurry (padded T u)) :=
  Measurable.ite (measurable_snd (band_meas T)) (Joint.mpanel hu) measurable_const

omit m in
lemma padded_nn (T) (hn : ∀ t w x, 0 ≤ u t w x) (w z) : 0 ≤ padded T u w z :=
  indicator_nonneg (fun _ _ => hn _ _ _) _

lemma heatBox_meas (T μ) : Measurable (heatBox T μ) :=
  (Physical.mM measurable_const measurable_fst measurable_snd).indicator (band_meas T)

lemma heatBox_nn (T μ z) : 0 ≤ heatBox T μ z :=
  indicator_nonneg (fun _ h => M_nn (band_mem.mp h).1 _ _) z

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.band_measure
#print axioms Manuscript.Mesh.padded_meas
#print axioms Manuscript.Mesh.padded_nn
#print axioms Manuscript.Mesh.heatBox_meas
#print axioms Manuscript.Mesh.heatBox_nn

