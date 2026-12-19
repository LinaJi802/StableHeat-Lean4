import checks.VanishingReplacements

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open Poisson
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s r t T x y v B C L : ℝ} {N : Noise a P ℱ} {f : StableHeat.Mark → ℝ}
  {F G H : Poisson.Field Ω} {X U V W Y Z : Ω → ℝ} {A D : Set Ω} {b : Prop}
  {I : ℝ → Ω → ℝ}
open Counting
variable {p : StableHeat.Mark} {k : ℕ → ℕ} {n : ℕ} {c d : ℝ}
  {E : ℕ → ℝ} {φ : ℝ → ℝ} {j : ℤ × ℤ} {l : ℕ}

def markWindow (n : ℕ) := Icc (step n) ((step n)⁻¹)

def compactMarks (n : ℕ) (f : StableHeat.Mark → ℝ) :=
  {p : StableHeat.Mark | p.2.2 ∈ markWindow n}.indicator f

lemma compactMarks_meas (hm : Measurable f) (n) :
    Measurable (compactMarks n f) := hm.indicator (measurable_snd.snd measurableSet_Icc)

lemma window_exhaust (hx : 0 < x) : ∀ᶠ n in atTop, x ∈ markWindow n := by
  filter_upwards [step_limit.eventually (gt_mem_nhds hx),
    step_limit.eventually (gt_mem_nhds (inv_pos.mpr hx))] with n hn he
  exact ⟨hn.le,(le_inv_comm₀ hx (step_pos n)).mpr he.le⟩

lemma mark_eventually (a : ℝ) (f : StableHeat.Mark → ℝ) :
    ∀ᵐ p ∂StableHeat.intensity a, ∀ᶠ n in atTop, compactMarks n f p = f p := by
  have he : ∀ᵐ q ∂(volume : Measure ℝ).prod (nu a), 0 < q.2 :=
    Measure.quasiMeasurePreserving_snd.ae (Levy.ae_pos a)
  have hz : ∀ᵐ p ∂StableHeat.intensity a, 0 < p.2.2 := Measure.quasiMeasurePreserving_snd.ae he
  filter_upwards [hz] with p hp
  exact (window_exhaust hp).mono fun n hn => indicator_of_mem
    (show p ∈ {p : StableHeat.Mark | p.2.2 ∈ markWindow n} from hn) f

structure MarkInput (a s t : ℝ) (f : StableHeat.Mark → ℝ) : Prop where
  meas : Measurable f
  compact : ∀ n, Slab a s t (compactMarks n f)
  cost : Integrable (fun p => toll (f p)) (StableHeat.intensity a)

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.compactMarks_meas
#print axioms Manuscript.Mesh.window_exhaust
#print axioms Manuscript.Mesh.mark_eventually

