import checks.GrowingCutoffs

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
open SPDE.Dynkin Levy
variable {φ : ℝ → ℝ} {w : ℝ}
open Poisson
variable {A B H V : SPDE.Density Ω} {G : Ω → Lone T}
  {Y : Ω → ℝ} {N : Noise a P ℱ} {I J : ℝ → Ω → ℝ}
variable {D₁ D₂ D₃ : Poisson.Field Ω} {b L : ℝ}
variable {p : StableHeat.Mark} {K : ℝ → Ω → ℝ}
variable {Z : SPDE.Path Ω}
variable {κ : ℕ → ℕ} {q : ℚ} {ψ : ℝ → ℝ} {g' : ℝ → ℝ}

def tailPart (n : ℕ) (t : ℝ × ℝ) := 1 - window n t.2
def outerMass (n : ℕ) (T : ℝ) (u : SPDE.Density Ω) (w : Ω) :=
  ∫ z, Joint.panel u w z * tailPart n z ∂strip T

lemma tail_bounds (n z) : tailPart n z ∈ Icc (0:ℝ) 1 := by
  obtain ⟨hl,hu⟩ := window_bounds n z.2
  exact ⟨sub_nonneg.mpr hu,sub_le_self _ hl⟩

lemma tail_meas (n) : Measurable (tailPart n) :=
  measurable_const.sub ((window_test n).meas.comp measurable_snd)

lemma tail_int {n} (hf : Integrable f (strip T)) :
    Integrable (fun z => f z * tailPart n z) (strip T) :=
  hf.mul_bdd (tail_meas n).aestronglyMeasurable (ae_of_all _ fun z =>
    (Real.norm_of_nonneg (tail_bounds n z).1).trans_le (tail_bounds n z).2)

lemma outerMass_meas (hu : SPDE.Predictable ℱ u) (n T) :
    Measurable (outerMass n T u) :=
  ((Joint.mpanel hu).mul ((tail_meas n).comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

lemma tail_tendsto (hf : Integrable f (strip T)) :
    Tendsto (fun n => ∫ z, f z * tailPart n z ∂strip T) atTop (𝓝 0) := by
  rw [← integral_zero (μ := strip T) (G := ℝ)]
  refine tendsto_integral_of_dominated_convergence (fun z => |f z|)
    (fun n => (tail_int (n := n) hf).1) hf.abs (fun n => ae_of_all _ fun z => ?_)
    (ae_of_all _ fun z => ?_)
  · rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (tail_bounds n z).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (tail_bounds n z).2
  exact tendsto_const_nhds.congr' ((window_eventually z.2).mono
    fun n hn => by simp [tailPart,hn])

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.tail_bounds
#print axioms Manuscript.Mesh.tail_meas
#print axioms Manuscript.Mesh.tail_int
#print axioms Manuscript.Mesh.outerMass_meas
#print axioms Manuscript.Mesh.tail_tendsto

