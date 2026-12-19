import checks.UniformGrid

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

def extend (X : Lone T) := (band T).indicator (⇑X : ℝ × ℝ → ℝ)

lemma extend_meas (X : Lone T) : Measurable (extend X) :=
  (Lp.stronglyMeasurable X).measurable.indicator (band_meas T)

lemma extend_int (X : Lone T) : Integrable (extend X) := by
  rw [extend,integrable_indicator_iff (band_meas _),IntegrableOn,band_measure]
  exact L1.integrable_coeFn X

lemma extend_mass (X : Lone T) :
    (∫ z, |extend X z|) = ‖X‖ := by
  have he : (fun z => |extend X z|) = (band T).indicator (fun z => ‖X z‖) := by
    ext z
    by_cases h : z ∈ band T <;> simp [extend,h,Real.norm_eq_abs]
  rw [he,integral_indicator (band_meas _),band_measure,L1.norm_eq_integral_norm]

lemma extend_ae (X : Lone T) : extend X =ᵐ[strip T] X := by
  have hm : ∀ᵐ z ∂strip T, z ∈ band T := by
    rw [← band_measure]
    exact ae_restrict_mem (band_meas T)
  exact hm.mono fun _ h => indicator_of_mem h _

lemma extend_congr (h : f =ᵐ[strip T] g) :
    (band T).indicator f =ᵐ[volume] (band T).indicator g := by
  rw [← band_measure] at h
  filter_upwards [(ae_restrict_iff' (band_meas T)).mp h] with z hz
  by_cases he : z ∈ band T
  · rw [indicator_of_mem he,indicator_of_mem he,hz he]
  rw [indicator_of_notMem he,indicator_of_notMem he]

lemma extend_pack (hf : Integrable f (strip T)) :
    extend (pack T f) =ᵐ[volume] (band T).indicator f :=
  extend_congr (pack_coe hf)

lemma extend_add (X Y : Lone T) :
    extend (X+Y) =ᵐ[volume] fun z => extend X z + extend Y z := by
  filter_upwards [extend_congr (Lp.coeFn_add X Y)] with z hz
  rw [extend,hz]
  by_cases h : z ∈ band T <;> simp [extend,h]

lemma extend_smul (c : ℝ) (X : Lone T) :
    extend (c • X) =ᵐ[volume] fun z => c * extend X z := by
  filter_upwards [extend_congr (Lp.coeFn_smul c X)] with z hz
  rw [extend,hz]
  by_cases h : z ∈ band T <;> simp [extend,h]

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.extend_int
#print axioms Manuscript.Mesh.extend_mass
#print axioms Manuscript.Mesh.extend_ae
#print axioms Manuscript.Mesh.extend_pack
#print axioms Manuscript.Mesh.extend_add
#print axioms Manuscript.Mesh.extend_smul

