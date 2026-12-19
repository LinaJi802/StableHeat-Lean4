import checks.PrecedingCell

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

lemma coefficient_bound (hh : 0 < h) (r : ℝ × ℝ) (j) (X : Lone T) :
    ‖coefficient T h r j X‖ ≤ (h^2)⁻¹ * ‖X‖ := by
  have hi : Integrable (fun z => |extend X (z-r)|) :=
    (measurePreserving_sub_right volume r).integrable_comp_of_integrable (extend_int X).abs
  have ht := (average_bound hh (extend X) r j).trans
    ((setIntegral_le_integral hi (ae_of_all _ fun _ => abs_nonneg _)).trans_eq
      ((integral_sub_right_eq_self (fun z => |extend X z|) r).trans (extend_mass X)))
  exact (le_inv_mul_iff₀ (sq_pos_of_pos hh)).mpr (by rw [Real.norm_eq_abs]; exact ht)

def reader (T : ℝ) (l : ℕ) (j : ℤ × ℤ) : Lone T →L[ℝ] ℝ :=
  (coefficient T (step l) (previous l) j).mkContinuous _ (coefficient_bound (step_pos _) _ _)

def pastView (s : ℝ) (X : Lone T) : Lone T :=
  pack T ({z : ℝ × ℝ | z.1 ≤ s}.indicator (⇑X : ℝ × ℝ → ℝ))

lemma pastView_ae (s) (X : Lone T) :
    ⇑(pastView s X) =ᵐ[strip T] {z : ℝ × ℝ | z.1 ≤ s}.indicator (⇑X : ℝ × ℝ → ℝ) :=
  pack_coe ((L1.integrable_coeFn X).indicator (measurableSet_le measurable_fst measurable_const))

lemma reader_past (X : Lone T) (l j) :
    reader T l j (pastView (left (step l) j) X) = reader T l j X := by
  let s := left (step l) j
  change average (extend (pastView s X)) _ _ _ = average (extend X) _ _ _
  rw [previous_average,previous_average]
  refine congrArg (· / step l ^ 2) (integral_congr_ae ?_)
  filter_upwards [ae_restrict_mem (cell_meas _ _),
    ae_restrict_of_ae (extend_congr (pastView_ae s X))] with z hz he
  change (band T).indicator (⇑(pastView s X)) z = _
  rw [he]
  by_cases hb : z ∈ band T
  · rw [indicator_of_mem hb,indicator_of_mem (show z ∈ {p : ℝ × ℝ | p.1 ≤ s}
      from earlier_past _ _ hz),extend,indicator_of_mem hb]
  rw [indicator_of_notMem hb,extend,indicator_of_notMem hb]

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.coefficient_bound
#print axioms Manuscript.Mesh.pastView_ae
#print axioms Manuscript.Mesh.reader_past

