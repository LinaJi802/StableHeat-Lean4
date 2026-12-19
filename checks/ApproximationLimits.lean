import checks.ExpectedApproximation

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
variable [IsProbabilityMeasure P] {K : Set (Lone T)}

theorem approximation_limits (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2)
    (μ : SPDE.State) (hT : 0 ≤ T) {b : ℕ → ℝ} (hb : ∀ i, 0 < b i)
    {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} {V : Ω' → Lone T}
    (hm : Measurable V) (hi : Integrable (fun w => ‖V w‖) Q) :
    Tendsto (fun l => ⨆ i, ∫ w, ‖sampleField R μ T (b i) w -
        delayed l (sampleField R μ T (b i) w)‖ ∂P) atTop (𝓝 0) ∧
    Tendsto (fun l => ∫ w, ‖V w - delayed l (V w)‖ ∂Q) atTop (𝓝 0) :=
  ⟨mean_sup_limit R ha μ hT hb,mean_limit hm hi⟩

lemma delayed_formula (X : Lone T) (l : ℕ) :
    ⇑(delayed l X) =ᵐ[strip T] fun z =>
      min (grid T l (previous l) (extend X) z) l := by
  filter_upwards [truncate_ae (operator T l (previous l) X) l,
    operator_ae X l (previous l)] with z he hz
  rw [delayed,he,hz]

lemma delayed_field_formula (hf : Integrable f (strip T)) (l : ℕ) :
    ⇑(delayed l (pack T f)) =ᵐ[strip T] fun z =>
      min (grid T l (previous l) ((band T).indicator f) z) l := by
  have he := delayed_formula (pack T f) l
  rw [grid_congr (extend_pack hf)] at he
  exact he

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.approximation_limits
#print axioms Manuscript.Mesh.delayed_formula
#print axioms Manuscript.Mesh.delayed_field_formula

