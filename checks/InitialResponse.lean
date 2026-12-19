import checks.FieldResponse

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

lemma fixed_zero [IsProbabilityMeasure P] (hT : 0 ≤ T) (hi : IntegralOn N D₁ T I) :
    I 0 =ᵐ[P] fun _ => 0 := by
  have hz := (hi.fixed 0 ⟨le_rfl,hT⟩).toLocal
  rw [show segmentField D₁ 0 0 = (fun _ _ => 0) by
    ext w p; simp [segmentField]] at hz
  exact hz.unique (LocalIntegral.zero N _ _) le_rfl

lemma response_zero [IsProbabilityMeasure P] (hT : 0 ≤ T) (hi : IntegralOn N D₁ T I)
    (μ : SPDE.State) (φ : ℝ → ℝ) (u : SPDE.Density Ω) :
    ∀ᵐ w ∂P, response T μ u φ I 0 w = eval μ φ := by
  filter_upwards [fixed_zero hT hi] with w hw
  simp [response,alongStrip,min_eq_left hT,strip,spanTime,hw]

theorem response_ae (hu : LimitField N μ T u) (hφ : SPDE.Test φ)
    (hi : fieldEquation N μ T u φ I) :
    ∀ᵐ w ∂P, ∀ᵐ t ∂spanTime T, SPDE.pair (u t w) φ = response T μ u φ I t w := by
  obtain ⟨_,_,hb⟩ := hφ.lap_bound
  filter_upwards [hi.2,hu.finite] with w hw hf
  filter_upwards [ae_restrict_mem measurableSet_Ioc,hw] with t ht hx
  rw [response,min_eq_left ht.2,alongStrip_eq hf hφ.lap_continuous.measurable hb ht.2]
  exact hx

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.fixed_zero
#print axioms Manuscript.Mesh.response_zero
#print axioms Manuscript.Mesh.response_ae

