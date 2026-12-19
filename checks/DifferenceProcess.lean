import checks.PowerOfGap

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

omit m in
lemma segment_subtract (h : ∀ w p, D₃ w p = D₁ w p - D₂ w p)
    (t) (w) (p) : segmentField D₃ 0 t w p =
      segmentField D₁ 0 t w p + -segmentField D₂ 0 t w p := by
  by_cases hx : p.1 ∈ Ioc (0:ℝ) t <;> simp [segmentField,hx,h,sub_eq_add_neg]

lemma integral_subtract [IsProbabilityMeasure P] (hi : IntegralOn N D₁ T I)
    (hj : IntegralOn N D₂ T J) (h : ∀ w p, D₃ w p = D₁ w p - D₂ w p) :
    IntegralOn N D₃ T (I - J) := by
  refine ⟨(hi.cadlag.and hj.cadlag).mono (fun w hw => hw.1.sub hw.2),?_⟩
  intro t ht
  have he := ((hi.fixed t ht).toLocal.add (hj.fixed t ht).toLocal.neg).prob ht.1
  have heq : segmentField D₃ 0 t = fun w p =>
      segmentField D₁ 0 t w p + -segmentField D₂ 0 t w p :=
    funext fun w => funext fun p => segment_subtract h t w p
  rw [heq]
  exact he

lemma integral_gap [IsProbabilityMeasure P]
    (hi : IntegralOn N (linearField (amplitude a φ u)) T I)
    (hj : IntegralOn N (linearField (amplitude a φ V)) T J) :
    IntegralOn N (linearField (ampGap a φ u V)) T (I - J) :=
  integral_subtract hi hj fun _ _ => sub_mul _ _ _

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.segment_subtract
#print axioms Manuscript.Mesh.integral_subtract
#print axioms Manuscript.Mesh.integral_gap

