import checks.DoobSquare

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

def markSquare (a : ℝ) (F : Poisson.Field Ω) (w : Ω) (z : ℝ × ℝ) :=
  ∫⁻ r, ENNReal.ofReal (F w (z.1,z.2,r) ^ 2) ∂nu a

lemma markSquare_meas (a) (hm : Known ℱ D₁) (w : Ω) :
    Measurable (markSquare a D₁ w) := by
  have he : Measurable (fun p : (ℝ × ℝ) × ℝ =>
      ENNReal.ofReal (D₁ w (p.1.1,p.1.2,p.2) ^ 2)) :=
    ((hm.meas.of_uncurry_left.comp
      (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))).pow_const 2).ennreal_ofReal
  exact he.lintegral_prod_right'

lemma markSquare_strip (a T) (hm : Known ℱ D₁) (w : Ω) :
    (∫⁻ p, ENNReal.ofReal (segmentField D₁ 0 T w p ^ 2) ∂StableHeat.intensity a) =
      ∫⁻ z, markSquare a D₁ w z ∂strip T := by
  have hp : Measurable (fun p => ENNReal.ofReal (segmentField D₁ 0 T w p ^ 2)) :=
    ((hm.segment _ _).meas.of_uncurry_left.pow_const 2).ennreal_ofReal
  rw [StableHeat.intensity,lintegral_prod _ hp.aemeasurable,
    lintegral_prod _ (markSquare_meas a hm w).aemeasurable]
  unfold Joint.spanTime
  rw [← Measure.restrict_restrict_of_subset (show Ioc (0:ℝ) T ⊆ Ioi 0 from fun _ ht => ht.1),
    ← lintegral_indicator measurableSet_Ioc]
  refine lintegral_congr fun t => ?_
  have ht : Measurable (fun y => ENNReal.ofReal (segmentField D₁ 0 T w (t,y) ^ 2)) := hp.comp (measurable_prodMk_left (x := t))
  rw [lintegral_prod _ ht.aemeasurable]
  by_cases hh : t ∈ Ioc (0:ℝ) T
  · rw [indicator_of_mem hh]
    simp only [segmentField,ite_eq_left hh,markSquare]
  rw [indicator_of_notMem hh]
  simp [segmentField,hh]

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.markSquare_meas
#print axioms Manuscript.Mesh.markSquare_strip

