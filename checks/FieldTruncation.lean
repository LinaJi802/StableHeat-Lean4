import checks.UniformNorm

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

def truncate (l : ℕ) (X : Lone T) : Lone T :=
  pack T (fun z => min (X z) (l:ℝ))

lemma min_diff (x y c : ℝ) : |min x c - min y c| ≤ |x-y| := by
  simpa only [sub_self,abs_zero,max_eq_left (abs_nonneg (x-y))] using
    abs_min_sub_min_le_max x c y c

lemma abs_min_nat (x : ℝ) (l : ℕ) : |min x (l:ℝ)| ≤ |x| := by
  simpa only [min_eq_left (Nat.cast_nonneg l),sub_zero] using min_diff x 0 l

lemma truncate_int (X : Lone T) (l : ℕ) :
    Integrable (fun z => min (X z) (l:ℝ)) (strip T) :=
  (L1.integrable_coeFn X).abs.mono'
    (((Lp.stronglyMeasurable X).measurable.min measurable_const).aestronglyMeasurable)
    (ae_of_all _ fun _ => (Real.norm_eq_abs _).trans_le (abs_min_nat _ _))

lemma truncate_ae (X : Lone T) (l : ℕ) :
    ⇑(truncate l X) =ᵐ[strip T] (fun z => min (X z) (l:ℝ)) :=
  pack_coe (truncate_int X l)

lemma truncate_contract (X Y : Lone T) (l) :
    dist (truncate l X) (truncate l Y) ≤ dist X Y := by
  rw [truncate,truncate,pack_dist (truncate_int X l) (truncate_int Y l),distance_formula]
  exact integral_mono ((truncate_int X l).sub (truncate_int Y l)).abs
    ((L1.integrable_coeFn X).sub (L1.integrable_coeFn Y)).abs fun _ => min_diff _ _ _

lemma truncate_zero (T) (l : ℕ) : truncate l (0 : Lone T) = 0 := by
  apply Lp.ext
  filter_upwards [truncate_ae (0 : Lone T) l,Lp.coeFn_zero ℝ 1 (strip T)] with z hz he
  rw [hz,he]
  exact min_eq_left (Nat.cast_nonneg _)

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.min_diff
#print axioms Manuscript.Mesh.abs_min_nat
#print axioms Manuscript.Mesh.truncate_ae
#print axioms Manuscript.Mesh.truncate_contract
#print axioms Manuscript.Mesh.truncate_zero

