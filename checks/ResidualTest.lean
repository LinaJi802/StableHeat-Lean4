import checks.ReadPair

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

def residual (a : ℝ) (μ : SPDE.State) (φ : ℝ → ℝ) (l : ℕ)
    (z : Lone T × VectorPaths T l) :=
  min 1 (dist (profileDiff μ φ z.1) (assembled a T l z))

lemma residual_nn (a μ φ T l) (z : Lone T × VectorPaths T l) :
    0 ≤ residual a μ φ l z :=
  le_min zero_le_one dist_nonneg

lemma residual_le (a μ φ T l) (z : Lone T × VectorPaths T l) :
    residual a μ φ l z ≤ 1 := min_le_left _ _

lemma residual_cont (ha : 0 < a) (μ : SPDE.State) (hT : 0 ≤ T) (hφ : SPDE.Test φ) (l) :
    Continuous (residual a μ φ l : Lone T × VectorPaths T l → ℝ) :=
  continuous_const.min (((profileDiff_cont μ hT hφ).comp continuous_fst).dist
    (assembled_cont ha T l))

open scoped BoundedContinuousFunction

def residualTest (ha : 0 < a) (μ : SPDE.State) (hT : 0 ≤ T) (hφ : SPDE.Test φ) (l) :
    (Lone T × VectorPaths T l) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup _ (residual_cont ha μ hT hφ l) 1 fun z =>
    (Real.norm_of_nonneg (residual_nn _ _ _ _ _ z)).trans_le (residual_le _ _ _ _ _ z)

omit m in
lemma peak_time {w : Ω} (hT : 0 ≤ T) (hi : IsCadlag (fun t => I (max t 0) w))
    (hj : IsCadlag (fun t => J (max t 0) w)) {v v' : Timeline T}
    (hv : ⇑v =ᵐ[spanTime T] fun t => I t w) (hv' : ⇑v' =ᵐ[spanTime T] fun t => J t w) :
    dist v v' ≤ T * peak (I-J) T w := by
  refine time_bound hT ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc,hv,hv'] with t ht ht' ht''
  rw [ht',ht'']
  exact peak_at (I := I-J) (w := w) (hi.sub hj) (Ioc_subset_Icc_self ht)

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.residual_nn
#print axioms Manuscript.Mesh.residual_le
#print axioms Manuscript.Mesh.residual_cont
#print axioms Manuscript.Mesh.peak_time

