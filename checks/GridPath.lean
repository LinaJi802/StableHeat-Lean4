import checks.CellVector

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
variable {ν : Measure StableHeat.Mark}

variable [IsProbabilityMeasure P]

theorem grid_path (ha : a ∈ Ioo (1:ℝ) 2) (hφ : Measurable φ) (hb : ∀ y, |φ y| ≤ c)
    (hp : PastField ℱ F) (hT : 0 ≤ T) (hi : IntegralOn N (tested a φ (historyAverage l F)) T I) :
    ∀ᵐ w ∂P, ⇑(assembled a T l (F w, cellVector a T l φ (N.N w))) =ᵐ[spanTime T]
      fun t => I t w := by
  have he := on_rightGrid (P := P) (D := fun w t =>
    I t w = ∑ j ∈ cells T l, multiplier a l j (F w) * readCell a l j φ t (N.N w))
    hT (fun _ ht => grid_read ha hφ hb hp ht hi)
  have hg := ae_all_iff.mpr (fun j : ↥(cells T l) => cellPath_limit N ha hφ hb j.property hT)
  filter_upwards [hi.cadlag,he,hg] with w hc hw hg'
  refine (assembled_coe a T l (F w, cellVector a T l φ (N.N w))).trans ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_all_iff.mpr hg'] with t ht ht'
  apply tendsto_nhds_unique _ (rightGrid_cadlag (u := fun r => I r w) hc ht)
  have hh := tendsto_finsetSum Finset.univ (fun (j : ↥(cells T l)) _ =>
    (ht' j).const_mul (multiplier a l j.val (F w)))
  refine hh.congr' (Eventually.of_forall ?_)
  intro n
  refine Eq.trans ?_ (hw t n).symm
  exact Finset.sum_coe_sort (cells T l)
    (fun j => multiplier a l j (F w) * readCell a l j φ (rightGrid T n t) (N.N w))

theorem grid_identity (ha : a ∈ Ioo (1:ℝ) 2) (hφ : Measurable φ) (hb : ∀ y, |φ y| ≤ c)
    (hp : PastField ℱ F) (hT : 0 ≤ T) (hi : IntegralOn N (tested a φ (historyAverage l F)) T I) :
    ∀ᵐ w ∂P, assembled a T l (F w, cellVector a T l φ (N.N w)) =
      timePack T (fun t => I t w) := by
  filter_upwards [hi.cadlag,grid_path ha hφ hb hp hT hi] with w hc hw
  exact Lp.ext (hw.trans (timePack_coe (cadlag_mem (u := fun r => I r w) hc T)).symm)

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.grid_path
#print axioms Manuscript.Mesh.grid_identity

