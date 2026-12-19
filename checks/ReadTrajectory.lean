import checks.RightGrid

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open Poisson
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s r t T x y v B C L : ℝ} {N : Noise a P ℱ} {f : StableHeat.Mark → ℝ}
  {F G H : Poisson.Field Ω} {X U V W Y Z : Ω → ℝ} {A D : Set Ω} {b : Prop}
  {I : ℝ → Ω → ℝ}
open Counting
variable {p : StableHeat.Mark} {k : ℕ → ℕ} {n : ℕ} {c d : ℝ}
  {E : ℕ → ℝ} {φ : ℝ → ℝ} {j : ℤ × ℤ} {l : ℕ}
variable {u v : ℝ → ℝ} {Z : ℝ → Ω → ℝ} {W : Ω → ℝ → ℝ} {q : ℤ}

def recoverTime (T : ℝ) (W : ℝ → Ω → ℝ) (w : Ω) (t : ℝ) :=
  liminf (fun n => W (rightGrid T n t) w) atTop


lemma recoverTime_meas {R : ℝ → Ω → ℝ} (hm : ∀ s, Measurable (R s)) (T) :
    Measurable (uncurry (recoverTime T R)) := by
  change Measurable (fun z : Ω × ℝ => liminf (fun n => R (rightGrid T n z.2) z.1) atTop)
  refine Measurable.liminf (f := fun n (z : Ω × ℝ) => R (rightGrid T n z.2) z.1) (fun n => ?_)
  have h : Measurable (fun z : ℤ × Ω => R (rightBin T n z.1) z.2) :=
    measurable_from_prod_countable_right (f := fun z : ℤ × Ω => R (rightBin T n z.1) z.2) fun q => hm (rightBin T n q)
  have hk : Measurable (fun z : Ω × ℝ => ⌈z.2 / step n⌉) := by fun_prop
  exact Measurable.comp (g := fun z : ℤ × Ω => R (rightBin T n z.1) z.2)
    (f := fun z : Ω × ℝ => (⌈z.2 / step n⌉, z.1)) h (hk.prodMk measurable_fst)

def cellTrajectory (a T : ℝ) (l : ℕ) (j : ℤ × ℤ) (φ : ℝ → ℝ) :=
  recoverTime T (readCell a l j φ)

lemma cellTrajectory_meas (a T l j) (hφ : Measurable φ) :
    Measurable (uncurry (cellTrajectory a T l j φ)) :=
  recoverTime_meas (readCell_meas a l j hφ) T

lemma on_rightGrid {P : Measure Ω} {D : Ω → ℝ → Prop}
    (hT : 0 ≤ T) (h : ∀ t ∈ Icc (0:ℝ) T, ∀ᵐ w ∂P, D w t) :
    ∀ᵐ w ∂P, ∀ t n, D w (rightGrid T n t) := by
  filter_upwards [ae_all_iff.mpr (fun n => ae_all_iff.mpr
    (fun q => h _ (rightBin_mem hT n q)))] with w hw t n
  exact hw n _

theorem cell_trajectory [IsProbabilityMeasure P] (ha : a ∈ Ioo (1:ℝ) 2)
    (hφ : Measurable φ) (hb : ∀ y, |φ y| ≤ c) (hj : j ∈ cells T l)
    (hT : 0 ≤ T) (hi : IntegralOn N (fun _ => oneCell l j φ) T I) :
    ∀ᵐ w ∂P, ∀ t ∈ Ioc (0:ℝ) T, cellTrajectory a T l j φ (N.N w) t = I t w := by
  have he := on_rightGrid (P := P) (D := fun w t => I t w = readCell a l j φ t (N.N w))
    hT (fun _ ht => cell_read ha hφ hb hj ht hi)
  filter_upwards [hi.cadlag,he] with w hc hw t ht
  exact ((rightGrid_cadlag (u := fun r => I r w) hc ht).congr'
    (Eventually.of_forall (hw t))).liminf_eq

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.recoverTime_meas
#print axioms Manuscript.Mesh.cellTrajectory_meas
#print axioms Manuscript.Mesh.on_rightGrid
#print axioms Manuscript.Mesh.cell_trajectory

