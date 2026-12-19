import checks.WeightedPayments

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

lemma window_finite (ha : a ∈ Ioo (1:ℝ) 2) (n) : nu a (markWindow n) < ∞ := by
  have h := Cut.tail_int ha (half_pos (step_pos n))
  have he := ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ fun _ => zero_le_one)
  rw [ENNReal.ofReal_one,setLIntegral_one] at he
  refine lt_of_le_of_lt (measure_mono ?_) (he.symm.trans_lt ENNReal.ofReal_lt_top)
  exact fun _ hx => (half_lt_self (step_pos n)).trans_le hx.1

def cellBox (l : ℕ) (j : ℤ × ℤ) (n : ℕ) :=
  row (step l) j.1 ×ˢ (row (step l) j.2 ×ˢ markWindow n)

lemma cellBox_finite (ha : a ∈ Ioo (1:ℝ) 2) (l j n) :
    StableHeat.intensity a (cellBox l j n) < ∞ := by
  rw [StableHeat.intensity,cellBox,Measure.prod_prod,Measure.prod_prod,row_volume]
  have ht : (volume.restrict (Ioi (0:ℝ))) (row (step l) j.1) < ∞ :=
    lt_of_le_of_lt (Measure.restrict_le_self _) ((row_volume _ _).trans_lt ENNReal.ofReal_lt_top)
  exact ENNReal.mul_lt_top ht (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (window_finite ha n))

def spatialCell (l : ℕ) (j : ℤ × ℤ) (φ : ℝ → ℝ) (z : ℝ × ℝ) :=
  (cell (step l) j).indicator (fun y => φ y.2) z

def oneCell (l : ℕ) (j : ℤ × ℤ) (φ : ℝ → ℝ) (p : StableHeat.Mark) :=
  spatialCell l j φ (p.1,p.2.1) * p.2.2

def cellSegment (l : ℕ) (j : ℤ × ℤ) (φ : ℝ → ℝ) (t : ℝ) (p : StableHeat.Mark) :=
  if p.1 ∈ Ioc 0 t then oneCell l j φ p else 0

lemma cellSegment_meas (hφ : Measurable φ) (l j t) :
    Measurable (cellSegment l j φ t) := by
  have hm : Measurable (spatialCell l j φ) :=
    (hφ.comp measurable_snd).indicator (cell_meas _ _)
  exact Measurable.ite (measurable_fst measurableSet_Ioc)
    ((hm.comp (measurable_fst.prodMk measurable_snd.fst)).mul measurable_snd.snd)
    measurable_const

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.window_finite
#print axioms Manuscript.Mesh.cellBox_finite
#print axioms Manuscript.Mesh.cellSegment_meas

