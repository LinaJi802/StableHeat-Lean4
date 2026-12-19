import checks.UnweightedVariance
import StableHeat.Jump.Averages
import StableHeat.Transform.Normalization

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
variable [IsProbabilityMeasure P]

variable {E : Set Ω} {g₀ : ℝ → ℝ} {w₀ : Ω} {b₀ : ℝ}

lemma strict_seed (a d : ℝ) (hμ : μ ≠ 0) (ht : 0 < t) (x : ℝ) :
    0 < Cut.seed a d μ t x := by
  have hh : 0 < M t x μ := by
    unfold M SPDE.eval
    apply (integral_pos_iff_support_of_nonneg (heatTest_data ht x).nn
      (heatTest_data ht x).toBB.integrable).mpr
    rw [show support (heatTest t x) = univ from
      eq_univ_of_forall (fun y => (Jump.heat_pos ht x y).ne'),
      ← FiniteMeasure.ennreal_mass]
    apply pos_of_ne_zero
    rw [Ne,ENNReal.coe_eq_zero,FiniteMeasure.mass_zero_iff]
    exact hμ
  rw [Cut.seed, ite_eq_left ht, Cut.survival, Cut.heat]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (exp_pos _)).ne' (ENNReal.ofReal_pos.mpr hh).ne'

lemma positive_flow (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hμ : μ ≠ 0) :
    ∀ᵐ w ∂P, ∀ t > 0, ∀ x, 0 < R.field d μ t w x := by
  filter_upwards [R.config_law.quasiMeasurePreserving.ae (Cut.good ha hd μ)]
    with w hw t ht x
  change 0 < (Cut.limit a d μ (R.config w) t x).toReal
  refine ENNReal.toReal_pos ?_ (hw.finite_limit (zero_lt_one.trans ha.1) hd.le _ _)
  apply ne_of_gt
  refine (strict_seed a d hμ ht x).trans_le (le_trans ?_
    (le_iSup (fun n => Cut.iterate a d μ n (R.config w) t x) 1))
  rw [Cut.iterate,Cut.action]
  exact self_le_add_right _ _

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.strict_seed
#print axioms Manuscript.Mesh.positive_flow

