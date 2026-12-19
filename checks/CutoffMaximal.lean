import checks.EnergyBudget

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

omit m in
lemma peak_sub_comm (I J : ℝ → Ω → ℝ) (T w) : peak (I-J) T w = peak (J-I) T w := by
  simp only [peak,Pi.sub_apply]
  congr 2
  ext t
  exact abs_sub_comm _ _

variable [IsProbabilityMeasure P]

theorem first_replacement (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hT : 0 ≤ T) (hφ : Measurable φ) (hb : ∀ y, |φ y| ≤ c)
    (hu : Reading P ℱ u F) (he : Budget P (fun w => ‖F w‖) C)
    (hi : IntegralOn N (cutoff a d φ u) T I)
    (hj : IntegralOn N (tested a φ u) T J) :
    Budget P (fun w => peak (I-J) T w ^ 2)
      (4*errorConstant a*c^2*C*d^(2-a)) := by
  have hs : IntegralOn N (missing a d φ u) T (J-I) := integral_subtract hj hi (fun _ _ => rfl)
  have hh := bounded_square_maximal hs hT (missing_known _ _ hφ hu.pred)
    (missing_energy ha hd hφ hb hu he)
  rw [exact_error_constant] at hh
  rw [show 4*errorConstant a*c^2*C*d^(2-a) =
    4*(errorConstant a*d^(2-a)*c^2*C) by ring]
  exact hh.transfer (ae_of_all _ fun w => congrArg (· ^ 2) (peak_sub_comm J I T w))

theorem sample_cutoff_bound (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (μ : SPDE.State) (hT : 0 ≤ T) (hφ : Measurable φ) (hb : ∀ y, |φ y| ≤ c)
    (hi : IntegralOn R.toNoise (cutoff a d φ (R.field d μ)) T I)
    (hj : IntegralOn R.toNoise (tested a φ (R.field d μ)) T J) :
    Budget P (fun w => peak (I-J) T w ^ 2)
      (4*errorConstant a*c^2*T*SPDE.mass μ*d^(2-a)) := by
  rw [mul_assoc _ T (SPDE.mass μ)]
  exact first_replacement ha hd hT hφ hb (reading_sample R ha hd μ T)
    (sample_mass R ha hd μ hT) hi hj

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.peak_sub_comm
#print axioms Manuscript.Mesh.first_replacement
#print axioms Manuscript.Mesh.sample_cutoff_bound

