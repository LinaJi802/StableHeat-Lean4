import checks.TwoReplacements
import StableHeat.Integrals.Estimate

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

open HalfLine (supNorm supNorm_bound)

theorem cutoff_paths (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (μ : SPDE.State) (hT : 0 ≤ T) (hφ : SPDE.Test φ) :
    ∃ I J : ℝ → Ω → ℝ, ∃ K : ℕ → ℝ → Ω → ℝ,
      IntegralOn R.toNoise (cutoff a d φ (R.field d μ)) T I ∧
      IntegralOn R.toNoise (tested a φ (R.field d μ)) T J ∧
      (∀ l, IntegralOn R.toNoise (tested a φ (historyAverage l (sampleField R μ T d)))
        T (K l)) ∧
      (∀ᵐ w ∂P, ∀ t ≥ 0, eval (R.path d μ t w) φ = eval μ φ +
        (1/2:ℝ) * (∫ r in Ioc (0:ℝ) t, eval (R.path d μ r w) (deriv (deriv φ))) + I t w) ∧
      Budget P (fun w => peak (I-J) T w ^ 2)
        (4*errorConstant a*(supNorm φ)^2*T*SPDE.mass μ*d^(2-a)) ∧
      ∀ l, Budget P (peak (J-K l) T)
        (errorTwo P a (supNorm φ) l (sampleField R μ T d)) := by
  obtain ⟨I,hc,he,hw⟩ := (R.regular ha hd μ).weak hφ
  have hi : IntegralOn R.toNoise (cutoff a d φ (R.field d μ)) T I :=
    ⟨hc,fun t ht => he t ht.1⟩
  have hu := reading_sample R ha hd μ T
  have hp := past_sample R ha hd μ T
  have hm := sampleField_meas R μ T d
  have hb := sample_mass R ha hd μ hT
  obtain ⟨J,hj⟩ := (two_processes R.toNoise ha hT hφ.meas (supNorm_bound hφ) hu hb).1
  choose K hk using delayed_process R.toNoise ha hT hφ.meas (supNorm_bound hφ) hp hm hu.pos hb.int
  exact ⟨I,J,K,hi,hj,hk,hw,sample_cutoff_bound R ha hd μ hT hφ.meas (supNorm_bound hφ) hi hj,
    fun l => history_error ha hT hφ.meas (supNorm_bound hφ) hu hp hm hb.int hj (hk l)⟩

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.cutoff_paths

