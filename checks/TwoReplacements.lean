import checks.PeakBounds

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

def errorOne (a d c T : ℝ) (μ : SPDE.State) :=
  √(4*errorConstant a*c^2*T*SPDE.mass μ*d^(2-a))

def errorTwo (P : Measure Ω) (a c : ℝ) (l : ℕ) (F : Ω → Lone T) :=
  weakFactor a*c*(∫ w, ‖F w-delayed l (F w)‖ ∂P)^(1/a)

theorem two_replacements (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (μ : SPDE.State) (hT : 0 ≤ T) (hφ : Measurable φ) (hb : ∀ y, |φ y| ≤ c)
    (hi : IntegralOn R.toNoise (cutoff a d φ (R.field d μ)) T I)
    (hj : IntegralOn R.toNoise (tested a φ (R.field d μ)) T J)
    (hk : IntegralOn R.toNoise (tested a φ (historyAverage l (sampleField R μ T d))) T K) :
    Budget P (peak (I-J) T) (errorOne a d c T μ) ∧
    Budget P (peak (J-K) T) (errorTwo P a c l (sampleField R μ T d)) ∧
    Budget P (peak (I-K) T) (errorOne a d c T μ + errorTwo P a c l (sampleField R μ T d)) := by
  have h₁ := root_budget (peak_meas_sub hi hj hT) (peak_nonneg _ _)
    (sample_cutoff_bound R ha hd μ hT hφ hb hi hj)
  have h₂ := history_error ha hT hφ hb (reading_sample R ha hd μ T)
    (past_sample R ha hd μ T) (sampleField_meas _ _ _ _) (sample_mass R ha hd μ hT).int hj hk
  refine ⟨h₁,h₂,(h₁.add h₂).mono (peak_meas_sub hi hk hT) (ae_of_all _ (peak_nonneg _ _)) ?_⟩
  filter_upwards [hi.cadlag,hj.cadlag,hk.cadlag] with w hx hy hz
  exact peak_triangle hx hy hz hT

lemma errorOne_limit (ha : a < 2) (c T μ) :
    Tendsto (fun d => errorOne a d c T μ) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hh := (((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).rpow_const_nhds_zero
    (sub_pos.mpr ha)).const_mul (4*errorConstant a*c^2*T*SPDE.mass μ)).sqrt
  rw [mul_zero,sqrt_zero] at hh
  exact hh

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.two_replacements
#print axioms Manuscript.Mesh.errorOne_limit

