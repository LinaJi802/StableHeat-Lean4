import checks.HistoryError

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
variable [IsProbabilityMeasure P]

theorem uniform_history_error (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2)
    (μ : SPDE.State) (hT : 0 ≤ T) (hφ : Measurable φ) (hb : ∀ y, |φ y| ≤ c)
    (hε : 0 < ε) :
    ∀ᶠ l in atTop, ∀ d > 0, ∀ I J,
      IntegralOn R.toNoise (tested a φ (R.field d μ)) T I →
      IntegralOn R.toNoise (tested a φ (historyAverage l (sampleField R μ T d))) T J →
      Budget P (peak (I-J) T) ε := by
  have h₀ := zero_lt_one.trans ha.1
  have h := (tendsto_id (α := ℝ) (x := 𝓝 0) |>.rpow_const_nhds_zero
    (by positivity : 0 < 1/a)).const_mul (weakFactor a*c)
  rw [mul_zero] at h
  obtain ⟨δ,hδ,hδ'⟩ := (((show ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ from self_mem_nhdsWithin).and
    ((h.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).eventually
      (gt_mem_nhds hε)))).exists
  filter_upwards [uniform_displacement R ha μ hT hδ] with l hl d hd I J hi hj
  have hu := reading_sample R ha hd μ T
  have hp := past_sample R ha hd μ T
  have he : Budget P (fun w => ‖sampleField R μ T d w -
      delayed l (sampleField R μ T d w)‖) δ := by
    apply (hl _ hd).transfer
    filter_upwards with w
    simp only [displacement,dist_comm _ (sampleField R μ T d w),dist_eq_norm]
  exact (second_replacement ha hT hφ hb hu (reading_average hp hu.pos l) hi hj he).bigger hδ'.le

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.uniform_history_error

