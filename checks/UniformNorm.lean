import checks.ExcessLayer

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
variable [IsProbabilityMeasure P]

theorem norm_excess (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2)
    (μ : SPDE.State) (hT : 0 ≤ T) (hε : 0 < ε) :
    ∃ c > 0, ∀ d > 0, Budget P
      (fun w => max (‖sampleField R μ T d w‖ - c) 0) ε := by
  have hl : Tendsto (fun c : ℝ => costFactor a T μ * c^(1-a) / (a-1)) atTop (𝓝 0) := by
    have hh := ((tendsto_rpow_neg_atTop (sub_pos.mpr ha.1)).const_mul
      (costFactor a T μ)).div_const (a-1)
    simpa only [mul_zero,zero_div,neg_sub] using! hh
  obtain ⟨c,hc,ht,he⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((eventually_gt_atTop (2 * mass μ * (T+1))).and (hl.eventually (ge_mem_nhds hε)))).exists
  exact ⟨c,hc,fun d hd => (excess_layer (sampleField_meas R μ T d).norm ha.1 hc
    (costFactor_nn a hT μ) (fun _ hv => sample_tail R ha hd μ hT (ht.trans hv))).bigger he⟩

theorem sample_ui (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2)
    (μ : SPDE.State) (hT : 0 ≤ T) {b : ℕ → ℝ} (hb : ∀ n, 0 < b n) :
    Loeb.UI P (fun n w => ‖sampleField R μ T (b n) w‖) := by
  refine ⟨fun n => (sampleField_meas R μ T _).norm,fun ε hε => ?_⟩
  obtain ⟨c,hc,he⟩ := norm_excess R ha μ hT hε
  exact ⟨c,hc.le,fun n => by simpa only [abs_norm] using he _ (hb n)⟩

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.norm_excess
#print axioms Manuscript.Mesh.sample_ui

