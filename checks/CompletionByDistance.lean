import checks.QuadraticModular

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

lemma geometric_approximation {E : Type*} [MetricSpace E] {z : E} {W : ℕ → E}
    (h : ∀ n, dist z (W n)^2 < step n) : Tendsto W atTop (𝓝 z) := by
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  filter_upwards [step_limit.eventually (gt_mem_nhds (sq_pos_of_pos hδ))] with n hn
  rw [dist_comm]
  exact (sq_lt_sq₀ dist_nonneg hδ.le).mp ((h n).trans hn)

lemma complete_image {E E' : Type*} [NormedAddCommGroup E] [NormedAddCommGroup E']
    [CompleteSpace E'] {z : E} {W : ℕ → E} {Y : ℕ → E'}
    (h : ∀ n, dist z (W n)^2 < step n) (hn : ∀ n, ‖Y n‖ = ‖W n‖)
    (he : ∀ n k, dist (Y n) (Y k) = dist (W n) (W k)) :
    ∃ y, Tendsto Y atTop (𝓝 y) ∧ ‖y‖ = ‖z‖ := by
  have hw := geometric_approximation h
  have hc : CauchySeq Y := by
    have hk := hw.cauchySeq
    rw [cauchySeq_iff_tendsto_dist_atTop_0] at hk ⊢
    simpa only [he] using hk
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨y,hy,tendsto_nhds_unique (hy.norm.congr' (Eventually.of_forall hn)) hw.norm⟩

variable {D₀ : ℕ → Poisson.Field Ω}
lemma charge_subsequence (hs : ∀ᵐ w ∂P, Tendsto (fun n => Joint.charge a (D₀ n) F w)
      atTop (𝓝 0))
    (k : ℕ → ℕ) (hk : StrictMono k) :
    ∀ᵐ w ∂P, Tendsto (fun n => Joint.charge a (D₀ (k n)) F w) atTop (𝓝 0) :=
  hs.mono fun _ hw => hw.comp hk.tendsto_atTop

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.geometric_approximation
#print axioms Manuscript.Mesh.complete_image
#print axioms Manuscript.Mesh.charge_subsequence

