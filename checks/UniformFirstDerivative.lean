import checks.UniformDerivativeControl

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat
variable {a t T x y c B s h δ : ℝ} {f g : ℝ → ℝ} {n : ℕ}
open Mix
variable {L η d ε R : ℝ}
variable {C M : ℝ} {U V F₀ G₀ : SpaceTime}
open Shooting
variable {b l r : ℝ}

theorem slope_uniform_on (ha : a ∈ Ioo (1:ℝ) 2) (hR : 0 ≤ R) :
    TendstoUniformlyOn (fun b => deriv (StableHeat.F b)) (deriv (StableHeat.F a)) (𝓝 a)
      (Icc (-R) R) := by
  have h := joint_compact (A := slopeSource) (a := a)
    (isCompact_Icc (a := -R) (b := R)) (fun x _ => slope_joint ha x)
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  filter_upwards [h (ε/2) (half_pos hε),isOpen_Ioo.mem_nhds ha] with b he hb
  exact fun _ hx => (slopes_by_sources ha hb hR (half_pos hε) he hx).trans_lt (half_lt_self hε)

lemma bounded_uniform_joint {A : SpaceTime}
    (h : ∀ R ≥ 0, TendstoUniformlyOn A (A a) (𝓝 a) (Icc (-R) R))
    (hc : Continuous (A a)) (x : ℝ) : ContinuousAt (uncurry A) (a,x) := by
  let R := |x| + 1
  have hR : 0 ≤ R := by unfold R; positivity
  have hx : Icc (-R) R ∈ 𝓝 x := Icc_mem_nhds
    (by unfold R; linarith [neg_abs_le x]) (by unfold R; linarith [le_abs_self x])
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε hε
  have h₁ := Metric.tendstoUniformlyOn_iff.mp (h R hR) (ε/2) (half_pos hε)
  have h₂ := Metric.tendsto_nhds.mp (hc.tendsto x) (ε/2) (half_pos hε)
  filter_upwards [continuousAt_fst.eventually h₁,continuousAt_snd.eventually h₂,
    continuousAt_snd.eventually hx] with z hz ht hu
  have hv := hz z.2 hu
  rw [dist_comm] at hv
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add hv ht).trans_eq (add_halves ε))

lemma first_joint (ha : a ∈ Ioo (1:ℝ) 2) (x : ℝ) :
    ContinuousAt (uncurry (fun b => deriv (StableHeat.F b))) (a,x) := by
  refine bounded_uniform_joint (fun _ hR => slope_uniform_on ha hR) ?_ x
  rw [F_eq ha]
  let P := canonical a ha
  rw [show deriv P.F = P.D from funext fun t => (P.dF t).deriv]
  exact continuous_iff_continuousAt.mpr fun t => (P.ode t).continuousAt

end Details

end Manuscript

#print axioms Manuscript.Details.slope_uniform_on
#print axioms Manuscript.Details.bounded_uniform_joint
#print axioms Manuscript.Details.first_joint

