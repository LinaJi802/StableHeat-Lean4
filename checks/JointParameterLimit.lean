import checks.UniformProfileSlopes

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

lemma uniform_joint {A : ℝ → ℝ → ℝ} (h : TendstoUniformly A (A a) (𝓝 a))
    (hc : Continuous (A a)) (x : ℝ) : ContinuousAt (uncurry A) (a,x) := by
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε hε
  have h₁ := Metric.tendstoUniformly_iff.mp h (ε/2) (half_pos hε)
  have h₂ := Metric.tendsto_nhds.mp (hc.tendsto x) (ε/2) (half_pos hε)
  filter_upwards [continuousAt_fst.eventually h₁,continuousAt_snd.eventually h₂] with z hz hx
  have hv := hz z.2
  rw [dist_comm] at hv
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add hv hx).trans_eq (add_halves ε))

lemma joint_compact {A : ℝ → ℝ → ℝ} {S : Set ℝ} (hS : IsCompact S)
    (h : ∀ x ∈ S, ContinuousAt (uncurry A) (a,x)) :
    TendstoUniformlyOn A (A a) (𝓝 a) S := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  refine hS.eventually_forall_of_forall_eventually fun x hx => ?_
  have hc : ContinuousAt (fun z : ℝ × ℝ => A a z.2) (a,x) :=
    (h x hx).comp_of_eq (continuousAt_const.prodMk continuousAt_snd) rfl
  have hl : ContinuousAt (fun z : ℝ × ℝ => dist (A a z.2) (A z.1 z.2)) (a,x) :=
    hc.dist (h x hx)
  exact hl.eventually (gt_mem_nhds (by simpa using hε))

theorem actual_W_uniform (ha : a ∈ Ioo (1:ℝ) 2) :
    TendstoUniformly StableHeat.W (StableHeat.W a) (𝓝 a) := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [potential_uniform ha hε,isOpen_Ioo.mem_nhds ha] with b h hb
  intro x
  rw [dist_comm,Real.dist_eq,physical_potential ha,physical_potential hb]
  exact h _ (abs_nonneg x)

theorem actual_W_joint (ha : a ∈ Ioo (1:ℝ) 2) (x : ℝ) :
    ContinuousAt (uncurry StableHeat.W) (a,x) := by
  refine uniform_joint (actual_W_uniform ha) ?_ x
  rw [W_eq ha]
  exact (canonical a ha).continuous_W

theorem actual_F_joint (ha : a ∈ Ioo (1:ℝ) 2) (x : ℝ) :
    ContinuousAt (uncurry StableHeat.F) (a,x) := by
  have hp : 0 < StableHeat.W a x := by rw [W_eq ha]; exact (canonical a ha).W_pos _
  have ha' := zero_lt_one.trans ha.1
  have hh := ((actual_W_joint ha x).div continuousAt_fst ha'.ne').rpow
    ((p_cont ha).comp continuousAt_fst) (.inl (div_pos hp ha').ne')
  refine hh.congr ?_
  filter_upwards [continuousAt_fst.eventually (isOpen_Ioo.mem_nhds ha)] with z hz
  exact (power_recovery hz _).symm

end Details

end Manuscript

#print axioms Manuscript.Details.uniform_joint
#print axioms Manuscript.Details.joint_compact
#print axioms Manuscript.Details.actual_W_uniform
#print axioms Manuscript.Details.actual_W_joint
#print axioms Manuscript.Details.actual_F_joint

