import checks.JointTest

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}

variable {b δ h x : ℝ} {f : ℝ → ℝ}

lemma reverse_transit (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f) (hc : Continuous f) (T) :
    Transit T (revFlow a T f) (react a (revFlow a T f)) := by
  have hm : Measurable (Function.uncurry (revFlow a T f)) :=
    (hf.mild ha).meas.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd)
  refine ⟨hm,hm.pow_const a,⟨_,_,Growth.flow ha hf hc,fun _ _ => ⟨rfl,rfl⟩⟩,?_⟩
  intro s _ l hl U μ hu
  have hv : Tendsto (fun r => T-r) l (𝓝 (T-s)) :=
    tendsto_id.mono_left (hl.trans nhdsWithin_le_nhds) |>.const_sub _
  obtain ⟨B,hB⟩ := hf.bound
  exact (joint_test (Cut.Laplace.joint ha hf hc) (hf.estimate ha hB) hu hv).neg.rexp

def stream (a t T x b δ : ℝ) := revFlow a T (zoom a (t-T) x (plusTest a b δ))

theorem stream_transit (ha : a ∈ Ioo (1:ℝ) 2) (hb : 0 ≤ b) (hd : 0 < δ) (ht : T < t) (x) :
    Transit T (stream a t T x b δ) (react a (stream a t T x b δ)) := by
  have hF := (spectral.1 a ha).smooth.continuous
  refine reverse_transit ha (zoom_data (plus_data ha hb hd) (sub_pos.mpr ht) a x) ?_ T
  unfold zoom coord plusTest broad
  fun_prop

lemma stream_at (ha : a ∈ Ioo (1:ℝ) 2) (hk : 0 < h) (ht : 0 ≤ t)
    (hb : 0 ≤ b) (hd : 0 < δ) (hv : v ≤ u) (x) :
    stream a (t+h) (age h t u) x b δ (age h t v) =
      moving a b δ (u-v) (t+h-age h t v) x := by
  have h₀ := clock_gap hk ht u
  have h₁ := clock_gap hk ht v
  have he : log ((t+h-age h t v)/(t+h-age h t u)) = u-v := by
    have hu := inverse_age hk ht u
    have hv := inverse_age hk ht v
    have hp : 0 < t+h := by positivity
    rw [readTime,log_div hp.ne' h₀.ne'] at hu
    rw [readTime,log_div hp.ne' h₁.ne'] at hv
    rw [log_div h₁.ne' h₀.ne']
    linarith
  rw [← he,mobile_solution ha hb hd (sub_pos.mp h₀) ((age_monotone hk ht).monotone hv)]
  rfl

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.reverse_transit
#print axioms StableHeat.Growth.Sampling.Quadratic.stream_transit
#print axioms StableHeat.Growth.Sampling.Quadratic.stream_at

