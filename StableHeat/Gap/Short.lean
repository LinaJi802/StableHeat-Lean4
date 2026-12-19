import StableHeat.Gap.Approach

/-! Dominated short-time limits for the free step and the potential contribution. -/
noncomputable section
namespace StableHeat.Gap
open Set Filter Topology Real MeasureTheory Shooting Form
variable {a l b c d s t x y z h q r ε k B D C R : ℝ} {f v g w V : ℝ → ℝ}
open Heat Mix
variable {T L : ℝ} {u U F : SpaceTime}


def state (u : SpaceTime) (r : ℝ) := renorm r (u r)
def step (u : SpaceTime) (r t : ℝ) := renorm t (P (t-r) (u r))
def changeRate (u : SpaceTime) (r t x : ℝ) := (state u t x - step u r t x)/(t-r)
def sourceRate (a r : ℝ) (f : ℝ → ℝ) (x : ℝ) := -(StableHeat.W a x * f x) / r

lemma K_limit {ι : Type} {L : Filter ι} {τ : ι → ℝ}
    (hr : 0 < r) (ht : Tendsto τ L (𝓝 r)) (x : ℝ) :
    Tendsto (fun i => K (τ i) (√(τ i)*x)) L (𝓝 (K r (√r*x))) := by
  unfold K
  exact (tendsto_const_nhds.div ht.sqrt (sqrt_pos_of_pos hr).ne').mul
    (((((ht.sqrt.mul_const x).pow 2).neg).div (ht.const_mul 2) (by positivity)).rexp)

lemma nearby (hr : r ∈ Ioo s T) (hp : 0 < r) :
    ∀ᶠ t in 𝓝[>] r, t ∈ Icc s T ∧ r < t ∧ t ≤ 2*r := by
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (Icc_mem_nhds hr.1 hr.2),eventually_nhdsWithin_of_eventually_nhds
    (ge_mem_nhds (show r < 2*r by linarith))] with t h₁ h₂ h₃
  exact ⟨h₂,h₁,h₃⟩

lemma step_bd (hs : 0 < s) (hl : 0 ≤ l) (hC : 0 ≤ C)
    (hf : BB f) (h : ∀ x, |f x| ≤ C * wide l s x)
    (hst : s ≤ t) (ht : t ≤ 2*s) (x : ℝ) :
    |P (t-s) f x| ≤ (C*(2^l*√(3/2))) * wide l t x := by
  refine (abs_P _ _ _).trans ((P_mono hf.norm ((wide_bb _ hs).scale C) h _ _).trans ?_)
  rw [P_scale,mul_assoc C]
  exact mul_le_mul_of_nonneg_left (heat_wide hl hs hst ht _) hC

namespace Family
variable {Q : Frame a} (H : Family Q s T u D)
include H

lemma state_limit {ι : Type} {L : Filter ι} [L.IsCountablyGenerated] {τ : ι → ℝ}
    (hr : r ∈ Ioc s T) (ht : Tendsto τ L (𝓝 r)) (h' : ∀ᶠ i in L, τ i ∈ Icc s T) :
    Approach L (fun i => state u (τ i)) (state u r) := by
  have hp := H.hs.trans hr.1
  refine ⟨?_,⟨_,envelope_mem.const_mul (D*s^(-Lambda a)),?_⟩,?_⟩
  · filter_upwards [h'] with i hi
    exact (renorm_meas (H.meas hi) _).aestronglyMeasurable
  · filter_upwards [h'] with i hi
    exact H.majorant hi
  intro x
  exact (H.cont hr ht h' (ht.sqrt.mul_const x)).div (K_limit hp ht _) (K_pos hp _).ne'

lemma free_limit (hr : r ∈ Ioo s T) :
    Approach (𝓝[>] r) (step u r) (state u r) := by
  have hp := H.hs.trans hr.1
  have he := Ioo_subset_Icc_self hr
  have hm := H.sol.seg.bb r he
  have ha : Tendsto (fun t : ℝ => t) (𝓝[>] r) (𝓝 r) := nhdsWithin_le_nhds
  refine ⟨.of_forall (fun _ => (renorm_meas (P_meas hm.meas _) _).aestronglyMeasurable),
    ⟨_,envelope_mem.const_mul (D*(2^Lambda a*√(3/2))*r^(-Lambda a)),?_⟩,?_⟩
  · filter_upwards [nearby hr hp] with t ht x
    have hb := step_bd hp Q.lam.le H.hd hm (H.bd r he) ht.2.1.le ht.2.2
    refine (renorm_bound (hp.trans ht.2.1) hb x).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_nonpos hp ht.2.1.le (neg_nonpos.mpr Q.lam.le))
      (mul_nonneg H.hd (by positivity))) (envelope_nn _)
  intro x
  have hi : Tendsto (fun t => P (t-r) (u r) (√t*x)) (𝓝[>] r) (𝓝 (u r (√r*x))) := by
    obtain ⟨B,hB⟩ := hm.bound
    conv_rhs => rw [show u r (√r*x) = ∫ _ : ℝ, u r (√r*x) ∂m by simp]
    refine tendsto_integral_filter_of_dominated_convergence (μ := m)
      (F := fun t y => u r (√t*x+√(t-r)*y)) (fun _ => B)
      (.of_forall fun t => (hm.integral _ _).aestronglyMeasurable)
      (.of_forall fun t => .of_forall fun y => by rw [Real.norm_eq_abs]; exact hB _)
      (integrable_const _) ?_
    filter_upwards with y
    apply H.cont ⟨hr.1,hr.2.le⟩ tendsto_const_nhds (.of_forall fun _ => he)
    simpa only [sub_self,Real.sqrt_zero,zero_mul,add_zero] using
      (ha.sqrt.mul_const x).add ((ha.sub_const r).sqrt.mul_const y)
  exact hi.div (K_limit hp ha _) (K_pos hp _).ne'

end Family

end StableHeat.Gap

