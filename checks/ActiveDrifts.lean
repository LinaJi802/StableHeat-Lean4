import checks.LogViaCovariance
import checks.WindowSlice

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! The pointwise drift and cost inequalities in the dynamic setting. -/
variable {Ω : Type*} {X Y : Path Ω} {u u' : Density Ω}
  {b₀ : (ℝ × ℝ) × Ω} {Z : (ℝ × ℝ) × Ω → ℝ → ℝ}
local notation "S₀" => record X Y u u' a z h Z b₀

local notation "τ₀" => ell h / 2
local notation "τ₁" => LogSample.stop (S₀) (ell h)

variable {B K : ℝ}
local notation "Y₀" => yValue Y a h d b₀
local notation "L₀" => lValue X Y a h C b₀
local notation "J₀" => jValue X Y u u' a h b₀
local notation "Y₁" => ySpeed X Y u u' a h d b₀
local notation "L₁" => lSpeed X Y u u' a h C b₀

lemma Live.active (L : Live X Y u u' a z h b₀) (hw : Wide a h)
    (hs : scale a h ≤ h) (hz : z ∈ Ioc 0 (exp (-(nSteps h:ℝ))))
    (ht : Tests a d c B C K) (hg : (S₀).Good (ell h) (bracketConstant a)) :
    ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) τ₁),
      Y₁ t ≤ B - c*Y₀ t ∧
      L₁ t ≤ (K+ratioConstant a)*(1+J₀ t) - 1/4*L₀ t ∧
      J₀ t ∈ Icc 0 ((S₀).cost t) := by
  obtain ⟨δ,hδ,hd⟩ := L.separated_test (Z := Z) hw hz.1
  rw [ae_restrict_iff' measurableSet_Ioc]
  have hq : ∀ᵐ t : ℝ ∂volume, t ≠ (S₀).E := by rw [ae_iff]; simp
  filter_upwards [L.observations hw ht.spatial.positive.le d,hq] with t ho hne hv
  have he : t ∈ Icc 0 (spanTime h b₀.1.1) := ⟨hv.1.le,hv.2.trans hg.horizon.2⟩
  have hr := L.remaining_pos hw he
  have hD := hδ.trans_le (hd t he).1
  have hm : t ∈ Ico 0 (S₀).E :=
    ⟨hv.1.le,lt_of_le_of_ne (hv.2.trans hg.law.gstops.1.2) hne⟩
  have hu : testGap X Y a h b₀ t ≤ 1 :=
    (L.small (Z := Z) hw hs hz.2 hm).trans (by linarith [hw.step.2])
  obtain ⟨S,hS,hy,hL⟩ := ho he
  rw [hy,hL]
  have hb := coefficient_range h t
  refine ⟨ht.decay S hr hb.2 hS hD,(ht.spatial.log_by_covariance S hw.alpha hb hr hS hD hu).2,?_⟩
  have hV := infinite_data hw.alpha hr b₀.1.2
  have hU : 0 ≤ U a (remaining h b₀ t) (infiniteTest a (remaining h b₀ t) b₀.1.2)
      (u' (oldTime h b₀ t) b₀.2) := mul_nonneg hr.le
    (S.low.pair_nn (power_data hV (zero_le_one.trans hw.alpha.1.le)).nn)
  exact ⟨J_nn S hw.alpha hV hD hr.le,le_add_of_nonneg_left hU⟩

lemma Live.initial (L : Live X Y u u' a z h b₀) (hw : Wide a h)
    (hd : Roof a D) (h₀ : Y 0 b₀.2 = η) (hy : eval η (window (1/32) 1 0) ≤ R)
    (hc : 0 ≤ d) : Y₀ 0 ≤ initialRoof a d D * R := by
  have he : oldTime h b₀ 0 = 0 := by simp [oldTime,age]
  rw [yValue,remaining,he,h₀,sub_zero]
  exact initial_y hw.alpha hd hc hy
    ⟨by linarith [hw.step.1,L.inRect.1.1],by linarith [hw.step.2,L.inRect.1.2]⟩ L.inRect.2

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Live.active
#print axioms StableHeat.Growth.Sampling.Live.initial

