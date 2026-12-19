import checks.LogViaCovariance
import checks.RetainedMean

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! The drift used for the last discount is the drift of Π, before
taking logs. Here it is evaluated on the actual ordered pair. -/

def piSpeed {Ω : Type*} (X Y : Path Ω) (u u' : Density Ω) (a h C : ℝ)
    (w : (ℝ × ℝ) × Ω) (t : ℝ) :=
  let s := oldTime h w t
  piDrift a (coefficient h t) (testGap X Y a h w t) (remaining h w t)
    w.1.2 (u s w.2) (u' s w.2) (spatial a C)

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

variable {ρ σ M q : ℝ}
local notation "H₂" => laplaceValue Y a b δ h b₀
local notation "H₃" => laplaceSpeed X Y u u' a b δ h b₀
local notation "Q₂" => observed X Y u u' a z h d C b δ Z
local notation "L₂" => period δ b
local notation "P₃" => piSpeed X Y u u' a h C
local notation "U₃" => amount X a h δ b₀
local notation "V₃" => amount Y a h δ b₀
local notation "M₃" => piValue X Y a h (spatial a C) b₀
local notation "E₃" => Windows.kept Q₂ a b L₂ M b₀

theorem Live.slows (L : Live X Y u u' a z h b₀) (hw : Wide a h)
    (hs : scale a h ≤ h) (hz : z ∈ Ioc 0 (exp (-(nSteps h:ℝ))))
    (ht : Tests a d c B C K) (hg : (S₀).Good (ell h) (bracketConstant a)) :
    (Q₂).slows P₃ (ell h) (K+ratioConstant a) b₀ := by
  obtain ⟨ε,hε,hd⟩ := L.separated_test (Z := Z) hw hz.1
  have hq : ∀ᵐ t : ℝ ∂volume, t ≠ (S₀).E := by rw [ae_iff]; simp
  rw [Windows.slows,ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [L.observations hw ht.spatial.positive.le d,hq] with t ho hne hv
  change t ∈ Ioc τ₀ τ₁ at hv
  have he : t ∈ Icc 0 (spanTime h b₀.1.1) :=
    ⟨by linarith [hv.1,hw.lower],hv.2.trans hg.horizon.2⟩
  have hD := hε.trans_le (hd t he).1
  have hm : t ∈ Ico 0 (S₀).E :=
    ⟨he.1,lt_of_le_of_ne (hv.2.trans hg.law.gstops.1.2) hne⟩
  have hu : testGap X Y a h b₀ t ≤ 1 :=
    (L.small (Z := Z) hw hs hz.2 hm).trans (by linarith [hw.step.2])
  obtain ⟨S,hS,_,hL⟩ := ho he
  obtain ⟨h₁,_,h₂⟩ := ht.spatial.covariance_damping S hw.alpha (coefficient_range h t)
    (L.remaining_pos hw he) hS hD hu
  change P₃ b₀ t ≤ (K+ratioConstant a)*(1+J₀ t)*exp (L₀ t)
  rw [hL,exp_log (zero_lt_one.trans_le h₁)]
  exact h₂

open Classical in
lemma Live.event_eq (L : Live X Y u u' a z h b₀) (hw : Wide a h) (hz : 0 < z)
    (hc : Confining a C K) (hb : 0 < b) (hu : q ∈ Icc 0 (spanTime h b₀.1.1)) :
    E₃ q =
      if gate L₂ τ₁ M Y₀ L₀ q ∧ q < τ₁ ∧ 0 < chi (price a b) (q-L₂) J₀ q ∧
        M₃ q ≤ b ∧ V₃ q ≤ 2*log b/b then 1 else 0 := by
  exact retained_eq hb (zero_lt_one.trans_le (L.pi_one hw hz hc hu)) rfl rfl

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Live.slows
#print axioms StableHeat.Growth.Sampling.Live.event_eq


