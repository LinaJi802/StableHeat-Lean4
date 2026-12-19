import checks.ObservedIntegral

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Pointwise verification of all the assumptions of WindowControl
for the ordered solutions under the sampling law. -/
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


theorem Live.window (L : Live X Y u u' a z h b₀) (hw : Wide a h)
    (hs : scale a h ≤ h) (hz : z ∈ Ioc 0 (exp (-(nSteps h:ℝ))))
    (ht : Tests a d c B C K) (hg : (S₀).Good (ell h) (bracketConstant a))
    (hm : PathMeas Y₀ L₀ J₀ τ₁) :
    WindowControl (ell h) τ₁ c B (K+ratioConstant a) Y₀ L₀ J₀ Y₁ L₁ := by
  have hc := L.active hw hs hz ht hg
  have ht' := hg.horizon
  have ht₁ : τ₁ ≤ 2*ell h := by linarith only [ht'.2,hg.domain.2,hg.large]
  have hl : Ioc τ₀ τ₁ ⊆ Ioc 0 τ₁ := Ioc_subset_Ioc_left (by linarith [hg.large])
  have hν : (volume : Measure ℝ).restrict (Ioc τ₀ τ₁) ≤ volume.restrict (Ioc 0 τ₁) :=
    Measure.restrict_mono hl le_rfl
  have hv := hc.filter_mono (ae_mono hν)
  have hb : IntegrableOn (S₀).cost (Ioc τ₀ τ₁) :=
    hg.law.regular.mono_set (Ioc_subset_Ioc_right hg.law.gstops.1.2)
  have hj : ∀ᵐ v ∂volume.restrict (Ioc τ₀ τ₁), J₀ v ∈ Icc 0 ((S₀).cost v) :=
    hv.mono fun _ h => h.2.2
  obtain ⟨hi,he⟩ := partial_cost le_rfl (hm.cost.mono_measure hν) hb hj
  have ht₂ : max τ₀ τ₁ ≤ spanTime h b₀.1.1 :=
    max_le (hw.half_span L.inRect.1).2 ht'.2
  refine ⟨by linarith [hg.large],⟨ht'.1,ht₁⟩,ht.damping,ht.cost,(ht.logCost hw.alpha).le,
    hm.old,fun _ h => L.y_nn hw ht.guard.le (Icc_subset_Icc_right ht'.2 h),
    hc.mono fun _ h => h.1,hm.log.mono_measure hν,
    fun v h => log_nonneg (L.pi_one hw hz.1 ht.spatial (Icc_subset_Icc_right ht₂ h)),
    hv.mono fun _ h => h.2.1,hi,hj.mono fun _ h => h.1,he.trans ?_⟩
  exact hg.budget.trans (by linarith only [ht₁])

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Live.window

