import checks.ObservedQuotient

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Entry, exit and active drift on the actual moving observation window. -/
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

lemma Live.eligible (L : Live X Y u u' a z h b₀) (hw : Wide a h) (hz : 0 < z)
    (hd : 0 < δ) (hb : exp 1 < b) (hr : WeightBounds a δ ρ σ) (hM : 0 < M) (h₀ : 0 ≤ d)
    (hq : q ∈ Ioo (ell h/2+L₂) (ell h-1))
    (hm : WindowControl (ell h) τ₁ c B K Y₀ L₀ J₀ Y₁ L₁) :
    Eligible a ρ b (ell h) L₂ σ M τ₁ q Y₀ L₀ J₀ (H₂ q) (H₃ q) (terminalValue Y a b δ h b₀ q) := by
  have hp := period_pos hd (log_gt_one hb).le
  have hu : q ∈ Icc 0 (spanTime h b₀.1.1) :=
    ⟨by linarith [hq.1,hw.lower],hq.2.le.trans (hw.span L.inRect.1).1⟩
  have hs : q-L₂ ∈ Icc 0 (spanTime h b₀.1.1) :=
    ⟨by linarith [hq.1,hw.lower],(sub_le_self _ hp.le).trans hu.2⟩
  refine ⟨hw.alpha,hr.rate,large_b hb,hp.le,hr.roof.le,hM,hq,hm.cost_nn,
    fun _ => L.relative hw hz hd hb hr hq hm,?_,?_⟩
  · intro he
    rw [laplaceValue,sub_sub_cancel]
    exact quotient_floor hw.alpha hd hb hr (L.remaining_pos hw hs) h₀ he.2.1
  intro _
  rw [laplaceValue,sub_self,quotient_end hw.alpha hd (L.remaining_pos hw hu)]
  rfl

theorem Live.screen (L : Live X Y u u' a z h b₀) (hw : Wide a h) (hz : 0 < z)
    (hd : 0 < δ) (hb : exp 1 < b) (hr : WeightBounds a δ ρ σ) (hM : 0 < M) (h₀ : 0 ≤ d)
    (hm : WindowControl (ell h) τ₁ c B K Y₀ L₀ J₀ Y₁ L₁)
    (he : ∀ᶠ n : ℕ in atTop, cutTime τ₁ (cutHeight X Y a h b₀) n = τ₁) :
    WideScreen Q₂ a ρ b (ell h) L₂ σ M b₀ :=
  fun _ hq => ⟨hm.horizon.1,he,L.eligible hw hz hd hb hr hM h₀ hq hm⟩

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Live.eligible
#print axioms StableHeat.Growth.Sampling.Live.screen

