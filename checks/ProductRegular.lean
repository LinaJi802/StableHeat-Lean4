import checks.LossIntegral

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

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
local notation "E₀" => Ioc (0:ℝ) (LogSample.E S₀)

lemma Live.product_regular (W : Live X Y u u' a z h b₀) (hw : Wide a h) (hz : 0 < z)
    (hd : δ ∈ Ioo (0:ℝ) (1/4)) (hb : exp 1 < b) (hr : WeightBounds a δ ρ σ)
    (hq : q ∈ Ioo (ell h/2+L₂) (ell h-1))
    (hm : WindowControl (ell h) τ₁ c B K Y₀ L₀ J₀ Y₁ L₁)
    (hg : (S₀).Good (ell h) (bracketConstant a))
    (hp : Covered X Y u u' a h b₀ (S₀).E) (hf : Detected X Y u u' a h b₀ (S₀).E) :
    Windows.regularAt Q₂ a ρ b L₂ M q b₀ := by
  obtain ⟨h₂,h₃⟩ := W.relative_read hw ((exp_pos _).trans hb).le hd.1 hf q
  have hs : Ioc (q-L₂) (min q τ₁) ⊆ E₀ :=
    Ioc_subset_Ioc (by linarith [hq.1,hw.lower]) ((min_le_right _ _).trans hg.law.gstops.1.2)
  have hν : (volume : Measure ℝ).restrict (Ioc (q-L₂) (min q τ₁)) ≤ volume.restrict (E₀) :=
    Measure.restrict_mono hs le_rfl
  have hR := W.relative (Z := Z) hw hz hd.1 hb hr hq hm
  have hn : ∀ᵐ v ∂volume.restrict (Ioc (q-L₂) (min q τ₁)), H₃ q v ≤ 0 := by
    obtain ⟨A,hA⟩ := hp
    obtain ⟨C,_,hc⟩ := gh hw.alpha hd
    filter_upwards [hA.filter_mono (ae_mono hν),ae_restrict_mem measurableSet_Ioc] with v hv he
    have hu := hc b hb (q-v) (sub_nonneg.mpr (he.2.trans (min_le_left _ _)))
      _ hv.time b₀.1.2 _ _ hv.scene (hv.dpos.trans_eq hv.gap)
    dsimp only [laplaceSpeed]
    rw [hv.gap]
    exact hu.2.2
  have hi := hR.integral hr.rate (large_b hb) hq.1.le
    (h₂.mono_measure hν) (h₃.mono_measure hν) hn
  intro _ n
  exact hi.mono_set (Ioc_subset_Ioc_right (min_le_min le_rfl (cut_range hm.horizon.1 n).2))

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Live.product_regular

