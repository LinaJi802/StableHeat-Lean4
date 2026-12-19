import checks.WeightedIntegration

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
lemma Live.exp_bounded (W : Live X Y u u' a z h b₀) (hw : Wide a h)
    (H : Confining a C K) (hp : Covered X Y u u' a h b₀ (S₀).E)
    (hg : (S₀).Good (ell h) (bracketConstant a)) :
    ∃ L, ∀ᵐ t ∂volume.restrict (Ioc τ₀ τ₁), exp (L₀ t) ≤ L := by
  obtain ⟨M,hM⟩ := hp
  obtain ⟨B,hB⟩ := (carrier_data hw.alpha H.positive.le).bound
  refine ⟨2*(h^(-p a)*B*M)*M,?_⟩
  have hu : Ioc τ₀ τ₁ ⊆ Ioc (0:ℝ) (S₀).E :=
    Ioc_subset_Ioc (by linarith [hw.lower]) hg.law.gstops.1.2
  have hv := hM.filter_mono (ae_mono (Measure.restrict_mono hu le_rfl))
  have hO := W.observations hw H.positive.le 0
  filter_upwards [hv,ae_restrict_of_ae hO,ae_restrict_mem measurableSet_Ioc] with t ht ho he
  have hf : t ∈ Icc 0 (spanTime h b₀.1.1) :=
    ⟨by linarith [hw.lower,he.1],he.2.trans hg.horizon.2⟩
  have hN := ht.normalized H hB
  rw [(ho hf).2.2.2,exp_log (zero_lt_one.trans_le hN.1)]
  exact hN.2

lemma Live.reduced_regular (W : Live X Y u u' a z h b₀) (hw : Wide a h)
    (ht : Tests a d c B C K) (hp : Covered X Y u u' a h b₀ (S₀).E)
    (hg : (S₀).Good (ell h) (bracketConstant a)) (hd : FiniteDrifts X Y u u' a h d C b₀ τ₁)
    (hi : WindowControl (ell h) τ₁ c B (K+ratioConstant a) Y₀ L₀ J₀ Y₁ L₁)
    (hs : τ₀ ≤ s) (he : t ≤ τ₁) :
    IntegrableOn (reducedDrift (K+ratioConstant a) s J₀ L₀ (piSpeed X Y u u' a h C b₀))
      (Ioc s t) := by
  obtain ⟨M,hM⟩ := W.exp_bounded hw ht.spatial hp hg
  have hu := Ioc_subset_Ioc hs he
  have hv : (volume : Measure ℝ).restrict (Ioc s t) ≤ volume.restrict (Ioc τ₀ τ₁) :=
    Measure.restrict_mono hu le_rfl
  exact reduced_int hi.log (hi.cost_int.mono_set hu) (hi.cost_nn.filter_mono (ae_mono hv))
    (hd.ratio.mono_set (Ioc_subset_Ioc (by linarith [hw.lower]) he))
    (hi.log_meas.mono_measure hv) (hM.filter_mono (ae_mono hv))

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Live.exp_bounded
#print axioms StableHeat.Growth.Sampling.Live.reduced_regular

