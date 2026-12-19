import checks.ActualWindow

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! The pathwise estimates hold on a common set of full measure.
No statement about upper bounds is a field of DriftInput. -/

structure DriftInput {Ω : Type*} [MeasurableSpace Ω] (H : Measure ((ℝ × ℝ) × Ω))
    (X Y : Path Ω) (u u' : Density Ω) (a z h d C : ℝ)
    (Z : (ℝ × ℝ) × Ω → ℝ → ℝ) : Prop where
  time : AEMeasurable (finish X Y u u' a z h Z) H
  old : Compensated H 0 (finish X Y u u' a z h Z) (cutHeight X Y a h)
    (yValue Y a h d) (ySpeed X Y u u' a h d)
  ratio : Compensated H (ell h/2) (finish X Y u u' a z h Z) (cutHeight X Y a h)
    (lValue X Y a h C) (lSpeed X Y u u' a h C)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u u'}
variable {Z : (ℝ × ℝ) × Ω → ℝ → ℝ}
local notation "Mₜ" => capital X Y
local notation "Q₀" => shifted P X Y z
local notation "G₀" => Laplace.jointLaw P X Y μ η a z h
local notation "S₁" => record X Y u u' a z h Z
local notation "F₁" => stoppedDensity X Y u u' a z h Z
local notation "H₁" => changedLaw P X Y u u' μ η a z h Z

variable {B K : ℝ}
local notation "T₁" => finish X Y u u' a z h Z
local notation "Y₀" => yValue Y a h d
local notation "L₀" => lValue X Y a h C
local notation "J₀" => jValue X Y u u' a h
local notation "Y₁" => ySpeed X Y u u' a h d
local notation "L₁" => lSpeed X Y u u' a h C
local notation "W₁" => workRate X Y u u' a h d C
local notation "V₁" => costTime X Y u u' a z h d C Z
local notation "B₁" => cutHeight X Y a h

lemma tiny_le (hz : z ≤ exp (-(nSteps h:ℝ))) : z ≤ 1 :=
  hz.trans (exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _)))

theorem ready (q : Share H z) (hd : Roof a D)
    (hy : eval η (window (1/32) 1 0) ≤ R) (hm : second μ η z R)
    (hw : Wide a h) (hs : scale a h ≤ h) (hz : z ≤ exp (-(nSteps h:ℝ)))
    (ht : Tests a d c B C K) (J₁' : TiltInput P ℱ X Y u u' μ η a z h Z) :
    ∀ᵐ b ∂H₁, (b.1 ∈ Laplace.rect ∧ T₁ b ≤ spanTime h b.1.1) ∧
      Y₀ b 0 ≤ initialRoof a d D * R ∧
      WindowControl (ell h) (T₁ b) c B (K + ratioConstant a)
        (Y₀ b) (L₀ b) (J₀ b) (Y₁ b) (L₁ b) ∧
      ∀ᶠ n : ℕ in atTop, cutTime (T₁ b) (B₁ b) n = T₁ b := by
  have hu : H₁ ≪ G₀ := withDensity_absolutelyContinuous _ _
  have hv : H₁ ≪ sample.prod P := changed_ac _ _ _ _ _ _ _ _ _ _ _
  have h₁ := live_ae q (tiny_le hz) hy hm hw
  obtain ⟨X',Y',hr,he⟩ := window_versions H ht.guard.le ht.spatial.positive.le h
  have h₂ := (Measure.quasiMeasurePreserving_snd (μ := sample)).ae
    (he.and (H.high.cadlag.and H.low.initial))
  filter_upwards [hu.ae_le h₁,hu.ae_le J₁'.regular,hv.ae_le h₂] with b hb hp hf
  have hg := hb.good hw hs ⟨q.positive,hz⟩ hp
  have hl := hr.on_path hw hb.inRect hf.1 hg.horizon.2
  exact ⟨⟨hb.inRect,hg.horizon.2⟩,hb.initial hw hd hf.2.2 hy ht.guard.le,
    hb.window hw hs ⟨q.positive,hz⟩ ht hg hl,
    hb.cut_eventually hw q.positive hf.2.1 hg.horizon⟩

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.tiny_le
#print axioms StableHeat.Growth.Sampling.ready

