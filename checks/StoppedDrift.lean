import checks.FiniteDrift

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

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

theorem finite_drifts_ae (q : Share H z)
    (hy : eval η (window (1/32) 1 0) ≤ R) (hm : second μ η z R)
    (hw : Wide a h) (hs : scale a h ≤ h) (hz : z ≤ exp (-(nSteps h:ℝ)))
    (ht : Tests a d c B C K) :
    ∀ᵐ w ∂G₀, FiniteDrifts X Y u u' a h d C w (S₁ w).E :=
  (detected_ae q hy hm hw hs hz).mono fun _ hw' => hw'.1.finite hw'.2 hw.alpha ht

theorem drift_local (q : Share H z)
    (hy : eval η (window (1/32) 1 0) ≤ R) (hm : second μ η z R)
    (hw : Wide a h) (hs : scale a h ≤ h) (hz : z ≤ exp (-(nSteps h:ℝ)))
    (ht : Tests a d c B C K) (J₁' : TiltInput P ℱ X Y u u' μ η a z h Z) :
    ∀ᵐ w ∂H₁, FiniteDrifts X Y u u' a h d C w (T₁ w) ∧
      ∀ n, IntegrableOn (Y₁ w) (Ioc (0:ℝ) (cutTime (T₁ w) (B₁ w) n)) ∧
        IntegrableOn (L₁ w) (Ioc (ell h/2) (cutTime (T₁ w) (B₁ w) n)) := by
  have hu : H₁ ≪ G₀ := withDensity_absolutelyContinuous _ _
  refine hu.ae_le ?_
  filter_upwards [finite_drifts_ae (Z := Z) q hy hm hw hs hz ht,J₁'.regular] with w hf hr
  have hh : T₁ w ∈ Icc (0:ℝ) (S₁ w).E := hr.path.gstops.1
  have ht' : Ioc (0:ℝ) (T₁ w) ⊆ Ioc (0:ℝ) (S₁ w).E := Ioc_subset_Ioc_right hh.2
  refine ⟨⟨hf.old.mono_set ht',hf.log.mono_set ht',hf.ratio.mono_set ht',
    hf.second.mono_set ht',hf.logSecond.mono_set ht',hf.correction.mono_set ht'⟩,?_⟩
  intro n
  have h₁ := (cut_range (f := B₁ w) hh.1 n).2.trans hh.2
  exact ⟨hf.old.mono_set (Ioc_subset_Ioc_right h₁),
    hf.log.mono_set (Ioc_subset_Ioc (by linarith [hw.lower]) h₁)⟩

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.finite_drifts_ae
#print axioms StableHeat.Growth.Sampling.drift_local

