import checks.RatePaths

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Regularity of the likelihood suffices for the integrability
requirements in the stopped logarithmic equations. -/
structure LikelihoodPath (l E : ℝ) (F : ℝ → ℝ) : Prop where
  quiet : ∀ s ≤ l/2, F s = 0
  right : ∀ s ∈ Ico (l/2) E, ContinuousWithinAt F (Ici s) s
  down : ∀ s ∈ Ioc (l/2) E, ∃ r, Tendsto F (𝓝[<] s) (𝓝 r) ∧ F s ≤ r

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


lemma regular_ae (q : Share H z)
    (hy : eval η (window (1/32) 1 0) ≤ R) (hm : second μ η z R)
    (hw : Wide a h) (hs : scale a h ≤ h) (hz : z ≤ exp (-(nSteps h:ℝ)))
    (hp : ∀ᵐ w ∂G₀, LikelihoodPath (ell h) (S₁ w).E (Z w)) :
    ∀ᵐ w ∂G₀, (S₁ w).Regular (ell h) := by
  filter_upwards [live_ae q (tiny_le hz) hy hm hw,finite_rates_ae (Z := Z) q hy hm hw hs hz,hp]
    with w hw' hf hx
  exact ⟨⟨by linarith [hw.lower],(hw'.bounds hw).2.1,hx.quiet,hf.cost,hx.right,hx.down⟩,
    hf.like,hf.gap,hf.likeVar,hf.gapVar⟩

theorem TiltInput.of_logs (q : Share H z)
    (hy : eval η (window (1/32) 1 0) ≤ R) (hm : second μ η z R)
    (hw : Wide a h) (hs : scale a h ≤ h) (hz : z ≤ exp (-(nSteps h:ℝ)))
    (hp : ∀ᵐ w ∂G₀, LikelihoodPath (ell h) (S₁ w).E (Z w))
    (hpast : ∀ A : Set ((ℝ × ℝ) × Ω), NullMeasurableSet A (sample.prod P) →
      (∀ b ∈ Laplace.rect, MeasurableSet[ℱ (halfTime h b)] {w | (b,w) ∈ A}) → H₁ A = G₀ A)
    (hr : IsometryAt H₁ (fun w => (S₁ w).mr (ell h)) (fun w => (S₁ w).vr (ell h)))
    (hg : IsometryAt H₁ (fun w => (S₁ w).mg (ell h)) (fun w => (S₁ w).vg (ell h))) :
    TiltInput P ℱ X Y u u' μ η a z h Z :=
  ⟨regular_ae q hy hm hw hs hz hp,hpast,hr,hg⟩

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.regular_ae
#print axioms StableHeat.Growth.Sampling.TiltInput.of_logs

