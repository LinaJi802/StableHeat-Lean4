import checks.FinishTime

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! A second interface to (4.9), (4.13), (4.17) and Step 5 with
the stochastic identities as inputs. The stopping time, drift
integrability and bracket integrability are derived here. -/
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
variable {ρ σ M : ℝ}
local notation "Q₂" => observed X Y u u' a z h d C b δ Z
local notation "L₂" => period δ b
local notation "V₂" => days (ell h) L₂
local notation "Y₂" => Windows.paid Q₂ a b L₂ M
local notation "W₂" => Windows.spent Q₂ a ρ b (ell h) L₂ σ M
local notation "P₃" => piSpeed X Y u u' a h C
local notation "C₃" => K + ratioConstant a
local notation "E₃" => Windows.kept Q₂ a b L₂ M
local notation "A₃" => Windows.charged Q₂ a b L₂ M

theorem CanChange.of_identities (q : Share H z)
    (hd : Roof a D) (hy : eval η (window (1/32) 1 0) ≤ R) (hm : second μ η z R)
    (hw : Wide a h) (hs : scale a h ≤ h) (hz : z ≤ exp (-(nSteps h:ℝ)))
    (ht : Tests a d c B C K) (hδ : δ ∈ Ioo (0:ℝ) (1/4)) (hb : exp 1 < b) (hW : WeightBounds a δ ρ σ)
    (he : ∀ n, AEMeasurable (fun w => Z w (Joint.Round.q n)) G₀)
    (hpath : ∀ᵐ w ∂G₀, LikelihoodPath (ell h) (S₁ w).E (Z w))
    (hpast : ∀ A : Set ((ℝ × ℝ) × Ω), NullMeasurableSet A (sample.prod P) →
      (∀ b ∈ Laplace.rect, MeasurableSet[ℱ (halfTime h b)] {w | (b,w) ∈ A}) → H₁ A = G₀ A)
    (hr : IsometryAt H₁ (fun w => (S₁ w).mr (ell h)) (fun w => (S₁ w).vr (ell h)))
    (hg : IsometryAt H₁ (fun w => (S₁ w).mg (ell h)) (fun w => (S₁ w).vg (ell h)))
    (ho : ∀ n, Centered H₁ (fun w =>
      fluctuation 0 (cutTime (T₁ w) (B₁ w) n) (Y₀ w) (Y₁ w)))
    (hl : ∀ n, Centered H₁ (fun w =>
      fluctuation (ell h/2) (cutTime (T₁ w) (B₁ w) n) (L₀ w) (L₁ w)))
    (hp : ∀ᵐ t ∂V₂, ∀ n, Centered H₁ (Windows.centeredAt Q₂ a ρ b L₂ M t n))
    (hm₀ : ∀ᵐ t ∂V₂, ∀ n, Centered H₁ (Windows.localMoment Q₂ P₃ (C₃) L₂ M t n)) :
    CanChange P ℱ X Y u u' μ η a z h d C K ρ δ b M :=
  CanChange.of_centered q hd hy hm hw hs hz ht
    (TiltInput.of_logs q hy hm hw hs hz hpath hpast hr hg) hδ hb hW
    (finish_time q hd hy hm hw hs hz he hpath).2 ho hl hp hm₀

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.CanChange.of_identities

