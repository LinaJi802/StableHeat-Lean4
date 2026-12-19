import checks.PanelValues

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {A : Set Ω}
  {X Y : Path Ω} {ξ ξ' : Density Ω} {μ η : State}
  {f d g e : Surface} {z h x : ℝ}

variable {H : Twin N μ η X Y ξ ξ'} [IsProbabilityMeasure P]
open Laplace


variable {b : ℝ × ℝ} {w₀ : Ω} {R D : ℝ} {p₀ : Mark}

local notation "Eᵇ" => earlyB X Y ξ ξ' a h (Prod.fst b) (Prod.snd b)
local notation "Vᵇ" => cone a ((Prod.fst b)+h) (Prod.snd b)
local notation "Xᵇ" => Laplace.G X Y a 1 h (Prod.fst b) (Prod.snd b)
local notation "Yᵇ" => currentExp Y Vᵇ
local notation "Zᵇ" => signedLog N (halfTime h b) Xᵇ Yᵇ Eᵇ
local notation "Z₀" => secondLog N X Y ξ ξ' h
local notation "Pᵇ" => fiber P X Y μ η a z h (Prod.fst b) (Prod.snd b)
local notation "Sᵇ" => record X Y ξ ξ' a z h Z₀
local notation "Gᵇ" => Laplace.jointLaw P X Y μ η a z h

local notation "bₜ" => Prod.fst b
local notation "bₓ" => Prod.snd b
local notation "c₀" => exp (√(ell h)) * z
local notation "uᵣ" => readTime h bₜ r
local notation "τ₀" => finish X Y ξ ξ' a z h Z₀


local notation "λ₀" => age h bₜ
local notation "E₀" => spanTime h bₜ
local notation "t₀" => halfTime h b
local notation "f₀" => fun w => age h bₜ (τ₀ (b,w))

local notation "F₀" => stoppedDensity X Y ξ ξ' a z h Z₀
local notation "H₀" => changedLaw P X Y ξ ξ' μ η a z h Z₀
local notation "Hᵇ" => Measure.withDensity Pᵇ (fun w => F₀ (b,w))
local notation "Rᵇ" => earlyChange X Y ξ ξ' a 1 h bₜ bₓ

variable {σ : Ω → ℝ}
local notation "Dᵇ" => gainFactor t₀ σ Eᵇ * Rᵇ
local notation "Iᵇ" => factorLog Eᵇ
local notation "Jᵇ" => realLog Rᵇ
local notation "Lᵇ" => likeDrift Rᵇ Dᵇ t₀ Eᵇ
local notation "Kᵇ" => logBill Rᵇ Dᵇ
local notation "Aᵇ" => bracket Dᵇ Iᵇ
local notation "Bᵇ" => bracket Dᵇ Jᵇ
local notation "Qᵇ" => localTilt Pᵇ N bₜ t₀ σ Xᵇ Yᵇ Eᵇ
local notation "Sʷ" => Sᵇ (b,w₀)
local notation "r₀" => bₜ+h-r
local notation "u₀" => ξ r w₀
local notation "u₁" => ξ' r w₀
local notation "V₀" => Vᵇ r

def AtRate (a : ℝ) (w : Ω) (r y : ℝ) (D : Fee Ω) (c : ℝ) : Prop :=
  Integrable (panel D (w,r)) (marks a) ∧ y * pace a D (w,r) = c

omit m [IsProbabilityMeasure P] in
lemma AtRate.of_field {w : Ω} {y : ℝ} {V F G : ℝ → ℝ} {K : Kernel} {J : Fee Ω}
    (hi : regular a V F G K) (he : panel J (w,r) =ᵐ[marks a] field a V F G K) :
    AtRate a w r y J (full a y V F G K) :=
  ⟨Integrable.congr hi he.symm,congrArg (y * ·) (integral_congr_ae he)⟩

omit m [IsProbabilityMeasure P] in
lemma instant_rates (hw : Wide a h) (hs : t₀ < r) (ht : r ≤ σ w₀)
    (hf : Scene u₀ u₁) (hr : 0 < r₀) (hD : 0 < D)
    (he : earlyGap X Y a h bₜ bₓ (r,w₀) = D) (hx : D = spread V₀ u₀ u₁) :
    let F := rates a D r₀ bₓ u₀ u₁
    AtRate a w₀ r r₀ Lᵇ F.like ∧ AtRate a w₀ r r₀ Aᵇ F.likeVar ∧
    AtRate a w₀ r r₀ Kᵇ F.gap ∧ AtRate a w₀ r r₀ Bᵇ F.gapVar := by
  have hv : Data V₀ := infinite_data hw.alpha hr bₓ
  have hl := likelihood_rates hf hw.alpha hv hD hr.le
  have hb : (8/9:ℝ) ∈ Icc (8/9:ℝ) 1 := ⟨le_rfl,by norm_num⟩
  have hg := glog hf hw.alpha hw.power hb hr (x := bₓ) hx hD
  have ha := bracket_regular hf hw.alpha hb hv hD
  have hp := panel_values hw.alpha hs ht hf hv hD he
  exact ⟨AtRate.of_field hl.1.1 (hp.mono fun _ hy => hy.1),
    AtRate.of_field hl.2.1.1 (hp.mono fun _ hy => hy.2.1),
    AtRate.of_field hg.1 (hp.mono fun _ hy => hy.2.2.1),
    AtRate.of_field ha (hp.mono fun _ hy => hy.2.2.2)⟩

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.AtRate.of_field
#print axioms StableHeat.Growth.Sampling.Quadratic.instant_rates

