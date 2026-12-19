import checks.RewardFloor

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



local notation "H₂" => secondFibers P N X Y ξ ξ' μ η z h

variable {d c K : ℝ}
local notation "mᵘ" => cutHeight X Y a h
local notation "Y⁰" => yValue Y a h d
local notation "Y¹" => ySpeed X Y ξ ξ' a h d
local notation "L⁰" => lValue X Y a h C
local notation "L¹" => lSpeed X Y ξ ξ' a h C
local notation "J⁰" => jValue X Y ξ ξ' a h
local notation "ℓ₀" => (ell h/2)
local notation "Vᵘ" => fun p => cutTime (τ₀ p) (mᵘ p) n
local notation "Yᵘ" => fun p => fluctuation 0 (Vᵘ p) (Y⁰ p) (Y¹ p)
local notation "Lᵘ" => fun p => fluctuation ℓ₀ (Vᵘ p) (L⁰ p) (L¹ p)
local notation "Stᵘ" => InWindow N X Y ξ ξ' z h d c B C K


local notation "Iᵘ" => ((ℝ × ℝ) × Ω) × ℝ
local notation "V₁" => fun p : Iᵘ => ξ (oldTime h (Prod.fst p) (Prod.snd p)) (Prod.snd (Prod.fst p))
local notation "V₂" => fun p : Iᵘ => ξ' (oldTime h (Prod.fst p) (Prod.snd p)) (Prod.snd (Prod.fst p))


variable {δ β : ℝ}
local notation "H⁰" => laplaceValue Y a β δ h
local notation "H¹" => laplaceSpeed X Y ξ ξ' a β δ h

omit [IsProbabilityMeasure P] in
lemma mobile_read (H : Twin N μ η X Y ξ ξ') (hw : Wide a h)
    (hb : 0 ≤ β) (hd : 0 < δ) (he : ∀ᵐ p ∂H₀, p.1 ∈ rect) (u : ℝ) :
    ReadOn H₀ (fun p => H⁰ p u) ∧ ReadOn H₀ (fun p => H¹ p u) := by
  obtain ⟨X',hx,hx'⟩ := Laplace.version H.high
  obtain ⟨Y',hy,hy'⟩ := Laplace.version H.low
  obtain ⟨S,_⟩ := joint_sensors (h := h) H hx hy
  have S' : Sensors a (Function.uncurry (testGap X' Y' a h)) (Function.uncurry (remaining h))
      (fun p => p.1.1.2) (fun _ => 8/9) V₁ V₂ :=
    { S with coefficient := measurable_const }
  have hm := moving_meas hw.alpha hb hd S.time S.point
    (show Measurable (fun p : Iᵘ => u-p.2) by fun_prop)
  have hs : Measurable (Function.uncurry (oldTime (Ω := Ω) h)) := by
    unfold Function.uncurry oldTime age; fun_prop
  have hy₁ := hy.comp ((measurable_snd.comp measurable_fst).prodMk hs)
  have hv := ((Physical.param_eval hy₁ hm).sub (Physical.param_eval hy₁ S.pole)).neg.exp
  have hu : ∀ᵐ p ∂H₀, Sampling.agrees X Y X' Y' p.2 :=
    (changed_ac _ _ _ _ _ _ _ _ _ _ _).ae_le (Measure.quasiMeasurePreserving_snd.ae
      (hx'.and hy'))
  have ht : ∀ᵐ p ∂H₀, ∀ t ≥ 0, 0 ≤ age h p.1.1 t := by
    filter_upwards [he] with p h₀ t ht
    have h₁ := (time_domain h₀).1
    exact (span_endpoints hw.step.1 h₁).2.1.symm.trans_le
      ((age_monotone hw.step.1 h₁).monotone ht)
  refine ⟨⟨fun p => laplaceValue Y' a β δ h p u,hv,?_⟩,
    ⟨fun p => laplaceSpeed X' Y' ξ ξ' a β δ h p u,S'.hdrift_read hm,?_⟩⟩
  all_goals
    filter_upwards [hu,ht] with p e ht t hn
    have h₀ := ht t hn
    simp only [laplaceValue,laplaceSpeed,testGap,oldTime,e.1 _ h₀,e.2 _ h₀]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.mobile_read

