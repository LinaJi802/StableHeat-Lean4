import checks.ReadPositive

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

omit [IsProbabilityMeasure P] in
lemma joint_sensors (H : Twin N μ η X Y ξ ξ') {X' Y' : Path Ω}
    (hx : Measurable (fun z : Ω × ℝ => X' z.2 z.1))
    (hy : Measurable (fun z : Ω × ℝ => Y' z.2 z.1)) :
    Sensors a (Function.uncurry (testGap X' Y' a h)) (Function.uncurry (remaining h))
      (fun p => p.1.1.2) (fun p => coefficient h p.2) V₁ V₂ ∧
      Measurable (Function.uncurry (cutHeight X' Y' a h)) := by
  have hf := (Both.F_bb H.ha).meas
  have hm : Measurable (Function.uncurry (testGap X' Y' a h)) :=
    (zoom_read hx hf a h).sub (zoom_read hy hf a h)
  have ht : Measurable (Function.uncurry (oldTime (Ω := Ω) h)) := by
    unfold Function.uncurry oldTime age; fun_prop
  have hr : Measurable (Function.uncurry (remaining (Ω := Ω) h)) := by
    unfold Function.uncurry remaining oldTime age; fun_prop
  have hu (v : Density Ω) (hs : Predictable ℱ v) :
      Measurable (Function.uncurry (fun b : Iᵘ => v (oldTime h b.1 b.2) b.1.2)) :=
    hs.meas.comp (((ht.comp measurable_fst).prodMk
      (measurable_snd.comp (measurable_fst.comp measurable_fst))).prodMk measurable_snd)
  refine ⟨⟨H.ha,hu _ H.high.predictable,hu _ H.low.predictable,hm,hr,
    by fun_prop,(coefficient_meas h).comp measurable_snd⟩,?_⟩
  have hx' := hx.comp ((measurable_snd.comp measurable_fst).prodMk ht)
  exact (Cut.mass_meas.comp hx').max hm.inv

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.joint_sensors

