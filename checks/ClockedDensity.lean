import checks.ReclockLog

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

def secondLog (N : Noise a P ℱ) (X Y : Path Ω) (ξ ξ' : Density Ω) (h : ℝ)
    (q : (ℝ × ℝ) × Ω) (v : ℝ) :=
  signedLog N (halfTime h q.1) (G X Y a 1 h q.1.1 q.1.2) (currentExp Y (cone a (q.1.1+h) q.1.2))
    (earlyB X Y ξ ξ' a h q.1.1 q.1.2) (age h q.1.1 v) q.2

local notation "Eᵇ" => earlyB X Y ξ ξ' a h (Prod.fst b) (Prod.snd b)
local notation "Vᵇ" => cone a ((Prod.fst b)+h) (Prod.snd b)
local notation "Xᵇ" => Laplace.G X Y a 1 h (Prod.fst b) (Prod.snd b)
local notation "Yᵇ" => currentExp Y Vᵇ
local notation "Zᵇ" => signedLog N (halfTime h b) Xᵇ Yᵇ Eᵇ
local notation "Z₀" => secondLog N X Y ξ ξ' h
local notation "Pᵇ" => fiber P X Y μ η a z h (Prod.fst b) (Prod.snd b)
local notation "Sᵇ" => record X Y ξ ξ' a z h Z₀
local notation "Gᵇ" => Laplace.jointLaw P X Y μ η a z h

omit [IsProbabilityMeasure P] in
lemma second_quiet (hw : Wide a h) (hb : b ∈ rect) (w : Ω) (hv : v ≤ ell h/2) :
    Z₀ (b,w) v = 0 :=
  signedLog_quiet N Xᵇ Yᵇ Eᵇ
    ((age_monotone hw.step.1 ((by norm_num : (0:ℝ) ≤ 1/2).trans hb.1.1)).monotone hv) w

lemma time_domain (hb : b ∈ rect) : b.1 ∈ Icc (0:ℝ) 1 :=
  ⟨(by norm_num : (0:ℝ) ≤ 1/2).trans hb.1.1,hb.1.2⟩

lemma second_fiber_path (q : Share H z) (hw : Wide a h) (hb : b ∈ rect)
    (he : 0 < initial μ η a z h b) :
    ∀ᵐ w ∂Pᵇ, LikelihoodPath (ell h) (Sᵇ (b,w)).E (Z₀ (b,w)) := by
  have ht := time_domain hb
  have M := fiber_model q ht hw.step.1 he
  filter_upwards [M.signed_right (halfTime h b),M.signed_left (halfTime h b),
    M.signed_down (halfTime h b)] with w hr hl hd
  exact reclock_likelihood (f := fun r => Zᵇ r w) hw hb.1
    (clock_range hw.step.1 ht.1).2 (fun _ h₁ => signedLog_quiet _ _ _ _ h₁ w) hr hl hd

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.second_quiet
#print axioms StableHeat.Growth.Sampling.Quadratic.second_fiber_path

