import checks.SecondTilt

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

variable (q : Share H z) (ht : t ∈ Icc (0:ℝ) 1) (hh : 0 < h)
  (he : 0 < Laplace.start μ η a z h t x)
include q ht hh he
local notation "V₁" => cone a (t+h) x
local notation "X₁" => Laplace.G X Y a 1 h t x
local notation "X₀" => priorG X Y a 1 h t x
local notation "Y₁" => currentExp Y V₁
local notation "Y₀" => previousExp Y V₁
local notation "J₁" => gapJump a X Y ξ ξ' 1 h t x
local notation "K₁" => expJump a Y V₁ ξ'
local notation "E₁" => earlyB X Y ξ ξ' a h t x
local notation "R₁" => earlyChange X Y ξ ξ' a 1 h t x
local notation "P₁" => fiber P X Y μ η a z h t x

variable {σ : Ω → ℝ} (R : Ceiling (fiber P X Y μ η a z h t x) N t s σ
  (G X Y a 1 h t x) (currentExp Y (cone a (t+h) x)) (earlyB X Y ξ ξ' a h t x) B)
local notation "H₁" => localTilt P₁ N t s σ X₁ Y₁ E₁
local notation "D₁" => gainFactor s σ E₁ * R₁
local notation "c₁" => z * Laplace.start μ η a z h t x
include R

def shareAt (s : ℝ) (σ : Ω → ℝ) (v : Ω × Mark) :=
  if s < v.2.1 ∧ v.2.1 ≤ σ v.1 then (8/9 : ℝ) else 1

omit m q ht hh he R [IsProbabilityMeasure P] in
lemma active_change {v : Ω × Mark} (hn : 0 ≤ E₁ v) :
    ((D₁) v).toReal = (earlyChange X Y ξ ξ' a (shareAt s σ v) h t x v).toReal := by
  rw [Pi.mul_apply,ENNReal.toReal_mul]
  by_cases ha : s < v.2.1 ∧ v.2.1 ≤ σ v.1
  · rw [gain_real ha.1 ha.2 hn,shareAt,ite_eq_left ha]
    unfold earlyChange factor
    rw [ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity),one_mul]
    field_simp
  · rw [shareAt,ite_eq_right ha]
    have hg : effLog s σ E₁ v = 0 := by
      unfold effLog likeJump paidUntil after
      split
      next hv => exact ite_eq_right (fun h => ha ⟨h,hv⟩)
      rfl
    simp [gainFactor,hg]

omit R in
lemma second_intensity : ∀ᵐ v ∂roll H₁ a 0 t,
    ((D₁) v).toReal = (earlyChange X Y ξ ξ' a (shareAt s σ v) h t x v).toReal := by
  have ha : H₁ ≪ P₁ := withDensity_absolutelyContinuous _ _
  have hr : roll H₁ a 0 t ≪ roll P₁ a 0 t := ha.prod Measure.AbsolutelyContinuous.rfl
  filter_upwards [hr.ae_le (fiber_model q ht hh he).rule] with v hv
  exact active_change (Update.nn hv)

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.active_change
#print axioms StableHeat.Growth.Sampling.Quadratic.second_intensity

