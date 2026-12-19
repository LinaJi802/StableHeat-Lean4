import checks.SafeReward

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {ρ : Ω × Mark → ℝ≥0∞}
  {G H : Ω × Mark → ℝ} {W W' : Ω → ℝ} {A : Set Ω}
variable {X Y L : Track Ω} {F F' : Edges Ω} {D J J' : Fee Ω} {c d : ℝ}
variable {X₀ Y₀ L₀ : Track Ω} {I K : Fee Ω}

variable {σ τ : Ω → ℝ}
open Joint

variable {R R' : Ω × ℝ → ℝ}

variable {U U₀ V V₀ : Track Ω} {E M : Fee Ω} {q : Ω × Mark}

variable {k : ℝ} {Z Z' : Ω → ℝ → ℝ}

variable {w : Ω} {f g : ℝ → ℝ}
local notation "θ" => age k t
local notation "λ₁" => fun x => t+k-age k t x
local notation "D₀" => withinSpan (θ u) τ R

variable {e e' : ℝ → ℝ}
local notation "I₀" => charge ρ D J
local notation "E₁" => prodOffset V Y₀ E D
local notation "J₁" => productMark V Y₀ 0 J
local notation "I₁" => charge ρ E₁ J₁
variable {b l : ℝ} {j : ℝ → ℝ}
open Classical
variable {event : Ω → Prop} {j₀ : Ω → ℝ → ℝ}

structure GatedSpan (Q : Measure Ω) (N : Noise a P ℱ) (T : ℝ) (ρ : Ω × Mark → ℝ≥0∞)
    (τ σ : Ω → ℝ) (k t u l : ℝ) (event : Ω → Prop) (j : Ω → ℝ → ℝ) : Prop where
  alpha : a ∈ Ioo (1:ℝ) 2
  step : 0 < k
  time : 0 ≤ t
  start : 0 ≤ u
  range : age k t u ∈ Icc (0:ℝ) T
  balance : Balance N Q T ρ
  finite : ∀ q, ρ q ≠ ∞
  cut : Cutoff ℱ T τ
  flag : GateAt Q ℱ (age k t u) event
  equal : ∀ᵐ w ∂Q, τ w = age k t (σ w)
  cost : ∃ R, Timed ℱ R ∧ ∀ᵐ w ∂Q, CostCurve R w k t u l (σ w) (j w)

variable [IsProbabilityMeasure P] [IsFiniteMeasure Q]
variable (h : GatedSpan Q N T ρ τ σ k t u l event j₀)
include h

theorem GatedSpan.discount (hc : 0 ≤ C) (hY : StoppedLaw Q N T ρ τ Y Y₀ D J)
    (hp : ∀ᵐ w ∂Q, event w →
      TrackOn w a k t u (σ w) Y Y₀ I₀ (fun x => exp (Z w x)) (Z' w) ∧
      IntegrableOn (reducedDrift C u (j₀ w) (Z w) (Z' w)) (Ioc u (σ w)) ∧
      ∀ᵐ x ∂volume.restrict (Ioc u (σ w)), Z' w x ≤ C*(1+j₀ w x)*exp (Z w x)) :
    Centered Q (fun w => if event w then fluctuation u (σ w)
      (reduced C u (j₀ w) (Z w)) (reducedDrift C u (j₀ w) (Z w) (Z' w)) else 0) := by
  obtain ⟨R,hm,hr⟩ := h.cost
  obtain ⟨V,E,hV,he⟩ := (discount_rule hc u l).lift h.alpha h.step h.time h.start
    h.balance h.cut h.equal hm hr
  refine (hV.mul hY h.balance).gated h.balance h.finite h.step h.time h.start
    h.range h.flag h.equal le_rfl ?_
  filter_upwards [hp,he] with w hw h₀ h₁
  obtain ⟨hy,hi,hd⟩ := hw h₁
  exact h₀.discount hy hi hd

theorem GatedSpan.reward (hc : 0 < C) (hb : 1 < b) (hY : StoppedLaw Q N T ρ τ Y Y₀ D J)
    (hp : ∀ᵐ w ∂Q, event w →
      TrackOn w a k t u (σ w) Y Y₀ I₀ (Z w) (Z' w) ∧
      SafeReward a C b l u (σ w) (j₀ w) (Z w) (Z' w)) :
    Centered Q (fun w => if event w then fluctuation u (σ w)
      (reward a C b l u (j₀ w) (Z w)) (productDrift a C b l u (j₀ w) (Z w) (Z' w)) else 0) := by
  obtain ⟨R,hm,hr⟩ := h.cost
  obtain ⟨V,E,hV,he⟩ := (survival_rule h.alpha hc hb l u).lift h.alpha h.step h.time h.start
    h.balance h.cut h.equal hm hr
  refine (hV.mul hY h.balance).gated h.balance h.finite h.step h.time h.start
    h.range h.flag h.equal (by norm_num : (0:ℝ) ≤ 2) ?_
  filter_upwards [hp,he,hr] with w hw h₀ h₁ h₂
  exact h₀.survival h.alpha hc hb h₁ (hw h₂).1 (hw h₂).2

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.GatedSpan.discount
#print axioms StableHeat.Growth.Sampling.Quadratic.GatedSpan.reward

