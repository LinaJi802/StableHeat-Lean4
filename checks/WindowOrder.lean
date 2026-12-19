import checks.DiscountDominance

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


/-- Supermartingale inequalities on a deterministic clock interval, allowing
a measurable representative for each time under the changed measure. -/
structure Falling (Q : Measure Ω) (ℱ : Filtration ℝ m) (k t u l : ℝ)
    (F : ℝ → Ω → ℝ) : Prop where
  nn : ∀ s ∈ Icc u l, ∀ w, 0 ≤ F s w
  known : ∀ s ∈ Icc u l, KnownAt Q ℱ (age k t s) (F s)
  int : ∀ s ∈ Icc u l, Integrable (F s) Q
  order : ∀ s r, u ≤ s → s ≤ r → r ≤ l → ∀ A, MeasurableSet[ℱ (age k t s)] A →
    (∫ w in A, F r w ∂Q) ≤ ∫ w in A, F s w ∂Q

local notation "P₀" => discountedPi event C u σ j₀ Z
local notation "P₁" => fun (s r : ℝ) (w : Ω) => fluctuation s (min r (σ w))
    (reduced C u (j₀ w) (Z w)) (reducedDrift C u (j₀ w) (Z w) (Z' w))

variable [IsProbabilityMeasure P] [IsFiniteMeasure Q]

variable (h : GatedSpan Q N T ρ τ σ k t u l event j₀)
    (hc : 0 ≤ C) (hY : StoppedLaw Q N T ρ τ Y Y₀ D J)
    (hp : ∀ᵐ w ∂Q, event w →
      TrackOn w a k t u (σ w) Y Y₀ (charge ρ D J) (fun x => exp (Z w x)) (Z' w) ∧
      IntegrableOn (reducedDrift C u (j₀ w) (Z w) (Z' w)) (Ioc u (σ w)) ∧
      ∀ᵐ x ∂volume.restrict (Ioc u (σ w)), Z' w x ≤ C*(1+j₀ w x)*exp (Z w x))
include h hc hY hp

theorem GatedSpan.falling (ht : θ l ≤ T)
    (hb : ∀ᵐ w ∂Q, event w → Z w u ≤ B)
    (hz : ∀ s ∈ Icc u l, KnownAt Q ℱ (θ s) (fun w => Z w (max u (min s (σ w))))) :
    Falling Q ℱ k t u l P₀ := by
  have hv := (age_monotone h.step h.time).monotone
  have hm s (hs : s ∈ Icc u l) := h.known_product hs.1 (hz s hs) C
  have hi (s) (hs : s ∈ Icc u l) : Integrable (P₀ s) Q := by
    obtain ⟨F,hF,he⟩ := h.discount_domination hc hY hp le_rfl hs.1 ((hv hs.2).trans ht)
      MeasurableSet.univ
    refine ((integrable_const (exp B)).add hF.int).mono'
      (hm s hs).read.aestronglyMeasurable ?_
    filter_upwards [hb,he] with w hw he
    rw [Real.norm_of_nonneg (discount_nn ..)]
    simp only [indicator_univ,discount_initial] at he
    change P₀ s w ≤ exp B + F w
    split at he
    next h' => linarith only [he,exp_le_exp.mpr (hw h')]
    linarith only [he,exp_pos B]
  refine ⟨fun _ _ _ => discount_nn ..,hm,hi,?_⟩
  intro s r hs hr hrl A ha
  obtain ⟨F,hF,he⟩ := h.discount_domination hc hY hp hs hr ((hv hrl).trans ht) ha
  have ha' := ℱ.le _ _ ha
  have h₁ := (hi r ⟨hs.trans hr,hrl⟩).indicator ha'
  have h₂ := (hi s ⟨hs,hr.trans hrl⟩).indicator ha'
  have he' := (integral_mono_ae (h₁.sub h₂) hF.int he).trans_eq hF.zero
  rw [integral_sub' h₁ h₂,integral_indicator ha',integral_indicator ha'] at he'
  exact sub_nonpos.mp he'

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.GatedSpan.falling

