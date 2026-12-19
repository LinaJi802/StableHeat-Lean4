import checks.StoppedDiscount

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


variable {X₁ X₂ : Path Ω} {ξ ξ' : Density Ω} {μ η : State}

lemma test_random (h : Twin N μ η X₁ X₂ ξ ξ') (ht : 0 ≤ r)
    (hr : Measurable[ℱ r] τ) (hb : ∀ w, τ w ∈ Icc 0 r)
    (hf : Measurable f) (T x) :
    Measurable[ℱ r] (fun w => testNow a T x X₁ X₂ f (τ w) w) := by
  have hx := sampled_state_meas h.high ht hr hb
  have hy := sampled_state_meas h.low ht hr hb
  let _ := ℱ r
  have hu : Measurable (fun w => T - τ w) := measurable_const.sub hr
  exact (zoom_meas hx hu (measurable_const (a := x)) hf a).sub
    (zoom_meas hy hu (measurable_const (a := x)) hf a)

lemma GatedSpan.known_pi (h : GatedSpan Q N T ρ τ σ k t u l event j₀)
    (H : Twin N μ η X₁ X₂ ξ ξ') (hc : 0 ≤ C) (hs : u ≤ s) (x : ℝ) :
    KnownAt Q ℱ (θ s) (fun w => lValue X₁ X₂ a k C ((t,x),w) (max u (min s (σ w)))) := by
  let ν := fun w => max (θ u) (min (θ s) (τ w))
  have hv := (age_monotone h.step h.time).monotone
  have h₀ := h.range.1
  have ht := h₀.trans (hv hs)
  have hr : Measurable[ℱ (θ s)] ν := measurable_const.max (h.cut.read_min _)
  have hb (w) : ν w ∈ Icc 0 (θ s) :=
    ⟨h₀.trans (le_max_left _ _),max_le (hv hs) (min_le_left _ _)⟩
  have hx := test_random H ht hr hb (carrier_data H.ha hc).meas (t+k) x
  have hy := test_random H ht hr hb (core_data H.ha).meas (t+k) x
  refine ⟨_,(hx.div hy).log,?_⟩
  filter_upwards [h.equal] with w he
  change log (piNow a (t+k) x X₁ X₂ (spatial a C) (ν w) w) = _
  have heq : ν w = θ (max u (min s (σ w))) := by
    unfold ν
    rw [hv.map_max,hv.map_min,he]
  rw [heq]
  rfl

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.test_random
#print axioms StableHeat.Growth.Sampling.Quadratic.GatedSpan.known_pi

