import checks.CostConversion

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

variable {b l : ℝ} {Φ Ψ : (ℝ → ℝ) → ℝ → ℝ}
  {A₀ : ℝ × ℝ × ℝ → ℝ} {j : ℝ → ℝ}
local notation "S₀" => withinSpan (θ u) τ (unitsRate k t R)
local notation "A₁" => convertRate k t u τ R A₀
local notation "A₂" => withinSpan (θ u) τ A₁

structure MultiplierOn (w : Ω) (a k t u v : ℝ) (X : Track Ω) (D : Fee Ω) (f g : ℝ → ℝ) : Prop where
  values : ∀ r ∈ Icc u v, X (age k t r) w = f r
  rate : FeeOn w a k t u v D g

omit m in
lemma SpanRate.fee (h : SpanRate w k t u v R g) (ha : a ∈ Ioo (1:ℝ) 2) :
    FeeOn w a k t u v (allocate R) g := by
  refine ⟨h.int,?_⟩
  rw [pace_allocate ha]
  filter_upwards [h.units] with x hx
  exact ⟨(unitPulse_int ha).const_mul (R (w,θ x)),hx⟩

omit m in
lemma ReadsCost.multiplier (h : ReadsCost R w k t u v j)
    (ha : a ∈ Ioo (1:ℝ) 2) (hk : 0 < k) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hw : WeightRule u l b Φ Ψ)
    (hA : ∀ j x, Ψ j x = A₀ (x,Sampling.debit u j x,j x))
    (hv : v ≤ l) (hi : IntegrableOn j (Ioc u v))
    (hn : ∀ᵐ r ∂volume.restrict (Ioc u v), 0 ≤ j r) (he : τ w = θ v) (hr : τ w ≤ T) :
    (IntegrableOn (fun x => A₂ (w,x)) (Ioc (0:ℝ) T) ∧
      (∫ x in Ioc (0:ℝ) T, |A₂ (w,x)|) ≤ 2) ∧
    MultiplierOn w a k t u v (accumulated b A₂) (allocate A₂) (Φ j) (Ψ j) := by
  obtain ⟨hj,hd⟩ := hw.int hv hi hn
  have hm : SpanRate w k t u v A₁ (Ψ j) := by
    refine ⟨hj,?_⟩
    filter_upwards [h,ae_restrict_mem measurableSet_Ioc] with r h₀ h₁
    have h₂ := (h.units hk ht hi).at_time hk ht hu he h₁.2
    simp only [convertRate,mul_div_cancel₀ _ (clock_gap hk ht r).ne',inverse_age hk ht,
      h₂,h₀,hA,Sampling.debit]
  refine ⟨hm.cost hk ht hu he hr hd,?_,(hm.active hk ht he).fee ha⟩
  intro x hx
  rw [accumulated,hm.at_time hk ht hu he hx.2,hw.value hv hi hn hx]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.SpanRate.fee
#print axioms StableHeat.Growth.Sampling.Quadratic.ReadsCost.multiplier

