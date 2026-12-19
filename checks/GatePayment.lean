import checks.MultiplierFee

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

open Classical
variable {event : Ω → Prop}

def GateAt (Q : Measure Ω) (ℱ : Filtration ℝ m) (s : ℝ) (event : Ω → Prop) :=
  ∃ W : Ω → ℝ, Measurable[ℱ s] W ∧ W =ᵐ[Q] (fun w => if event w then 1 else 0)

structure PaymentOn (w : Ω) (a k t u v : ℝ) (X : Track Ω) (D : Fee Ω)
    (f g : ℝ → ℝ) (B : ℝ) : Prop where
  now : ∀ r ∈ Icc u v, X (age k t r) w = f r
  fee : FeeOn w a k t u v D g
  lower : u < v → 0 ≤ f v
  upper : (∫ r in Ioc u v, g r) ≤ B

omit m in
lemma PaymentOn.read (h : PaymentOn w a k t u v X D f g B)
    (hk : 0 < k) (ht : 0 ≤ t) (he : τ w = θ v) (hw : W w = 1) :
    observedMove W (θ u) τ X w - W w * (∫ r in Ioc u v, g r) = fluctuation u v f g := by
  rcases le_total u v with h₀|h₀
  · rw [read_move hk ht he (h.now _ ⟨h₀,le_rfl⟩) (h.now _ ⟨le_rfl,h₀⟩),hw,
      one_mul,one_mul,fluctuation]
  rw [observedMove,he,min_eq_right ((age_monotone hk ht).monotone h₀),fluctuation,max_eq_left h₀]
  simp [Ioc_eq_empty_of_le h₀]

omit m in
lemma PaymentOn.floor (h : PaymentOn w a k t u v X D f g B)
    (hk : 0 < k) (ht : 0 ≤ t) (he : τ w = θ v) (hl : θ u < τ w) : 0 ≤ X (τ w) w := by
  rw [he] at hl ⊢
  have hu := (age_monotone hk ht).lt_iff_lt.mp hl
  rw [h.now _ ⟨hu.le,le_rfl⟩]
  exact h.lower hu

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.PaymentOn.read
#print axioms StableHeat.Growth.Sampling.Quadratic.PaymentOn.floor

