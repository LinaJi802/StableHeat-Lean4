import checks.SurvivalRule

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

def unitsRate (k t : ℝ) (R : Ω × ℝ → ℝ) (q : Ω × ℝ) :=
  (1 + R q)/(t+k-q.2)

def convertRate (k t u : ℝ) (τ : Ω → ℝ) (R : Ω × ℝ → ℝ)
    (A : ℝ × ℝ × ℝ → ℝ) (q : Ω × ℝ) :=
  A (readTime k t q.2, built (withinSpan (age k t u) τ (unitsRate k t R)) q.2 q.1,
    R q) / (t+k-q.2)

local notation "S₀" => withinSpan (θ u) τ (unitsRate k t R)
local notation "A₁" => convertRate k t u τ R A₀
local notation "A₂" => withinSpan (θ u) τ A₁

lemma Timed.units (h : Timed ℱ R) (k t : ℝ) : Timed ℱ (unitsRate k t R) :=
  (measurable_const.add (show Measurable[pred ℱ] _ from h)).div
    (measurable_const.sub (past_time ℱ))

lemma Timed.convert (h : Timed ℱ R) (hc : Cutoff ℱ T τ)
    (hm : Measurable A₀) (k t u) : Timed ℱ (convertRate k t u τ R A₀) := by
  let _ := pred ℱ
  have h₁ := ((h.units k t).restrict hc (age k t u)).bank
  have ht : Measurable (readTime k t) := by unfold readTime; fun_prop
  exact (hm.comp ((ht.comp (past_time ℱ)).prodMk
    ((show Measurable _ from h₁).prodMk h))).div (measurable_const.sub (past_time ℱ))

def ReadsCost (R : Ω × ℝ → ℝ) (w : Ω) (k t u v : ℝ) (j : ℝ → ℝ) :=
  ∀ᵐ r ∂volume.restrict (Ioc u v), R (w,age k t r) = j r

omit m in
lemma ReadsCost.units (h : ReadsCost R w k t u v j) (hk : 0 < k) (ht : 0 ≤ t)
    (hi : IntegrableOn j (Ioc u v)) :
    SpanRate w k t u v (unitsRate k t R) (consume j) := by
  refine ⟨consumed_int hi,?_⟩
  filter_upwards [h] with r hr
  simp only [unitsRate,hr,consume,mul_div_cancel₀ _ (clock_gap hk ht r).ne']

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.Timed.convert
#print axioms StableHeat.Growth.Sampling.Quadratic.ReadsCost.units

