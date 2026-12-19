import checks.CostAtClock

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


def discountedPi (event : Ω → Prop) (C u : ℝ) (σ : Ω → ℝ)
    (j Z : Ω → ℝ → ℝ) (s : ℝ) (w : Ω) :=
  if event w then reduced C u (j w) (Z w) (max u (min s (σ w))) else 0

omit m in
lemma discount_nn (event : Ω → Prop) (C u : ℝ) (σ : Ω → ℝ)
    (j Z : Ω → ℝ → ℝ) (s : ℝ) (w : Ω) :
    0 ≤ discountedPi event C u σ j Z s w := by
  unfold discountedPi reduced reduction
  split <;> positivity

omit m in
lemma discount_initial (event : Ω → Prop) (C u : ℝ) (σ : Ω → ℝ)
    (j Z : Ω → ℝ → ℝ) (w : Ω) :
    discountedPi event C u σ j Z u w = if event w then exp (Z w u) else 0 := by
  rw [discountedPi,max_eq_left (min_le_left _ _),reduction_start]

variable (h : GatedSpan Q N T ρ τ σ k t u l event j₀)
include h

lemma GatedSpan.known_discount (C s : ℝ) :
    KnownAt Q ℱ (θ s) (fun w => reduction C u (j₀ w) (max u (min s (σ w)))) := by
  obtain ⟨R,hm,hh⟩ := h.cost
  have hi := (((hm.units k t).restrict h.cut (θ u)).bank).read (θ s)
  refine ⟨_,((measurable_const (a := C)).mul hi).neg.exp,?_⟩
  filter_upwards [hh,h.equal] with w hw he
  simp only [Pi.neg_apply,Pi.mul_apply]
  rw [cost_at hw.reads h.step h.time hw.int h.start he,reduction]

theorem GatedSpan.known_product (hs : u ≤ s)
    (hz : KnownAt Q ℱ (θ s) (fun w => Z w (max u (min s (σ w))))) (C) :
    KnownAt Q ℱ (θ s) (discountedPi event C u σ j₀ Z s) := by
  obtain ⟨W,hm,he⟩ := h.flag
  obtain ⟨V,hv,hf⟩ := (h.known_discount C s).mul hz.exp
  refine ⟨_,(hm.mono (ℱ.mono ((age_monotone h.step h.time).monotone hs)) le_rfl).mul hv,?_⟩
  filter_upwards [he,hf] with w hw hx
  simp only [Pi.mul_apply]
  rw [hw,hx,discountedPi]
  split <;> simp [reduced]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.discount_nn
#print axioms StableHeat.Growth.Sampling.Quadratic.discount_initial
#print axioms StableHeat.Growth.Sampling.Quadratic.GatedSpan.known_discount
#print axioms StableHeat.Growth.Sampling.Quadratic.GatedSpan.known_product

