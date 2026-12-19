import checks.RewardCenter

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

omit m in
lemma SafeReward.lower (h : SafeReward a C b l u v j f g)
    (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 < C) (hb : 1 < b)
    (hh : CostCurve R w k t u l v j) :
    -3 ≤ fluctuation u v (reward a C b l u j f) (productDrift a C b l u j f g) := by
  rcases le_total v u with ht|ht
  · simp [fluctuation,Ioc_eq_empty_of_le ht,max_eq_left ht]
  rw [fluctuation,max_eq_right ht]
  have hc₀ := h.cap ha hc hb hh
  have hv := (reward_range ha hc hb hh.nn hh.time (h.range v ⟨ht,le_rfl⟩)).1
  have hu := (reward_range ha hc hb
    (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht) hh.nn)
    (ht.trans hh.time) (h.range u ⟨le_rfl,ht⟩)).2
  linarith only [hv,hu,hc₀]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.SafeReward.lower

