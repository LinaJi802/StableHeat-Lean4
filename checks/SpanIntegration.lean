import checks.SpanRate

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


omit m in
lemma withinSpan_eq (s : ℝ) (τ : Ω → ℝ) (R : Ω × ℝ → ℝ) (w : Ω) :
    (fun x => withinSpan s τ R (w,x)) = (Ioc s (τ w)).indicator (fun x => R (w,x)) := by
  funext x; simp [withinSpan,indicator,mem_Ioc]

omit m in
lemma SpanRate.time (h : SpanRate w k t u v R f) (hk : 0 < k) (ht : 0 ≤ t) :
    IntegrableOn (fun x => R (w,x)) (Ioc (θ u) (θ v)) ∧
      (∫ x in Ioc (θ u) (θ v), R (w,x)) = ∫ x in Ioc u v, f x :=
  age_fees hk ht h.units h.int

omit m in
lemma SpanRate.at_time (h : SpanRate w k t u v R f) (hk : 0 < k) (ht : 0 ≤ t)
    (hu : 0 ≤ u) (he : τ w = θ v) (hr : r ≤ v) :
    built D₀ (θ r) w = ∫ x in Ioc u r, f x := by
  have h₀ := (span_endpoints hk ht).2.1.symm.trans_le ((age_monotone hk ht).monotone hu)
  have h₁ := (age_monotone hk ht).monotone hr
  have hp : Ioc (0:ℝ) (θ r) ∩ Ioc (θ u) (θ v) = Ioc (θ u) (θ r) := by
    ext x
    exact ⟨fun h => ⟨h.2.1,h.1.2⟩,fun h => ⟨⟨h₀.trans_lt h.1,h.2⟩,h.1,h.2.trans h₁⟩⟩
  unfold built
  rw [withinSpan_eq,he,setIntegral_indicator measurableSet_Ioc,hp]
  exact ((h.part hr).time hk ht).2

omit m in
lemma SpanRate.cost (h : SpanRate w k t u v R f) (hk : 0 < k) (ht : 0 ≤ t)
    (hu : 0 ≤ u) (he : τ w = θ v) (hr : τ w ≤ T) (hb : (∫ x in Ioc u v, |f x|) ≤ B) :
    IntegrableOn (fun x => D₀ (w,x)) (Ioc (0:ℝ) T) ∧
      (∫ x in Ioc (0:ℝ) T, |D₀ (w,x)|) ≤ B := by
  have h₀ := (span_endpoints hk ht).2.1.symm.trans_le ((age_monotone hk ht).monotone hu)
  have hi : Ioc (θ u) (τ w) ⊆ Ioc (0:ℝ) T := Ioc_subset_Ioc h₀ hr
  constructor
  · rw [withinSpan_eq,he]
    exact ((integrable_indicator_iff measurableSet_Ioc).mpr (h.time hk ht).1).integrableOn
  have hm : (fun x => |D₀ (w,x)|) =
      (Ioc (θ u) (τ w)).indicator (fun x => |R (w,x)|) := by
    funext x
    by_cases h : x ∈ Ioc (θ u) (τ w) <;> simp [withinSpan,indicator,← mem_Ioc,h]
  rw [hm,setIntegral_indicator measurableSet_Ioc,inter_eq_self_of_subset_right hi,he]
  exact ((h.abs hk ht).time hk ht).2.trans_le hb

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.SpanRate.time
#print axioms StableHeat.Growth.Sampling.Quadratic.SpanRate.at_time
#print axioms StableHeat.Growth.Sampling.Quadratic.SpanRate.cost

