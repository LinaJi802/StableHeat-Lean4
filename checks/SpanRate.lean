import checks.TimedLaw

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


lemma clock_gap (hk : 0 < k) (ht : 0 ≤ t) (x) : 0 < λ₁ x := by
  simp only [age,sub_sub_cancel]
  positivity

lemma inverse_age (hk : 0 < k) (ht : 0 ≤ t) (x) : readTime k t (θ x) = x := by
  have h₀ : 0 < t+k := by positivity
  rw [readTime,age,sub_sub_cancel,log_div h₀.ne' (mul_pos h₀ (exp_pos (-x))).ne',
    log_mul h₀.ne' (exp_pos _).ne',log_exp]
  ring

structure SpanRate (w : Ω) (k t u v : ℝ) (R : Ω × ℝ → ℝ) (f : ℝ → ℝ) : Prop where
  int : IntegrableOn f (Ioc u v)
  units : ∀ᵐ r ∂volume.restrict (Ioc u v), (t+k-age k t r) * R (w,age k t r) = f r

omit m in
lemma SpanRate.part (h : SpanRate w k t u v R f) (hr : r ≤ v) : SpanRate w k t u r R f :=
  ⟨h.int.mono_set (Ioc_subset_Ioc_right hr),
    h.units.filter_mono (ae_mono (Measure.restrict_mono_set volume (Ioc_subset_Ioc_right hr)))⟩

omit m in
lemma SpanRate.abs (h : SpanRate w k t u v R f) (hk : 0 < k) (ht : 0 ≤ t) :
    SpanRate w k t u v (fun p => |R p|) (fun x => |f x|) := by
  refine ⟨h.int.abs,?_⟩
  filter_upwards [h.units] with r hr
  rw [← hr,abs_mul,abs_of_pos (clock_gap hk ht r)]

omit m in
lemma SpanRate.active (h : SpanRate w k t u v R f) (hk : 0 < k) (ht : 0 ≤ t) (he : τ w = θ v) :
    SpanRate w k t u v D₀ f := by
  refine ⟨h.int,?_⟩
  filter_upwards [h.units,ae_restrict_mem measurableSet_Ioc] with r hr hu
  have hs := age_monotone hk ht
  simpa only [withinSpan,he,hs hu.1,hs.monotone hu.2,and_self,ite_true] using hr

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.clock_gap
#print axioms StableHeat.Growth.Sampling.Quadratic.inverse_age
#print axioms StableHeat.Growth.Sampling.Quadratic.SpanRate.part
#print axioms StableHeat.Growth.Sampling.Quadratic.SpanRate.abs
#print axioms StableHeat.Growth.Sampling.Quadratic.SpanRate.active

