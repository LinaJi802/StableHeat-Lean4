import checks.RoundedSample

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

variable (hc : Cutoff ℱ T τ) (hx : Trace Q ℱ T X X₀)

/-- A version evaluated along countably many deterministic dates. -/
def hit (T : ℝ) (τ : Ω → ℝ) (X : Track Ω) (w : Ω) :=
  liminf (fun n => X (upperTime n 0 T (τ w)) w) atTop

lemma upper_converges (hst : s ≤ t) (v) :
    Tendsto (fun n => upperTime n s t v) atTop
      (𝓝[Icc (max s (min t v)) t] (max s (min t v))) := by
  obtain ⟨h,h'⟩ := tendsto_nhdsWithin_iff.mp (upper_limit hst v)
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨h,h'.mono fun n hn => ⟨hn,(upper_mem n hst v).2⟩⟩

include hc hx

lemma hit_eq : ∀ᵐ w ∂Q, hit T τ X w = X (τ w) w := by
  filter_upwards [hx.right] with w hw
  have hl := upper_converges hc.time (τ w)
  rw [min_eq_right (hc.range w).2,max_eq_right (hc.range w).1] at hl
  exact ((hw _ (hc.range w)).comp hl).liminf_eq

lemma hit_known (r : ℝ) :
    Measurable[ℱ r] (fun w => if τ w < r then hit T τ X w else 0) := by
  have hm := Measurable.liminf
    (fun n => rounded_seen hc hx r le_rfl hc.time le_rfl n)
  convert Measurable.ite (hc.lt r) hm (measurable_const (a := (0 : ℝ))) using 1
  funext w
  split
  next h =>
    have hl := tendsto_nhdsWithin_iff.mp (upper_limit hc.time (τ w)) |>.1
    rw [min_eq_right (hc.range w).2,max_eq_right (hc.range w).1] at hl
    apply liminf_congr
    filter_upwards [hl.eventually (gt_mem_nhds h)] with n hn
    exact (ite_eq_left (le_of_lt hn)).symm
  · rfl
  · exact fun _ => inferInstance

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.hit_eq
#print axioms StableHeat.Growth.Sampling.Quadratic.hit_known

