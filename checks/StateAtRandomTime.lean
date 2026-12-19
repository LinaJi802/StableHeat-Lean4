import checks.ConditionalDiscount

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


open StableHeat.Loeb
open scoped BoundedContinuousFunction

/-- Reading the state at any bounded, known time uses only adaptedness,
right continuity and completeness under the original probability law. -/
theorem sampled_state_meas {U : Path Ω} {ξ : Density Ω} {μ : State}
    (h : Segment N μ U ξ 1) (ht : 0 ≤ t)
    (hr : Measurable[ℱ t] τ) (hb : ∀ w, τ w ∈ Icc 0 t) :
    Measurable[ℱ t] (fun w => U (τ w) w) := by
  let _ := N.complete
  suffices hh : ∀ f : ℝ →ᵇ ℝ, Measurable[ℱ t] (fun w => readTest f (U (τ w) w)) by
    let _ := ℱ t
    exact measure_meas hh
  intro f
  apply measurable_lim (ℱ := ℱ) (P := P) (fun k => h.sampled (meval f) ht hr k
    (show -1 ≤ t by linarith) le_rfl)
  filter_upwards [h.cadlag] with w hw
  have hc := (isRightContinuous_iff_continuousWithinAt_Ici.mp hw.isRightContinuous (τ w)).tendsto
  have he := (converges (s := -1) (t := t) (r := τ w)
    ⟨by linarith [(hb w).1],(hb w).2⟩).2
  have hi := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp (hc.comp he) f
  rw [max_eq_left (hb w).1] at hi
  exact hi

lemma Cutoff.read_min (h : Cutoff ℱ T τ) (t) :
    Measurable[ℱ t] (fun w => min t (τ w)) := by
  apply measurable_of_Iic
  intro r
  by_cases hr : t ≤ r
  · have e : (fun w => min t (τ w)) ⁻¹' Iic r = univ :=
      eq_univ_of_forall fun w => (min_le_left _ _).trans hr
    rw [e]; exact MeasurableSet.univ
  · have e := ℱ.mono (lt_of_not_ge hr).le _ (h.le r)
    simpa only [preimage_ofPred_eq,Iic,min_le_iff,hr,false_or] using e

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.sampled_state_meas
#print axioms StableHeat.Growth.Sampling.Quadratic.Cutoff.read_min

