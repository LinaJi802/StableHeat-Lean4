import checks.ReciprocalBounds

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

variable {f f' F₁ F₂ : ℝ → ℝ} {δ ε : ℝ}

lemma log_ext (hd : 0 < δ) :
    Extension δ log (fun x => 1/x) (floorLog (δ/2)) (floorSlope (δ/2)) := by
  have he := half_pos hd
  refine ⟨Real.measurable_log,floorLog_cont he,floorSlope_cont he,?_,3/(δ/2)^2,(2/(δ/2))^2,?_⟩
  · intro x hx
    simp [floorLog,floorSlope,max_eq_right ((half_le_self hd.le).trans hx)]
  exact fun x hx y => floor_taylor he (by linarith : 2*(δ/2) ≤ x) y

lemma inverse_ext (hd : 0 < δ) :
    Extension δ (fun x => 1/x) invSlope (floorInv (δ/2)) (invAt (δ/2)) := by
  have he := half_pos hd
  have hh (x : ℝ) : max (δ/2) x ≠ 0 := (he.trans_le (le_max_left _ x)).ne'
  refine ⟨by fun_prop,continuous_const.div (continuous_const.max continuous_id) hh,?_,?_,2/(δ/2)^3,1/(δ/2)^4,?_⟩
  · exact (continuous_const.div ((continuous_const.max continuous_id).pow 2)
      (fun x => pow_ne_zero _ (hh x))).neg
  · intro x hx
    simp [floorInv,invAt,max_eq_right ((half_le_self hd.le).trans hx)]
  exact fun x hx y => inverse_taylor he (by linarith : 2*(δ/2) ≤ x) y

variable [IsProbabilityMeasure P] [IsFiniteMeasure Q]
  (hx : StoppedLaw Q N T ρ τ X X₀ D J) (C₀ : Balance N Q T ρ)

include C₀ hx in
lemma StoppedLaw.logarithm (hd : 0 < δ) (hl : FloorBefore Q τ X δ) :
    StoppedLaw Q N T ρ τ (act log X) (act log X₀)
      (ruleOffset (fun x => 1/x) X₀ D) (diffStep log X₀ J) :=
  hx.extension C₀ (log_ext hd) hl

include C₀ hx in
lemma StoppedLaw.inverse (hd : 0 < δ) (hl : FloorBefore Q τ X δ) :
    StoppedLaw Q N T ρ τ (act (fun x => 1/x) X) (act (fun x => 1/x) X₀)
      (ruleOffset invSlope X₀ D) (diffStep (fun x => 1/x) X₀ J) :=
  hx.extension C₀ (inverse_ext hd) hl

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.log_ext
#print axioms StableHeat.Growth.Sampling.Quadratic.inverse_ext
#print axioms StableHeat.Growth.Sampling.Quadratic.StoppedLaw.logarithm
#print axioms StableHeat.Growth.Sampling.Quadratic.StoppedLaw.inverse

