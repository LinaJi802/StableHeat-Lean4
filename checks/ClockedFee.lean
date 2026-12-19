import checks.ClockInterval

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

variable {w : Ω} {h : ℝ} {f g : ℝ → ℝ}

/-- A time-and-mark fee and its rate per unit of logarithmic time. -/
structure FeeOn (w : Ω) (a h t u v : ℝ) (D : Fee Ω) (f : ℝ → ℝ) : Prop where
  int : IntegrableOn f (Ioc u v)
  panel : ∀ᵐ r ∂volume.restrict (Ioc u v),
    Integrable (Quadratic.panel D (w,age h t r)) (marks a) ∧
    (t+h-age h t r) * pace a D (w,age h t r) = f r

omit m in
lemma FeeOn.physics (hF : FeeOn w a h t u v D f) (hh : 0 < h) (ht : 0 ≤ t) :
    IntegrableOn (fun x => pace a D (w,x)) (Ioc (age h t u) (age h t v)) ∧
    (∫ r in Ioc (age h t u) (age h t v), pace a D (w,r)) = ∫ r in Ioc u v, f r :=
  age_fees hh ht (hF.panel.mono fun _ hr => hr.2) hF.int

omit m in
lemma pace_after (s a : ℝ) (D : Fee Ω) (w : Ω) :
    (fun r => pace a (after s D) (w,r)) = (Ioi s).indicator (fun r => pace a D (w,r)) := by
  funext r
  by_cases h : s < r <;> simp [pace,panel,after,h,indicator,mem_Ioi]

omit m in
lemma pace_band (s a : ℝ) (τ : Ω → ℝ) (D : Fee Ω) (w : Ω) :
    (fun r => pace a (onBand s τ D) (w,r)) =
      (Ioc s (τ w)).indicator (fun r => pace a D (w,r)) := by
  funext r
  rw [onBand,pace_cut,congrFun (pace_after s a D w) r]
  by_cases h : s < r <;> by_cases h' : r ≤ τ w <;> simp [indicator,mem_Ioc,h,h']

omit m in
lemma FeeOn.amount (hF : FeeOn w a h t u v D f) (hh : 0 < h) (ht : 0 ≤ t)
    (hu : 0 ≤ u) :
    built (pace a (after (age h t u) D)) (age h t v) w = ∫ r in Ioc u v, f r := by
  have h₀ : 0 ≤ age h t u := (span_endpoints hh ht).2.1 ▸ (age_monotone hh ht).monotone hu
  have hp : Ioc (0:ℝ) (age h t v) ∩ Ioi (age h t u) = Ioc (age h t u) (age h t v) := by
    ext r
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h₀.trans_lt h.1,h.2⟩,h.1⟩⟩
  unfold built
  rw [pace_after,setIntegral_indicator measurableSet_Ioi,hp]
  exact (hF.physics hh ht).2

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.FeeOn.physics
#print axioms StableHeat.Growth.Sampling.Quadratic.pace_after
#print axioms StableHeat.Growth.Sampling.Quadratic.pace_band
#print axioms StableHeat.Growth.Sampling.Quadratic.FeeOn.amount

