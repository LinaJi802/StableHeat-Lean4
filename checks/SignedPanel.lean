import checks.FourMeans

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

def lossPart (D : Fee Ω) (q : Ω × Mark) := max (-D q) 0

omit m in
lemma split_norm (D : Fee Ω) (q : Ω × Mark) : ‖D q‖ = D q + 2*lossPart D q := by
  unfold lossPart
  rw [Real.norm_eq_abs]
  rcases le_total 0 (D q) with h|h
  · rw [abs_of_nonneg h,max_eq_right (neg_nonpos.mpr h)]
    ring
  rw [abs_of_nonpos h,max_eq_left (neg_nonneg.mpr h)]
  ring

omit m in
lemma norm_panel {w : Ω}
    (hi : Integrable (panel D (w,s)) (marks a)) :
    (∫ y, ‖panel D (w,s) y‖ ∂marks a) =
      pace a D (w,s) + 2*pace a (lossPart D) (w,s) := by
  have hv : Integrable (panel (lossPart D) (w,s)) (marks a) := hi.neg.pos_part
  unfold pace
  rw [← integral_const_mul,← integral_add hi (hv.const_mul 2)]
  exact integral_congr_ae (ae_of_all _ fun y => split_norm D (w,s,y))

lemma pace_meas (a : ℝ) (hm : Measurable D) : Measurable (pace a D) :=
  ((hm.comp MeasurableEquiv.prodAssoc.measurable).stronglyMeasurable.integral_prod_right'
    (ν := marks a)).measurable

lemma signed_section {w : Ω}
    (hi : ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) T), Integrable (panel D (w,s)) (marks a))
    (hl : IntegrableOn (fun s => pace a D (w,s)) (Ioc (0:ℝ) T))
    (hv : IntegrableOn (fun s => pace a (lossPart D) (w,s)) (Ioc (0:ℝ) T))
    (hm : Measurable D) :
    Integrable (fun p => D (w,p)) (ticks a 0 T) ∧
    (∫ p, ‖D (w,p)‖ ∂ticks a 0 T) = debit a T D w + 2*debit a T (lossPart D) w := by
  have he : (fun s => ∫ y, ‖D (w,s,y)‖ ∂marks a) =ᵐ[volume.restrict (Ioc (0:ℝ) T)]
      (fun s => pace a D (w,s) + 2*pace a (lossPart D) (w,s)) :=
    hi.mono fun _ h => norm_panel h
  have hh : Measurable (fun p => D (w,p)) := hm.comp (measurable_const.prodMk measurable_id')
  have hg : Integrable (fun p => D (w,p)) (ticks a 0 T) :=
    (integrable_prod_iff hh.aestronglyMeasurable).mpr
      ⟨hi,(Integrable.add hl (Integrable.const_mul hv 2)).congr he.symm⟩
  refine ⟨hg,(integral_prod _ hg.norm).trans ((integral_congr_ae he).trans ?_)⟩
  rw [integral_add hl (Integrable.const_mul hv 2),integral_const_mul]
  rfl

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.split_norm
#print axioms StableHeat.Growth.Sampling.Quadratic.norm_panel
#print axioms StableHeat.Growth.Sampling.Quadratic.pace_meas
#print axioms StableHeat.Growth.Sampling.Quadratic.signed_section

