import checks.TestAtStop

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

variable {w : Ω}
omit m in
lemma SectionInt.diff (hd : SectionInt a T D w) (he : SectionInt a T E w)
    (hh : ∀ᵐ p ∂ticks a 0 T, J (w,p) = D (w,p) - E (w,p)) :
    SectionInt a T J w ∧ debit a T J w = debit a T D w - debit a T E w := by
  have hi : ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) T),
      Integrable (panel J (w,s)) (marks a) ∧
      pace a J (w,s) = pace a D (w,s) - pace a E (w,s) := by
    filter_upwards [hd.1,he.1,Measure.ae_ae_of_ae_prod hh] with s h₁ h₂ h₃
    have hx : panel J (w,s) =ᵐ[marks a] fun y => panel D (w,s) y - panel E (w,s) y := h₃
    exact ⟨(h₁.sub h₂).congr hx.symm,(integral_congr_ae hx).trans (integral_sub h₁ h₂)⟩
  have hv : (fun s => pace a J (w,s)) =ᵐ[volume.restrict (Ioc (0:ℝ) T)]
      (fun s => pace a D (w,s) - pace a E (w,s)) := hi.mono fun _ h => h.2
  exact ⟨⟨hi.mono fun _ h => h.1,(Integrable.sub hd.2 he.2).congr hv.symm⟩,
    (integral_congr_ae hv).trans (integral_sub hd.2 he.2)⟩

omit m in
lemma SectionInt.scale (hd : SectionInt a T D w) (W : Ω → ℝ) :
    SectionInt a T (fun q => W q.1 * D q) w ∧
      debit a T (fun q => W q.1 * D q) w = W w * debit a T D w := by
  have he : (fun s => pace a (fun q => W q.1 * D q) (w,s)) =
      (fun s => W w * pace a D (w,s)) := funext fun s =>
    integral_const_mul (W w) (panel D (w,s)) (μ := marks a)
  refine ⟨⟨hd.1.mono fun _ h => h.const_mul (W w),?_⟩,?_⟩
  · rw [he]
    exact Integrable.const_mul hd.2 _
  unfold debit built
  rw [he,integral_const_mul]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.SectionInt.diff
#print axioms StableHeat.Growth.Sampling.Quadratic.SectionInt.scale

