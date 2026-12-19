import checks.PredictableIntegral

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
variable {U U₀ M M₀ : Track Ω} {E : Fee Ω}

variable {Q' : Measure Ω} {ρ' : Ω × Mark → ℝ≥0∞} {Z : ℝ → Ω → ℝ≥0∞}
  {Z₀ : Track Ω} {p : Mark} {F₀ : Ω × Mark → ℝ≥0∞}

lemma signed_density {S : Type*} [MeasurableSpace S] {R R' : Measure S} {f g : S → ℝ}
    (h : ∀ k : ℝ → ℝ, Measurable k → (∫⁻ w, ENNReal.ofReal (k (g w)) ∂R') =
      ∫⁻ w, ENNReal.ofReal (f w) * ENNReal.ofReal (k (g w)) ∂R)
    (hn : 0 ≤ᵐ[R] f) (hg : Measurable g) (hi : Integrable (fun w => f w * g w) R) :
    Integrable g R' ∧ (∫ w, g w ∂R') = ∫ w, f w * g w ∂R := by
  have hh (k : ℝ → ℝ) (hk : Measurable k)
      (he : ∀ x ≥ 0, ∀ y, k (x*y) = x * k y) :
      (∫⁻ w, ENNReal.ofReal (k (g w)) ∂R') =
        ∫⁻ w, ENNReal.ofReal (k (f w * g w)) ∂R := by
    rw [h _ hk]
    apply lintegral_congr_ae
    filter_upwards [hn] with w hw
    change 0 ≤ f w at hw
    rw [he _ hw,ENNReal.ofReal_mul hw]
  have hg' : Integrable g R' := by
    refine ⟨hg.aestronglyMeasurable,(hasFiniteIntegral_iff_norm g).mpr ?_⟩
    rw [hh (fun x => ‖x‖) measurable_id'.norm
      (fun x hx y => by rw [norm_mul,Real.norm_eq_abs x,abs_of_nonneg hx])]
    exact (hasFiniteIntegral_iff_norm _).mp hi.2
  refine ⟨hg',?_⟩
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hg',
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi,
    hh (fun x => x) measurable_id' (fun _ _ _ => rfl),
    hh (fun x => -x) measurable_id'.neg (fun _ _ _ => (mul_neg ..).symm)]

lemma history_real [IsFiniteMeasure Q] [IsFiniteMeasure Q']
    (Lw : PastLaw Q Q' ℱ T (high L)) (hl : Trace Q ℱ T L L₀) (hs : 0 ≤ s) (ht : t ≤ T)
    (hn : 0 ≤ᵐ[roll Q a s t] pastValue L₀) (hg : MarkReal ℱ G)
    (hi : Integrable (fun q => pastValue L₀ q * G q) (roll Q a s t)) :
    Integrable G (roll Q' a s t) ∧
    (∫ q, G q ∂roll Q' a s t) = ∫ q, pastValue L₀ q * G q ∂roll Q a s t :=
  signed_density (fun _ hk => roll_density Lw hl hs ht (hg.unary hk).ofReal a) hn hg.meas hi

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.signed_density
#print axioms StableHeat.Growth.Sampling.Quadratic.history_real

