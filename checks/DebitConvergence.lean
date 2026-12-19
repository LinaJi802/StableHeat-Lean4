import checks.LocalGapProcess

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

variable {E : Fee Ω} {δ : ℝ} {w₀ : Ω} {p : Mark} {σ τ : Ω → ℝ}


variable {ρ' : Ω × Mark → ℝ≥0∞}

variable {ε : ℝ} {Q' : Measure Ω}

variable {Dₙ : ℕ → Fee Ω}

lemma after_int (hd : MarkReal ℱ D) (hi : Integrable D (roll Q a 0 T)) (s) :
    Integrable (after s D) (roll Q a 0 T) := by
  refine hi.mono (after_mark hd s).meas.aestronglyMeasurable (ae_of_all _ fun q => ?_)
  unfold after
  split
  · exact le_rfl
  rw [norm_zero]
  exact norm_nonneg _

theorem debit_converges [SFinite Q] (hi : ∀ n, Integrable (Dₙ n) (roll Q a 0 T))
    (hh : Integrable H (roll Q a 0 T))
    (hd : ∀ n, ∀ᵐ q ∂roll Q a 0 T, |Dₙ n q - D q| ≤ H q)
    (he : ∀ᵐ q ∂roll Q a 0 T, ∀ᶠ n in atTop, Dₙ n q = D q) :
    ∀ᵐ w ∂Q, Tendsto (fun n => debit a T (Dₙ n) w) atTop (𝓝 (debit a T D w)) := by
  have hB : Integrable (fun q => 2 * H q + |Dₙ 0 q|) (roll Q a 0 T) :=
    (hh.const_mul 2).add (hi 0).abs
  have hb (n) : ∀ᵐ q ∂roll Q a 0 T, ‖Dₙ n q‖ ≤ 2 * H q + |Dₙ 0 q| := by
    filter_upwards [hd n,hd 0] with q hn h₀
    rw [Real.norm_eq_abs]
    exact abs_le.mpr (by
      rcases abs_le.mp hn with ⟨h₁,h₂⟩
      rcases abs_le.mp h₀ with ⟨h₃,h₄⟩
      constructor <;> linarith [neg_le_abs (Dₙ 0 q),le_abs_self (Dₙ 0 q)])
  filter_upwards [ae_all_iff.mpr fun n => (hi n).prod_right_ae,hB.prod_right_ae,
    ae_all_iff.mpr fun n => Measure.ae_ae_of_ae_prod (hb n),Measure.ae_ae_of_ae_prod he]
    with w hw hH hB' hh'
  have hx : ∀ᵐ p ∂ticks a 0 T, Tendsto (fun n => Dₙ n (w,p)) atTop (𝓝 (D (w,p))) :=
    hh'.mono fun _ hp => tendsto_const_nhds.congr' (hp.mono fun _ h => h.symm)
  have hm := aemeasurable_of_tendsto_metrizable_ae atTop (fun n => (hw n).aemeasurable) hx
  have ht : Integrable (fun p => D (w,p)) (ticks a 0 T) := by
    apply hH.mono' hm.aestronglyMeasurable
    filter_upwards [ae_all_iff.mpr hB',hx] with p hp he'
    exact le_of_tendsto' he'.norm hp
  have hc := tendsto_integral_of_dominated_convergence _ (fun n => (hw n).aestronglyMeasurable)
    hH hB' hx
  have he' : (∫ p, D (w,p) ∂ticks a 0 T) = debit a T D w := integral_prod _ ht
  rw [he'] at hc
  apply hc.congr'
  filter_upwards with n
  exact integral_prod _ (hw n)

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.after_int
#print axioms StableHeat.Growth.Sampling.Quadratic.debit_converges

