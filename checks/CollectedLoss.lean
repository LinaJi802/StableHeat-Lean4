import checks.SumOverTimes

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson Growth.Sampling.Quadratic
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {s t r l T ε K C : ℝ} {U V : Track Ω} {W : Ω → ℝ} {A : Set Ω}
open Growth.Sampling Grid
variable {a b c d : ℝ} {N : Noise a P ℱ} {F G : Edges Ω} {D J : Fee Ω} {q : ℕ → ℝ}

theorem collection_int (ht : 0 ≤ t)
    (hm : MarkReal ℱ D) (hd : ∀ z, 0 ≤ D z) (hi : Integrable D (roll P a 0 t))
    (N : Noise a P ℱ) :
    (∀ᵐ w ∂P, FiniteTotal N D t w) ∧ Integrable (collected N D t) P := by
  have hb := first_balance N ht
  have hi' : Integrable (impulse (1 : Ω × Mark → ℝ≥0∞) D) (roll P a 0 t) := by
    rw [show impulse (1 : Ω × Mark → ℝ≥0∞) D = D by funext z; simp [impulse]]
    exact hi
  have hf := finite_receipts hb (fun _ => ENNReal.one_ne_top) hm hd hi'
  refine ⟨hf,((receipts_meas N hm t).mono (ℱ.le _) le_rfl).ennreal_toReal.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun w => ENNReal.toReal_nonneg)).mpr ?_⟩
  have he := interval_balance hb (le_refl (0:ℝ)) le_rfl hm.ofReal
  simp only [Pi.one_apply,one_mul] at he
  change (∫⁻ w, ENNReal.ofReal (collected N D t w) ∂P) < ∞
  exact (lintegral_congr_ae (hf.mono fun _ h => h.ofReal (le_refl t))).trans_lt
    (he.trans_lt ((hasFiniteIntegral_iff_ofReal (ae_of_all _ hd)).mp hi.hasFiniteIntegral))

lemma bill_indicator (hA : MeasurableSet[ℱ s] A) (D : Fee Ω) (a t : ℝ) :
    bill P a s t (A.indicator fun _ => 1) D = ∫ z, D z ∂roll (P.restrict A) a s t := by
  have ha := ℱ.le _ _ hA
  rw [bill,roll,roll,Measure.restrict_prod_eq_prod_univ,
    ← integral_indicator (ha.prod MeasurableSet.univ)]
  apply integral_congr_ae
  filter_upwards with z
  by_cases h : z.1 ∈ A <;> simp [h]

theorem collection_mean (hs : 0 ≤ s) (hst : s ≤ t) (hm : MarkReal ℱ D)
    (hd : ∀ z, 0 ≤ D z) (hi : Integrable D (roll P a 0 t)) (N : Noise a P ℱ)
    (hA : MeasurableSet[ℱ s] A) :
    (∫ w in A, collected N D t w ∂P) - (∫ w in A, collected N D s w ∂P) =
      bill P a s t (A.indicator fun _ => 1) D := by
  obtain ⟨hf,h₁⟩ := collection_int (hs.trans hst) hm hd hi N
  have h₂ := (collection_int hs hm hd (hi.mono_measure (roll_le P a le_rfl hst)) N).2
  have he := (counted hm hd hf).amount (first_balance N (hs.trans hst))
    (fun _ => ENNReal.one_ne_top) hs hst le_rfl hA
  simp only [impulse,Pi.one_apply,ENNReal.toReal_one,one_mul] at he
  have hn : ∀ᵐ w ∂P, 0 ≤ move (collected N D) w s t :=
    hf.mono fun _ h => sub_nonneg.mpr (h.increasing ⟨hs,hst⟩ ⟨hs.trans hst,le_rfl⟩ hst)
  rw [← integral_sub h₁.integrableOn h₂.integrableOn,bill_indicator hA]
  change (∫ w in A, move (collected N D) w s t ∂P) = _
  rw [integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae hn)
      (h₁.sub h₂).integrableOn.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hd) hm.meas.aestronglyMeasurable,he]

end Details

end Manuscript

#print axioms Manuscript.Details.collection_int
#print axioms Manuscript.Details.bill_indicator
#print axioms Manuscript.Details.collection_mean

