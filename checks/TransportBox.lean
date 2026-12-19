import checks.TallyTruncation

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q Q' : Measure Ω} 
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω}
  {M : Ω → Measure Mark} {D₀ : Set Mark} {K F : Ω × Mark → ℝ≥0∞}
  {B : ℝ≥0∞} {A : Set Ω} {Z : ℝ → Ω → ℝ≥0∞} {n j : ℕ}
open Joint

/-- Conditioning at genuine random points. Arbitrary nonnegative tests
are allowed, including those with an infinite integral. -/
theorem box_transfer (RR : Reader a P ℱ M) (Lw : PastLaw Q Q' ℱ t Z)
    (hq : Q ≪ P) (hd : Box a 0 t D₀) (hc : ∫⁻ w, M w D₀ ∂Q ≠ ∞) (hK : MarkTest ℱ K) :
    AEMeasurable (tally M D₀ (jumpWeight Z K)) Q ∧
    (∫⁻ w, tally M D₀ (jumpWeight Z K) w ∂Q) = ∫⁻ w, tally M D₀ K w ∂Q' := by
  have h (n : ℕ) := bounded_transfer (K := limitTest K n) RR Lw hq hd hc
    (hK.truncate n) (ENNReal.natCast_lt_top n) (fun _ => min_le_right _ _)
  have hl := sup_jump_tally Lw hd hK M
  have hr : (fun w => ⨆ n, tally M D₀ (limitTest K n) w) = tally M D₀ K :=
    funext (sup_tally hK M D₀)
  have hm (n) := (RR.adapted Lw.time hd (K := limitTest K n)
    (hK.truncate n)).mono (ℱ.le _) le_rfl
  refine ⟨(AEMeasurable.iSup (fun n => (h n).1)).congr hl,?_⟩
  rw [← lintegral_congr_ae hl,lintegral_iSup' (fun n => (h n).1)
    (ae_of_all _ fun _ _ _ hij => tally_mono M D₀ (weight_mono Z K) hij _),
    ← hr,lintegral_iSup hm (tally_mono M D₀ (limitTest_mono K))]
  exact iSup_congr fun n => (h n).2

lemma count_total [IsProbabilityMeasure P] (N : Noise a P ℱ) (ht : 0 ≤ t) (hd : Box a 0 t D₀) :
    (∫⁻ w, N.N w D₀ ∂P) = intensity a D₀ := by
  have hm : Measurable[predict ℱ] (fun _ : Ω × Mark => (1:ℝ≥0∞)) := measurable_const
  have hv := (window_compensation N le_rfl ht hd hm).2
  rw [lintegral_prod _ measurable_const.aemeasurable] at hv
  simpa [rawWindow] using hv

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.box_transfer
#print axioms StableHeat.Growth.Sampling.count_total

