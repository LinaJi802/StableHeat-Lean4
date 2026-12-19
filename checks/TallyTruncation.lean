import checks.BoundedTransfer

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

def limitTest (K : Ω × Mark → ℝ≥0∞) (n : ℕ) (q : Ω × Mark) := min (K q) (n:ℝ≥0∞)

omit m in
lemma limitTest_mono (K : Ω × Mark → ℝ≥0∞) : Monotone (limitTest K) :=
  fun _ _ h _ => min_le_min le_rfl (Nat.cast_le.mpr h)

omit m in
lemma tally_mono (M : Ω → Measure Mark) (D₀ : Set Mark) {F : ℕ → Ω × Mark → ℝ≥0∞}
    (h : Monotone F) : Monotone (fun n => tally M D₀ (F n)) :=
  fun _ _ hij _ => lintegral_mono fun _ => h hij _

omit m in
lemma weight_mono (Z : ℝ → Ω → ℝ≥0∞) (K : Ω × Mark → ℝ≥0∞) :
    Monotone fun n => jumpWeight Z (limitTest K n) :=
  fun _ _ h _ => mul_le_mul' le_rfl (limitTest_mono K h _)

lemma sup_tally (hK : MarkTest ℱ K) (M : Ω → Measure Mark) (D₀ : Set Mark) (w : Ω) :
    (⨆ n, tally M D₀ (limitTest K n) w) = tally M D₀ K w := by
  unfold tally
  rw [← lintegral_iSup (f := fun n p => limitTest K n (w,p))
    (fun n => (hK.truncate n).meas.comp measurable_prodMk_left)
    (fun _ _ h _ => limitTest_mono K h _)]
  exact lintegral_congr fun _ => sup_truncation _

lemma sup_jump_tally (Lw : PastLaw Q Q' ℱ t Z) (hd : Box a 0 t D₀)
    (hK : MarkTest ℱ K) (M : Ω → Measure Mark) :
    ∀ᵐ w ∂Q, (⨆ n, tally M D₀ (jumpWeight Z (limitTest K n)) w) =
      tally M D₀ (jumpWeight Z K) w := by
  filter_upwards [Lw.right] with w hw
  have hm : AEMeasurable (fun p : Mark => Z p.1 w) ((M w).restrict D₀) := by
    refine aemeasurable_of_tendsto_metrizable_ae atTop
      (f := fun j p => Z (look t (classify j p)) w) (fun j =>
        (Round.sample (Y := fun n _ => Z (look t n) w)
          ((Round.midx j).comp measurable_fst) (fun _ => measurable_const)).aemeasurable) ?_
    exact (ae_restrict_mem hd.measurable).mono fun _ hp => hw _ (hd.time _ hp)
  unfold tally
  rw [← lintegral_iSup' (f := fun n p => jumpWeight Z (limitTest K n) (w,p))
    (fun n => hm.mul ((hK.truncate n).meas.comp measurable_prodMk_left).aemeasurable)
    (ae_of_all _ fun _ _ _ h => weight_mono Z K h _)]
  refine lintegral_congr fun p => ?_
  simp only [jumpWeight,limitTest,← ENNReal.mul_iSup,sup_truncation]

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.sup_tally
#print axioms StableHeat.Growth.Sampling.sup_jump_tally

