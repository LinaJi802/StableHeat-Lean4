import checks.PartitionTally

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

lemma later_meas (Z : ℝ → Ω → ℝ≥0∞) (t : ℝ) (j : ℕ) (hK : MarkTest ℱ K) (w : Ω) :
    Measurable fun p => laterWeight Z t j K (w,p) :=
  (Round.sample (Y := fun n _ => Z (look t n) w)
    ((Round.midx j).comp measurable_fst) (fun _ => measurable_const)).mul
      (hK.meas.comp measurable_prodMk_left)

omit m in
lemma tally_bound {w : Ω} (ht : 0 ≤ t)
    (hZ : ∀ s ∈ Icc (0:ℝ) t, Z s w ≤ B) {B' : ℝ≥0∞} (hb : ∀ q, K q ≤ B')
    (j : ℕ) (M : Ω → Measure Mark) :
    tally M D₀ (laterWeight Z t j K) w ≤ B * B' * M w D₀ := by
  refine (lintegral_mono (g := fun _ => B * B') fun p =>
    mul_le_mul' (hZ _ (look_range ht _)) (hb _)).trans ?_
  rw [lintegral_const,Measure.restrict_apply_univ]

lemma weight_limit (Lw : PastLaw Q Q' ℱ t Z)
    (hd : Box a 0 t D₀) (hK : MarkTest ℱ K)
    (hB : B < ∞) (hZ : ∀ᵐ w ∂Q, ∀ s ∈ Icc (0:ℝ) t, Z s w ≤ B)
    {B' : ℝ≥0∞} (hB' : B' < ∞) (hb : ∀ q, K q ≤ B')
    (hf : ∀ᵐ w ∂Q, IsFiniteMeasure ((M w).restrict D₀)) :
    ∀ᵐ w ∂Q, Tendsto (fun j => tally M D₀ (laterWeight Z t j K) w)
      atTop (𝓝 (tally M D₀ (jumpWeight Z K) w)) := by
  filter_upwards [hf,hZ,Lw.right] with w hw h1 h2
  refine tendsto_lintegral_of_dominated_convergence
    (fun _ => B * B') (fun j => later_meas Z t j hK w) ?_ ?_ ?_
  · exact fun j => ae_of_all _ fun p =>
      mul_le_mul' (h1 _ (look_range Lw.time _)) (hb _)
  · rw [lintegral_const]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hB.ne hB'.ne) (measure_ne_top _ _)
  · filter_upwards [ae_restrict_mem hd.measurable] with p hp
    exact ENNReal.Tendsto.mul_const (h2 p.1 (hd.time _ hp))
      (.inr ((hb (w,p)).trans_lt hB').ne)

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.later_meas
#print axioms StableHeat.Growth.Sampling.tally_bound
#print axioms StableHeat.Growth.Sampling.weight_limit

