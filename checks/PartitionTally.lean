import checks.PastLaw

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

def laterWeight (Z : ℝ → Ω → ℝ≥0∞) (t : ℝ) (j : ℕ) (K : Ω × Mark → ℝ≥0∞)
    (q : Ω × Mark) := Z (look t (classify j q.2)) q.1 * K q

def jumpWeight (Z : ℝ → Ω → ℝ≥0∞) (K : Ω × Mark → ℝ≥0∞)
    (q : Ω × Mark) := Z q.2.1 q.1 * K q

omit m in
lemma tally_sum (hd : Box a 0 t D₀) (j : ℕ) (K : Ω × Mark → ℝ≥0∞) (M : Ω → Measure Mark)
    (w : Ω) : tally M D₀ K w = ∑' n, tally M (binSet D₀ j n) K w := by
  have he : D₀ = ⋃ n, binSet D₀ j n := by ext; simp [binSet]
  have hp : Pairwise (Function.onFun Disjoint (binSet D₀ j)) := by
    intro i k hik
    exact disjoint_left.mpr fun p hi hk =>
      hik ((show classify j p = i from hi.2).symm.trans hk.2)
  unfold tally
  conv_lhs => rw [he]
  exact lintegral_iUnion (fun n => (bin_box hd j n).measurable) hp _

lemma weight_sum (hd : Box a 0 t D₀) (j : ℕ) (hK : MarkTest ℱ K) (M : Ω → Measure Mark)
    (Z : ℝ → Ω → ℝ≥0∞) (w : Ω) :
    tally M D₀ (laterWeight Z t j K) w =
      ∑' n, Z (look t n) w * tally M (binSet D₀ j n) K w := by
  rw [tally_sum hd j]
  refine tsum_congr fun n => ?_
  unfold tally
  rw [← lintegral_const_mul _ (show Measurable (fun p => K (w,p)) from hK.meas.comp measurable_prodMk_left)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem (bin_box hd j n).measurable] with p hp
  have h : classify j p = n := hp.2
  simp only [laterWeight,h]

lemma weighted_parts (RR : Reader a P ℱ M) (Lw : PastLaw Q Q' ℱ t Z)
    (hd : Box a 0 t D₀) (j : ℕ) (hK : MarkTest ℱ K) :
    AEMeasurable (tally M D₀ (laterWeight Z t j K)) Q ∧
    (∫⁻ w, tally M D₀ (laterWeight Z t j K) w ∂Q) = ∫⁻ w, tally M D₀ K w ∂Q' := by
  have hs (n) := look_range Lw.time n
  have ha (n) := RR.adapted (hs n).1 (bin_box hd j n) hK
  have hm (n) := (ha n).mono (ℱ.le _) le_rfl
  have hu (n) : AEMeasurable (fun w => Z (look t n) w * tally M (binSet D₀ j n) K w) Q :=
    (Lw.sections _ (hs n)).mul (hm n).aemeasurable
  simp_rw [show tally M D₀ (laterWeight Z t j K) =
    (fun w => ∑' n, Z (look t n) w * tally M (binSet D₀ j n) K w) from
    funext (weight_sum hd j hK M Z)]
  refine ⟨AEMeasurable.tsum hu,?_⟩
  simp_rw [tally_sum hd j K M]
  rw [lintegral_tsum hu,lintegral_tsum fun n => (hm n).aemeasurable]
  exact tsum_congr fun n => (Lw.test (hs n) (ha n)).symm

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.tally_sum
#print axioms StableHeat.Growth.Sampling.weight_sum
#print axioms StableHeat.Growth.Sampling.weighted_parts

