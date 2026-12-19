import checks.TrueMultiplier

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

/-! A random measure whose history on each box is observable. We will use
the same conditioning argument for the counts and for deterministic intensity. -/
structure Reader (a : ℝ) (P : Measure Ω) (ℱ : Filtration ℝ m)
    (M : Ω → Measure Mark) : Prop where
  complete : ℱ.IsComplete P
  observable : ∀ {t D}, 0 ≤ t → Box a 0 t D → Measurable[ℱ t] fun w => M w D
  finite : ∀ {t D}, 0 ≤ t → Box a 0 t D → ∀ᵐ w ∂P, IsFiniteMeasure ((M w).restrict D)

def MarkTest (ℱ : Filtration ℝ m) (K : Ω × Mark → ℝ≥0∞) :=
  @Measurable ((ℝ × Ω) × (ℝ × ℝ)) ℝ≥0∞ ((pred ℱ).prod inferInstance) _
    (fun p => K (p.1.2,p.1.1,p.2))

lemma count_reader (N : Noise a P ℱ) : Reader a P ℱ N.N :=
  ⟨N.complete,fun ht hd => Counting.count_adapted N ht hd.measurable hd.time,
    fun ht hd => hd.ae_finite N le_rfl ht⟩

lemma intensity_reader (N : Noise a P ℱ) :
    Reader a P ℱ (fun _ => intensity a) := by
  refine ⟨N.complete,fun _ _ => measurable_const,fun _ hd => ae_of_all _ fun _ => ⟨?_⟩⟩
  simpa using hd.finite

namespace MarkTest

lemma predict_meas (hK : MarkTest ℱ K) : Measurable[predict ℱ] K := by
  let _ := predict ℱ
  let _ := pred ℱ
  unfold MarkTest at hK
  have h := hK.comp ((predict_time ℱ).prodMk (predict_mark ℱ).snd)
  exact h

lemma meas (hK : MarkTest ℱ K) : Measurable K :=
  hK.predict_meas.mono (predict_le ℱ) le_rfl

lemma capped (hK : MarkTest ℱ K) (t : ℝ) :
    @Measurable (Ω × Mark) ℝ≥0∞ ((ℱ t).prod inferInstance) _
      (fun q => K (q.1,min q.2.1 t,q.2.2)) := by
  unfold MarkTest at hK
  have hd := cut_meas ℱ t
  let _ := pred ℱ
  let _ := ℱ t
  have h := hK.comp ((hd.comp
    (measurable_fst.prodMk (measurable_snd (β := Mark)).fst)).prodMk measurable_snd.snd)
  exact h

lemma mul (hK : MarkTest ℱ K) (hF : MarkTest ℱ F) : MarkTest ℱ fun q => K q * F q := by
  let _ := pred ℱ
  exact Measurable.mul hK hF

lemma truncate (hK : MarkTest ℱ K) (b : ℝ≥0∞) :
    MarkTest ℱ fun q => min (K q) b := by
  let _ := pred ℱ
  exact Measurable.min hK measurable_const

end MarkTest

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.count_reader
#print axioms StableHeat.Growth.Sampling.intensity_reader
#print axioms StableHeat.Growth.Sampling.MarkTest.predict_meas
#print axioms StableHeat.Growth.Sampling.MarkTest.capped

