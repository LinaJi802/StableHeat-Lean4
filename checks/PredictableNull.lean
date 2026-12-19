import checks.PreviousState

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}
variable {τ : ℕ → Ω → ℝ} {n : ℕ} {w₀ : Ω}
open Joint Paper


lemma held_at_marks {S : Set (ℝ × Ω)} (hS : MeasurableSet[pred ℱ] S)
    (hp : ∀ᵐ w ∂P, ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) T), (t,w) ∈ S)
    (N : Noise a P ℱ) :
    ∀ᵐ w ∂P, ∀ p : Mark, p.1 ≤ T → N.N w {p} ≠ 0 → (p.1,w) ∈ S := by
  let Q : Set (Ω × Mark) := {q | q.2.1 ≤ T ∧ (q.2.1,q.1) ∉ S}
  have hQ : MeasurableSet[predict ℱ] Q := by
    let _ := predict ℱ
    exact (measurableSet_le (predict_mark ℱ).fst measurable_const).inter
      (predict_time ℱ hS.compl)
  have h0 : P.prod (intensity a) Q = 0 := by
    have hm := predict_le ℱ _ hQ
    suffices hh : ∀ᵐ q ∂P.prod (intensity a), q ∈ Qᶜ by
      simpa only [ae_iff,mem_compl_iff,not_not,ofPred_mem_eq] using hh
    refine (Measure.ae_prod_iff_ae_ae hm.compl).mpr ?_
    filter_upwards [hp] with w hw
    refine (Measure.ae_prod_iff_ae_ae (measurable_prodMk_left hm.compl)).mpr ?_
    rw [ae_restrict_iff' measurableSet_Ioc] at hw
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [hw] with t ht he
    exact ae_of_all _ fun _ hc => hc.2 (ht ⟨he,hc.1⟩)
  filter_upwards [N.avoids hQ h0] with w hw p ht hn
  by_contra he
  exact hn (measure_mono_null
    (singleton_subset_iff.mpr (show p ∈ Prod.mk w ⁻¹' Q from ⟨ht,he⟩)) hw)

lemma ext_rat {m₁ m₂ : Measure ℝ} [IsFiniteMeasure m₁]
    (he : ∀ i : ℚ, m₁ (Iio (i:ℝ)) = m₂ (Iio (i:ℝ))) : m₁ = m₂ := by
  refine Measure.ext_of_generateFrom_of_iUnion _ (fun n => Iio (n:ℝ))
    Real.borel_eq_generateFrom_Iio_rat ?_ ?_ ?_ (fun _ => measure_ne_top _ _) ?_
  · intro s hs t ht _
    simp only [mem_iUnion,mem_singleton_iff] at hs ht ⊢
    obtain ⟨i,rfl⟩ := hs
    obtain ⟨j,rfl⟩ := ht
    exact ⟨min i j,by simp [Iio_inter_Iio]⟩
  · exact eq_univ_of_forall fun x => mem_iUnion.mpr (exists_nat_gt x)
  · exact fun n => mem_iUnion.mpr ⟨(n:ℚ),by simp⟩
  · intro s hs
    simp only [mem_iUnion,mem_singleton_iff] at hs
    obtain ⟨i,rfl⟩ := hs
    exact he i

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.held_at_marks
#print axioms StableHeat.Growth.Sampling.ext_rat

