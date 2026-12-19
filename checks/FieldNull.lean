import checks.DensityAtMark

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}
variable {τ : ℕ → Ω → ℝ} {n : ℕ} {w₀ : Ω}
open Joint Paper

variable {S : Set ((ℝ × Ω) × ℝ)}

lemma fields_at_marks (N : Noise a P ℱ)
    (hS : @MeasurableSet _ ((pred ℱ).prod inferInstance) S)
    (hp : ∀ᵐ w ∂P, ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) T), ∀ᵐ y ∂volume, ((t,w),y) ∈ S) :
    ∀ᵐ w ∂P, ∀ p : Mark, p.1 ≤ T → N.N w {p} ≠ 0 →
      (∀ᵐ y ∂volume, ((p.1,w),y) ∈ S) ∧ ((p.1,w),p.2.1) ∈ S := by
  let B := {q : ℝ × Ω | ∀ᵐ y ∂volume, (q,y) ∈ S}
  have hB : MeasurableSet[pred ℱ] B := by
    let _ := pred ℱ
    exact measurableSet_eq_fun (measurable_measure_prodMk_left (ν := volume) hS.compl)
      measurable_const
  let Q : Set (Ω × Mark) := {q | q.2.1 ≤ T ∧ ((q.2.1,q.1),q.2.2.1) ∉ S}
  have hQ : MeasurableSet[predict ℱ] Q := by
    let _ := predict ℱ
    let _ := pred ℱ
    exact (measurableSet_le (predict_mark ℱ).fst measurable_const).inter
      (((predict_time ℱ).prodMk (predict_mark ℱ).snd.fst) hS.compl)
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
    by_cases h : t ≤ T
    · exact (Measure.quasiMeasurePreserving_fst.ae (ht ⟨he,h⟩)).mono
        fun _ hy hc => hc.2 hy
    exact ae_of_all _ fun _ hc => h hc.1
  filter_upwards [N.avoids hQ h0,held_at_marks hB hp N] with w hw hu p ht hn
  refine ⟨hu p ht hn,?_⟩
  by_contra he
  exact hn (measure_mono_null
    (singleton_subset_iff.mpr (show p ∈ Prod.mk w ⁻¹' Q from ⟨ht,he⟩)) hw)

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.fields_at_marks

