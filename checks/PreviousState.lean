import checks.PredictableState

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}
variable {τ : ℕ → Ω → ℝ} {n : ℕ} {w₀ : Ω}
open Joint Paper

theorem no_mark (N : Noise a P ℱ) :
    ∀ᵐ w ∂P, ∀ᵐ t : ℝ ∂volume, ∀ p : Mark, p.1 = t → N.N w {p} = 0 := by
  filter_upwards [(Counting.toRain N).reads] with w hw
  have hν : SFinite (N.N w) := by
    change Cloud.N ((Counting.toRain N).config w) = N.N w at hw
    rw [← hw]
    infer_instance
  have hc : {t : ℝ | 0 < N.N w {p | p.1 = t}}.Countable :=
    Measure.countable_meas_level_set_pos measurable_fst
  filter_upwards [hc.ae_notMem volume] with t ht p hp
  have hs : N.N w {q | q.1 = t} = 0 := nonpos_iff_eq_zero.mp (not_lt.mp ht)
  exact measure_mono_null (singleton_subset_iff.mpr hp) hs

lemma prior_ae (H : Segment N μ X u T) (hT : 0 ≤ T) :
    ∀ᵐ w ∂P, ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) T), preState X (t,w) = X t w := by
  filter_upwards [H.cadlag,no_mark N,segment_off_atoms H hT] with w hw he ho
  filter_upwards [ae_restrict_of_ae he,ae_restrict_mem measurableSet_Ioc] with t ht hs
  rw [pre_eq hw hs.1,← ho t hs ht]

lemma pre_represents (H : Segment N μ X u T) (hT : 0 ≤ T) :
    ∀ᵐ w ∂P, ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) T),
      Represents (preState X (t,w)) (u t w) := by
  filter_upwards [prior_ae H hT,Measure.ae_ae_of_ae_prod (H.slices le_rfl)] with w hw he
  filter_upwards [hw,he] with t ht hs
  rw [ht]
  exact hs

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.no_mark
#print axioms StableHeat.Growth.Sampling.prior_ae
#print axioms StableHeat.Growth.Sampling.pre_represents

