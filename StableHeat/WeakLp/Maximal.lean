import StableHeat.WeakLp.Conditional
import StableHeat.WeakLp.Scale

/-! Existence of the càdlàg martingale integral and its weak maximal
estimate in terms of the cost evaluated at 4/v. -/
noncomputable section
namespace StableHeat.Poisson
open Set Real MeasureTheory Function Filter Topology
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {a s t r c v T L : ℝ} {N : Noise a P ℱ}
  {F G : Field Ω} {X Y Z V W : Ω → ℝ} {b : Prop} {A : Set Ω}
variable {I : ℝ → Ω → ℝ}

structure IntegralOn (N : Noise a P ℱ) (F : Field Ω) (T : ℝ) (I : ℝ → Ω → ℝ) : Prop where
  cadlag : ∀ᵐ w ∂P, IsCadlag (fun t => I (max t 0) w)
  fixed : ∀ s ∈ Icc 0 T, ProbIntegral N 0 s (segmentField F 0 s) (I s)

theorem FiniteCost.process (h : FiniteCost P a ℱ F) (N : Noise a P ℱ)
    (hT : 0 ≤ T) (hu : ∀ w p, p.1 ∉ Ioc 0 T → F w p = 0) :
    ∃ I, IntegralOn N F T I := by
  obtain ⟨Y,hy⟩ := h.increment N le_rfl hT
  refine ⟨fun s w => Paper.rightValue (fun t => P[Y | ℱ t] w) s,?_,?_⟩
  · exact (Paper.conditional_sides ℱ hy.centered.1).mono fun _ hw => hw.cadlag
  exact fun _ hs => h.regular_version hT hu hy hs.1

namespace IntegralOn
variable (h : IntegralOn N F T I)
include h

omit [IsProbabilityMeasure P] in
lemma adapted (s) (hs : s ∈ Icc 0 T) : Measurable[ℱ s] (I s) :=
  (h.fixed _ hs).toLocal.adapted hs.1

omit [IsProbabilityMeasure P] in
lemma peak_measurable (hT : 0 ≤ T) : Measurable[ℱ T] (peak I T) := by
  let _ := N.complete
  exact peak_meas h.cadlag hT h.adapted

theorem maximal (hT : 0 ≤ T) (hc : FiniteCost P a ℱ (segmentField F 0 T))
    (hv : 0 < v)
    (hi : Budget (P.prod (intensity a))
      (fun q => toll (4/v * segmentField F 0 T q.1 q.2)) L) :
    P.real {w | v < peak I T w} ≤ L := by
  let D := clockGrid T
  let E := crossing D I v
  have he (s) (hs : s ∈ Icc 0 T) :
      IsIntegral N False 0 s (segmentField (segmentField F 0 T) 0 s) (I s) := by
    apply (hc.integral_iff le_rfl hs.1).mp
    rw [segment_iterate _ le_rfl hs.2]
    exact h.fixed _ hs
  have hy := he T ⟨hT,le_rfl⟩
  have hu : v*P.real E ≤ ∫ w in E, |I T w| ∂P :=
    grid_bound (grid_count T) ((grid_times hT).trans Icc_subset_Ici_self)
      (fun _ ht => h.adapted _ (grid_times hT ht)) hy.centered.1 (fun _ ht =>
        hc.conditional (he _ (grid_times hT ht)) hy (grid_times hT ht).1 (grid_times hT ht).2) hv
  have hh := mul_le_mul_of_nonneg_left hu (show (0:ℝ) ≤ 4/v by positivity)
  rw [← mul_assoc,div_mul_cancel₀ _ hv.ne'] at hh
  rw [segment_iterate _ le_rfl le_rfl] at hy
  have hb := hy.terminal (by positivity : 0 ≤ 4/v) E hi
  rw [measureReal_def,measure_congr (peak_event h.cadlag hT v)]
  change P.real E ≤ L
  linarith only [hh,hb]

end IntegralOn
end StableHeat.Poisson
