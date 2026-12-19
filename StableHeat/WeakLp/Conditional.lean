import StableHeat.WeakLp.Interval
import StableHeat.WeakLp.Peak

/-! Identification with a terminal conditional expectation, including
the right-limit step for arbitrary finite-cost predictable fields. -/
noncomputable section
namespace StableHeat.Poisson
open Set Real MeasureTheory Function Filter Topology
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {a s t r c v T L : ℝ} {N : Noise a P ℱ}
  {F G : Field Ω} {X Y Z V W : Ω → ℝ} {b : Prop} {A : Set Ω}
open Joint Paper

namespace FiniteCost
variable (h : FiniteCost P a ℱ F)
include h

lemma at_cond (hT : 0 ≤ T) (hu : ∀ w p, p.1 ∉ Ioc 0 T → F w p = 0)
    (hy : IsIntegral N False 0 T (segmentField F 0 T) Y) (hs : 0 ≤ s) :
    LocalIntegral N 0 s (segmentField F 0 s) P[Y | ℱ s] := by
  rcases le_total s T with ht|ht
  · obtain ⟨X,hx⟩ := h.increment N le_rfl hs
    exact (hx.localIntegral (h.known.segment _ _).meas).congr (h.conditional hx hy hs ht)
  have hm := ((hy.adapted hT).1.mono (ℱ.mono ht) le_rfl)
  have he : segmentField F 0 s = segmentField F 0 T :=
    (segment_full hu ht).trans (segment_full hu le_rfl).symm
  rw [he,condExp_of_stronglyMeasurable (ℱ.le s) hm.stronglyMeasurable hy.centered.1]
  exact (hy.extend ht).localIntegral (h.known.segment _ _).meas

lemma shrink (t) {q : ℕ → ℝ} (hq : Tendsto q atTop (𝓝 t)) :
    ∀ᵐ w ∂P, Tendsto (fun n => charge a (segmentField F t (q n)) (fun _ _ => 0) w)
      atTop (𝓝 0) := by
  filter_upwards [h.finite.prod_right_ae] with w hw
  let G := fun n p => toll (segmentField F t (q n) w p)
  have hm n : Measurable (G n) :=
    toll_cont.measurable.comp ((h.known.segment t (q n)).meas.comp measurable_prodMk_left)
  have hl : Tendsto (fun n => ∫ p, G n p ∂intensity a) atTop (𝓝 (∫ _ : Mark,
      (0:ℝ) ∂intensity a)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n => (hm n).aestronglyMeasurable) hw
      (fun n => ae_of_all _ fun p => ?_) (ae_of_all _ fun p => ?_)
    · simp only [G,Real.norm_eq_abs,abs_of_nonneg (toll_nn _),uncurry,segmentField]
      split
      · exact le_rfl
      · simpa [toll] using toll_nn (F w p)
    · apply tendsto_const_nhds.congr'
      by_cases hp : t < p.1
      · filter_upwards [hq.eventually (gt_mem_nhds hp)] with n hn
        simp [G,segmentField,not_le.mpr (show q n < p.1 from hn),toll]
      · exact Eventually.of_forall fun n => by simp [G,segmentField,hp,toll]
  simpa only [charge,sub_zero,G,integral_zero] using hl

lemma regular_version (hT : 0 ≤ T) (hu : ∀ w p, p.1 ∉ Ioc 0 T → F w p = 0)
    (hy : IsIntegral N False 0 T (segmentField F 0 T) Y) (hs : 0 ≤ s) :
    ProbIntegral N 0 s (segmentField F 0 s) (fun w => rightValue (fun t => P[Y | ℱ t] w) s) := by
  obtain ⟨q,hq,_,hl⟩ := short_sequence s
  have hq' (n) := hs.trans (hq n)
  have hi := h.at_cond hT hu hy hs
  have hd (n) : LocalIntegral N 0 (q n) (segmentField F s (q n))
      (fun w => P[Y | ℱ (q n)] w - P[Y | ℱ s] w) := by
    have he := (h.at_cond hT hu hy (hq' n)).add (hi.extend (hq n)).neg
    have heq : (fun w p => segmentField F 0 (q n) w p + -segmentField F 0 s w p) =
        segmentField F s (q n) := by
      ext w p
      rw [← segment_join F hs (hq n)]
      ring
    rw [heq] at he
    exact he
  have hc := h.shrink s (hl.mono_right nhdsWithin_le_nhds)
  obtain ⟨k,hk,hv⟩ := LocalIntegral.vanish_on hd hq' MeasurableSet.univ
    (hc.mono fun _ hw _ => hw)
  refine (hi.congr ?_).prob hs
  filter_upwards [conditional_sides ℱ hy.centered.1,hv] with w hw hj
  have hx := (hw.fromRight hs).comp (hl.comp hk)
  have hz := (hj (mem_univ _)).add_const (P[Y | ℱ s] w)
  simp only [sub_add_cancel,zero_add] at hz
  exact tendsto_nhds_unique hz hx

end FiniteCost
end StableHeat.Poisson
