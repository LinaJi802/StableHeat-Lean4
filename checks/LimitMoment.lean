import checks.LimitPositive

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open SPDE Counting Joint Poisson
variable {Ω Δ E : Type*} [m : MeasurableSpace Ω] [m' : MeasurableSpace Δ]
  [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {P : Measure Ω} {Q : Measure Δ} {ℱ : Filtration ℝ m} {ℋ : Filtration ℝ m'}
  {a c T ε : ℝ} {φ : ℝ → ℝ} {μ : SPDE.State} {δ : ℕ → ℝ}
  {N : Noise a P ℱ} {F : Ω → Lone T} {R : Rain a Q ℋ}
  {ρ : ProbabilityMeasure E} {ρs : ℕ → ProbabilityMeasure E}
  {V : E → Lone T} {Y : E → Measure StableHeat.Mark}
  {l : ℕ}
variable [IsProbabilityMeasure Q]
variable [IsProbabilityMeasure P]

open scoped BoundedContinuousFunction

def normClip (T : ℝ) (n : ℕ) : Lone T →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun X => min (n:ℝ) ‖X‖)
    (continuous_const.min continuous_norm) n fun _ =>
    (Real.norm_of_nonneg (le_min (Nat.cast_nonneg _) (norm_nonneg _))).trans_le (min_le_left _ _)

lemma normClip_nn (T n) (X : Lone T) : 0 ≤ normClip T n X :=
  le_min (Nat.cast_nonneg _) (norm_nonneg X)

omit [IsProbabilityMeasure P] in
lemma clip_int [IsFiniteMeasure P] (hF : Measurable F) (n) :
    Integrable (fun w => normClip T n (F w)) P :=
  (integrable_const (n:ℝ)).mono' (((normClip T n).continuous.measurable.comp hF).aestronglyMeasurable)
    (ae_of_all _ fun _ => (Real.norm_of_nonneg (normClip_nn _ _ _)).trans_le (min_le_left _ _))

theorem PairLaws.norm_budget (h : PairLaws R μ δ F N ρs ρ V Y) (ha : a ∈ Ioo (1:ℝ) 2)
    (hT : 0 ≤ T) : Budget P (fun w => ‖F w‖) (T * SPDE.mass μ) := by
  have he (n) : (∫ w, normClip T n (F w) ∂P) ≤ T * SPDE.mass μ := by
    refine le_of_tendsto (h.expectations (normClip T n)) (Eventually.of_forall fun i => ?_)
    have hb := sample_mass R ha (h.cutoff_pos i) μ hT
    exact (integral_mono (clip_int (sampleField_meas _ _ _ _) n) hb.int
      (fun _ => min_le_right _ _)).trans hb.le
  let v := fun n w => ENNReal.ofReal (normClip T n (F w))
  have hm (n) : Measurable (v n) :=
    ((normClip T n).continuous.measurable.comp h.field_meas).ennreal_ofReal
  have hv : Monotone v := fun _ _ h _ =>
    ENNReal.ofReal_le_ofReal (min_le_min (Nat.cast_le.mpr h) le_rfl)
  have hi (w) : ENNReal.ofReal ‖F w‖ = ⨆ n, v n w := by
    obtain ⟨n,hn⟩ := exists_nat_ge ‖F w‖
    exact le_antisymm (le_iSup_of_le n (ENNReal.ofReal_le_ofReal (le_min hn le_rfl)))
      (iSup_le fun _ => ENNReal.ofReal_le_ofReal (min_le_right _ _))
  refine Budget.of_cap h.field_meas.norm (ae_of_all _ fun _ => norm_nonneg _)
    (mul_nonneg hT (mass_nn _)) ?_
  simp_rw [hi]
  rw [lintegral_iSup hm hv]
  refine iSup_le fun n => ?_
  unfold v
  rw [← ofReal_integral_eq_lintegral_ofReal (clip_int h.field_meas n)
    (ae_of_all _ fun _ => normClip_nn _ _ _)]
  exact ENNReal.ofReal_le_ofReal (he n)

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.normClip_nn
#print axioms Manuscript.Mesh.clip_int
#print axioms Manuscript.Mesh.PairLaws.norm_budget

