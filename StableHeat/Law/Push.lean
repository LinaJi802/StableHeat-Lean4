import StableHeat.Law.Lone

/-! The pushforward probability laws of the L¹ random variables converge weakly along the coupling. -/
noncomputable section
namespace StableHeat.Joint
open Real Set MeasureTheory Filter Topology Poisson Cloud Loeb
open scoped ENNReal NNReal BoundedContinuousFunction
open SPDE Heat
variable {a s t r h ε C : ℝ} {μ ν : State} {d : ℕ → ℝ} {f g : ℝ → ℝ}

open Clock Function
variable {T : ℝ} {D : Set ℝ} {j k : ℕ}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {u : Density Ω}
  {U : Ω → ℝ × ℝ → ℝ}


variable [IsProbabilityMeasure P]

def push {E : Type*} [MeasurableSpace E] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → E) (h : Measurable X) : ProbabilityMeasure E :=
  ⟨P.map X,⟨by rw [Measure.map_apply h MeasurableSet.univ,preimage_univ,measure_univ]⟩⟩

def densityLaw (P : Measure Ω) [IsProbabilityMeasure P] (T : ℝ) (u : Density Ω)
    (h : Measurable (uncurry (panel u))) : ProbabilityMeasure (Lone T) :=
  push P (fun w => pack T (panel u w)) (pack_meas _ h)

def cutoffLaw (a : ℝ) (μ : State) (T d : ℝ) :=
  densityLaw (base a) T (Cut.density a d μ) (mpanel (Cut.predictable _ _ _))

lemma tracks_law {E : Type*} [MeasurableSpace E] [TopologicalSpace E] [OpensMeasurableSpace E]
    {X : ℕ → Ω → E} {x : Loeb.Sample Ω → E}
    (hm : ∀ n, Measurable (X n)) (hx : Measurable x) (hh : Tracks P X x) :
    Tendsto (fun n => push P (X n) (hm n)) L (𝓝 (push (Loeb.law P) x hx)) := by
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f => ?_
  have hb (n w) : |f (X n w)| ≤ ‖f‖ := by rw [← norm_eq_abs]; exact f.norm_coe_le_norm _
  have ht := (hh.map f.continuous).expect (fun n => f.continuous.measurable.comp (hm n))
    (f.continuous.measurable.comp hx) hb
  change Tendsto (fun n => ∫ z, f z ∂P.map (X n)) L (𝓝 (∫ z, f z ∂(Loeb.law P).map x))
  simp_rw [integral_map (hm _).aemeasurable f.continuous.aestronglyMeasurable,
    integral_map hx.aemeasurable f.continuous.aestronglyMeasurable]
  exact ht

lemma tracks_pack {X : ℕ → Ω → ℝ × ℝ → ℝ} {x : Loeb.Sample Ω → ℝ × ℝ → ℝ}
    (h : Strong P (strip T) X x) :
    Tracks P (fun n w => pack T (X n w)) (fun w => pack T (x w)) := by
  filter_upwards [h.tends,h.fibres,h.limit_int] with w hw he hi
  rw [tendsto_iff_dist_tendsto_zero]
  exact hw.congr' (he.mono fun n hn => (pack_dist hn hi).symm)

namespace Run
variable (R : Run a μ d)

def limitingLaw (R : Run a μ d) (T) := densityLaw (Q a) T R.field (mpanel R.field_pred)

lemma rawLaw (T) : R.limitingLaw T = densityLaw (dist a) T R.u (mpanel R.pred_u) := by
  apply Subtype.ext
  have hm := pack_meas T (mpanel R.pred_u)
  have h := completion_preserves (dist a)
  exact (Measure.map_map hm h.measurable).symm.trans (congrArg (Measure.map _) h.map_eq)

lemma approaches (T) : Tendsto (fun n => cutoffLaw a μ T (d n)) L (𝓝 (R.limitingLaw T)) := by
  rw [R.rawLaw]
  exact tracks_law (fun n => pack_meas _ ((R.strong T).meas n))
    (pack_meas _ (R.strong T).limit_meas) (tracks_pack (R.strong T))

end Run
end StableHeat.Joint

