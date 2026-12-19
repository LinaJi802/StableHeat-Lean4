import checks.ScreenAverage
import checks.WeakByCompactness

noncomputable section
namespace StableHeat.Selection.Randomized
open Real Set MeasureTheory Filter Topology Heat SPDE Cloud Mix
open scoped ENNReal NNReal

variable {a L η d t c r ε x y z : ℝ} {μ ν : State} {J i n : ℕ} {H : Bounds}
  {U : Rule} {R : ℕ → ℝ} {C B : ℝ≥0}
open Joint Manuscript.Mesh
variable {T l : ℝ} {X Y : Lone T} {V : ℕ → Lone T} {φ : ℝ → ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {ℱ : Filtration ℝ m} {Z : SPDE.Path Ω} {u : SPDE.Density Ω}
  {f : ℝ → ℝ} {M : ℕ → ℝ}

open Counting

def priorMean (H : Bounds) (a L η : ℝ) (J : ℕ) (μ : State) (d : ℝ) :=
  ∫ w, boxAverage H a L η J (pack 2 (panel (Cut.density a d μ) w)) ∂base a

lemma prior_eq (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ H L η J) :
    ENNReal.ofReal (priorMean H a L η J μ d) =
      ∫⁻ v in box, initialScore H a L η J d μ v ∂spacetime := by
  have hr := regularized ha hd μ
  exact box_expectation hr.predictable (fun _ _ _ => Cut.density_nn ..)
    (Cut.mstate a d μ measurable_snd measurable_fst) hr.represents (hr.finite 2) H a L η J

lemma prior_law [IsProbabilityMeasure P] (R : Rain a P ℱ)
    (hL : 0 ≤ L) (H η J μ d) :
    (∫ w, boxTest hL H a η J (sampleField R μ 2 d w) ∂P) = priorMean H a L η J μ d := by
  let g := fun w => boxTest hL H a η J (pack 2 (panel (Cut.density a d μ) w))
  have hm : Measurable g := (boxTest hL H a η J).continuous.measurable.comp
    (pack_meas 2 (mpanel (Cut.predictable a d μ)))
  change (∫ w, g (R.config w) ∂P) = ∫ w, g w ∂base a
  rw [← integral_map R.config_law.measurable.aemeasurable hm.aestronglyMeasurable,
    R.config_law.map_eq]

theorem prior_tendsto (ha : a ∈ Ioo (1:ℝ) 2) (hL : 0 ≤ L) (H η J μ) :
    Tendsto (priorMean H a L η J μ) (𝓝[>] 0)
      (𝓝 (∫ w, boxAverage H a L η J (pack 2 (panel (canonicalRun ha μ).field w)) ∂Q a)) := by
  let R := toRain (noise a)
  have hl := compact_convergence R ha (weak_half (canonicalRun ha μ).solution ha) 2
  rw [Statement.densityL1_restrict] at hl
  have h := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    hl.forall_aemeasurable hl.aemeasurable_limit).mp hl (boxTest hL H a η J)
  exact h.congr' (Eventually.of_forall fun d => prior_law R hL H η J μ d)

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.prior_eq
#print axioms StableHeat.Selection.Randomized.prior_law
#print axioms StableHeat.Selection.Randomized.prior_tendsto

