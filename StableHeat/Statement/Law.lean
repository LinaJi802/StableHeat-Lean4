import StableHeat.Statement.Cutoff
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! The random variable with values in L¹([0,T] × ℝ) and its representatives. -/
noncomputable section
namespace StableHeat.Statement
open Set Real MeasureTheory ProbabilityTheory Function Filter Topology SPDE HalfLine
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {𝓖 : Filtration ℝ≥0 m}
  {a d : ℝ} {μ η : State} {N : Rain a P 𝓖} {X : Process Ω} {u : SpaceDensity Ω}

open Joint (strip Lone pack panel pack_coe)
open scoped StableHeat.Joint

def densityOn (u : SpaceDensity Ω) (w : Ω) (z : ℝ × ℝ) := u z.1.toNNReal w z.2
def densityL1 (u : SpaceDensity Ω) (T : ℝ) (w : Ω) : Lone T := pack T (densityOn u w)

theorem strip_eq (T : ℝ) :
    strip T = (volume.restrict (Icc (0:ℝ) T)).prod (volume : Measure ℝ) := by
  unfold strip Joint.spanTime
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]

omit m in
lemma densityOn_restrict (u : Density Ω) (T : ℝ) (w : Ω) :
    densityOn (fun t : ℝ≥0 => u t) w =ᵐ[strip T] panel u w := by
  have ht : ∀ᵐ z ∂strip T, z.1 ∈ Ioc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [ht] with z hz
  simp only [densityOn,panel,Real.coe_toNNReal _ hz.1.le]

omit m in
lemma densityL1_restrict (u : Density Ω) (T : ℝ) :
    densityL1 (fun t : ℝ≥0 => u t) T = fun w => pack T (panel u w) := by
  funext w
  have h := densityOn_restrict u T w
  by_cases he : Integrable (panel u w) (strip T)
  · apply Lp.ext
    exact (pack_coe (he.congr h.symm)).trans (h.trans (pack_coe he).symm)
  have hn := mt (integrable_congr h).mp he
  simp only [densityL1,pack,dite_eq_right hn,dite_eq_right he]

lemma densityL1_measurable (h : PredictableDensity 𝓖 u) (T : ℝ) :
    Measurable (densityL1 u T) :=
  Joint.pack_meas T (Joint.mpanel (predictable_iff.mp h))

theorem representsL1 (h : DensityPath P 𝓖 μ X u) (T : ℝ) :
    ∀ᵐ w ∂P, Integrable (densityOn u w) (strip T) ∧
      ⇑(densityL1 u T w) =ᵐ[strip T] densityOn u w := by
  filter_upwards [(h.extend.restrict T).panel_mass] with w hw
  exact ⟨(hw T le_rfl).int,pack_coe (hw T le_rfl).int⟩

end StableHeat.Statement
