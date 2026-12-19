import checks.ViewsOfMass

noncomputable section
namespace StableHeat.Cut.WindowLimit
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal NNReal
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open Joint (spanTime strip panel Lone pack push)
open Manuscript.Mesh (Timeline time_distance timePack timePack_coe timePack_meas)
open scoped Manuscript.Mesh Joint
variable {a d T t s h r x y z m b c k L C B β δ ε ξ : ℝ} {μ ν : State} {ω : World}
  {J i j n : ℕ} {A : Set World} {u v : Timeline 1} {f g : ℝ → ℝ}
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P Q : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {X Y : Path Ω} {U V : Density Ω} {D : ℝ → Ω → ℝ} {Z : Ω → Timeline 1}
  {D₀ w₀ : ℕ → ℝ} {μ₀ ν₀ : ℕ → State}
local notation "p₀" => StableHeat.p

def chance (Q : Measure Ω) (Z : Ω → Timeline 1) (T r : ℝ) (f : ℝ → ℝ) :=
  Q.real (Z ⁻¹' good T r f)

def tailMoment (h : ℝ) (O : Set (Timeline 1)) (ρ : ProbabilityMeasure (Timeline 1)) :=
  ∫⁻ u in O, ENNReal.ofReal (terminal h u) ∂(ρ : Measure (Timeline 1))

theorem law_identity [IsProbabilityMeasure P] (v : View P ℱ Q D m Z)
    (hT : 0 ≤ T) (hr : 0 < r) (hf : ContinuousOn f (Icc 0 T))
    (hh : h ∈ Icc (0:ℝ) 1) (ht : T+r ≤ h) :
    tailMoment h (good T r f) (push P Z v.measurable) =
      ENNReal.ofReal ((1-h)*(chance Q Z T r f*m)) :=
  tilt_by_law v.backed v.joint v.agrees v.ac hh v.measurable
    (good_open hT hr hf).measurableSet (v.past hT hr hf ht)

theorem cut_identity (H : Couple a d μ ν m) (hε : ε ∈ Ioc (0:ℝ) 1)
    (hr : r ∈ Ioo (0:ℝ) (ε/2)) (hf : ContinuousOn f (Icc 0 (1-ε))) :
    chance (biased a d μ ν m) (cutMass a d μ ν) (1-ε) r f =
      ∫ w, (cutMass a d μ ν ⁻¹' good (1-ε) r f).indicator
        (fun v => (2/(ε*m))*(∫ t in Ioc (1-ε/2) 1, excess a d μ ν t v)) w ∂base a := by
  have v := cut_view H
  have ht := sub_nonneg.mpr hε.2
  exact average_identity v.backed v.joint v.agrees v.ac hε
    ((good_open ht hr.1 hf).measurableSet.preimage v.measurable)
    (v.past ht hr.1 hf (by linarith [hr.2]))

theorem tail_portmanteau {ρ : ProbabilityMeasure (Timeline 1)}
    {ρ₀ : ℕ → ProbabilityMeasure (Timeline 1)} (hρ : Tendsto ρ₀ atTop (𝓝 ρ))
    (h : ℝ) {O : Set (Timeline 1)} (hO : IsOpen O) :
    tailMoment h O ρ ≤ liminf (fun n => tailMoment h O (ρ₀ n)) atTop := by
  refine lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (terminal_cont h) (terminal_nn h) ?_
  intro G hG
  simp only [Measure.restrict_apply hG.measurableSet]
  exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto hρ (hG.inter hO)

end StableHeat.Cut.WindowLimit

#print axioms StableHeat.Cut.WindowLimit.law_identity
#print axioms StableHeat.Cut.WindowLimit.cut_identity
#print axioms StableHeat.Cut.WindowLimit.tail_portmanteau

