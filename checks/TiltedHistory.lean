import checks.ConditionAccepted
import checks.MassMartingales

noncomputable section
namespace StableHeat.Selection.Randomized
open Real Set MeasureTheory Filter Topology Heat SPDE Cloud Mix
open scoped ENNReal NNReal

open Function (uncurry)
variable {a t x y z d L : ℝ} {i j k n : ℕ} {ω : World} {p q : Mark}
  {I : Finset ℕ} {B : Set ℝ} {F : World → ℝ≥0∞}

variable {μ : State} {U : Rule} {C K v b : ℝ} {u : Coins} {H : Bounds}

variable {A : Set Record} {D : Set (World × Coins)} {W : Set World} {V : Set Coins}
  {F₁ : World → Coins → Mark → Prop}

variable {S : Finset Mark}
open Cut (States net)

open Cut (evolve Good Ordered)
open Cut.Concentration (positive_time full_size full_pair full_order)

variable {φ : Snapshot → World → ℝ≥0∞} {ψ : Snapshot → ℝ≥0∞} {r : Snapshot}
local notation "Pₐ" => acceptedLaw U a d μ C K i
local notation "ℋ" => information U a d μ i
local notation "𝒲" => Prod.fst ∘ laterSample U a i

lemma after_ae (ha : a ∈ Ioo (1:ℝ) 2) {G : Snapshot → World → Prop}
    (hm : MeasurableSet {z : Snapshot × World | G z.1 z.2})
    (h : ∀ᵐ v ∂Pₐ, ∀ᵐ w ∂Cloud.base a, G (ℋ v) w) :
    ∀ᵐ v ∂Pₐ, G (ℋ v) (𝒲 v) := by
  have hh : Measurable (uncurry (fun r w => flag (¬ G r w))) := mflag hm.compl
  have h₀ := condition_accepted ha U d μ C K i hh
  have h₁ : Measurable (fun v => flag (¬ G (ℋ v) (𝒲 v))) :=
    hh.comp ((information_meas ..).prodMk (laterSample_meas ..).fst)
  have hz : (∫⁻ v, flag (¬ G (ℋ v) (𝒲 v)) ∂Pₐ) = 0 := by
    refine h₀.trans ((lintegral_congr_ae ?_).trans (lintegral_zero ..))
    filter_upwards [h] with v hv
    refine (lintegral_congr_ae ?_).trans (lintegral_zero ..)
    filter_upwards [hv] with w hw
    exact no (not_not.mpr hw)
  filter_upwards [(lintegral_eq_zero_iff h₁).mp hz] with v hv
  by_contra hn
  exact one_ne_zero ((yes hn).symm.trans hv)

lemma Conditions.unchanged_history (h : Conditions a d C K U) (μ i) :
    (tiltedAccepted U a d μ C K i).map (information U a d μ i) =
      (acceptedLaw U a d μ C K i).map (information U a d μ i) := by
  apply Measure.ext
  intro A hA
  let g := fun r : Snapshot => flag (r ∈ A)
  have hg : Measurable g := mflag hA
  rw [Measure.map_apply (information_meas ..) hA, Measure.map_apply (information_meas ..) hA]
  refine (flag_integral _ (I := fun v => information U a d μ i v ∈ A)
    ((information_meas ..) hA)).symm.trans ?_
  refine Eq.trans ?_ (flag_integral _ (I := fun v => information U a d μ i v ∈ A)
    ((information_meas ..) hA))
  refine (tilt_conditional (φ := fun r _ => g r) (i := i) (μ := μ)
    (U := U) (C := C) (K := K) (d := d) h.ha (hg.comp measurable_fst)).trans ?_
  refine lintegral_congr_ae ?_
  filter_upwards [h.starts μ i] with v hv
  have : IsProbabilityMeasure (fixedQ a d (information U a d μ i v)) := hv.couple.prob
  rw [lintegral_const,measure_univ,mul_one]

lemma Conditions.tilt_equivalent (hs : Conditions a d C K U) :
    tiltedAccepted U a d μ C K i ≪ Pₐ ∧ Pₐ ≪ tiltedAccepted U a d μ C K i := by
  refine ⟨withDensity_absolutelyContinuous _ _, withDensity_absolutelyContinuous' ?_ ?_⟩
  · exact ((tilt_meas a d).comp ((information_meas ..).prodMk (laterSample_meas ..).fst)).aemeasurable
  refine after_ae (G := fun r w => tilt a d r w ≠ 0) hs.ha
    (((tilt_meas a d) (measurableSet_singleton 0)).compl) ?_
  filter_upwards [hs.starts μ i] with v hv
  filter_upwards [hv.couple.path_positive] with w hw
  exact (ENNReal.ofReal_pos.mpr (div_pos (hw 1 zero_le_one) hv.couple.pos)).ne'

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.after_ae
#print axioms StableHeat.Selection.Randomized.Conditions.unchanged_history
#print axioms StableHeat.Selection.Randomized.Conditions.tilt_equivalent

