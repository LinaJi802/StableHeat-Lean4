import checks.BorelRecord
import StableHeat.Counting.Equivalence

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson ProbabilityTheory Function Space
variable {a d s t r T h ξ z : ℝ} {μ η : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}

open Counting
variable {A B : Set Mark} {ν : Measure Mark}

def part (a : ℝ) (n : ℕ) := disjointed (spanningSets (intensity a)) n

lemma mpart (a n) : MeasurableSet (part a n) :=
  MeasurableSet.disjointed (measurableSet_spanningSets _) n

lemma finite_part (a n) : intensity a (part a n) < ∞ :=
  (measure_mono (disjointed_subset _ _)).trans_lt (measure_spanningSets_lt_top _ _)

def piece (B : Set Mark) (ν : Measure Mark) : FiniteMeasure Mark := by
  classical
  exact ⟨if ν B < ∞ then ν.restrict B else 0,by
    split
    · exact ⟨by simpa only [Measure.restrict_apply_univ]⟩
    infer_instance⟩

lemma piece_eq (h : ν B < ∞) : (piece B ν : Measure Mark) = ν.restrict B := by
  simp only [piece,ite_eq_left h]
  rfl

lemma mpiece (h : MeasurableSet B) : Measurable (piece B) := by
  classical
  unfold piece
  refine Measurable.subtype_mk (Measurable.ite
    (measurableSet_lt (Measure.measurable_coe h) measurable_const)
    (Measure.measurable_of_measurable_coe _ fun A hA => ?_) measurable_const)
  simp only [Measure.restrict_apply hA]
  exact Measure.measurable_coe (hA.inter h)

/-- Record a sigma-finite configuration using countably many finite measures.
Each layer is typed without any sigma-finiteness assumption on its input. -/
def layers (a : ℝ) (ν : Measure Mark) : Layers := fun n => piece (part a n) ν
def joinLayers (l : Layers) := Measure.sum (fun n => (l n : Measure Mark))

lemma mlayers (a : ℝ) : Measurable (layers a) :=
  Measurable.of_eval fun n => mpiece (mpart a n)

lemma mjoin : Measurable joinLayers := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  simp only [joinLayers,Measure.sum_apply _ hB]
  refine Measurable.tsum fun n => (Measure.measurable_coe hB).comp ?_
  exact measurable_subtypeVal.comp (measurable_pi_apply n)

def locallyFinite (a : ℝ) (ν : Measure Mark) := ∀ n, ν (part a n) < ∞

lemma layers_recover (h : locallyFinite a ν) : joinLayers (layers a ν) = ν := by
  simp only [joinLayers,layers,piece_eq (h _)]
  rw [←Measure.restrict_iUnion (show Pairwise (Disjoint on part a) from disjoint_disjointed _)
    (mpart a)]
  simp only [part,iUnion_disjointed,iUnion_spanningSets,Measure.restrict_univ]

theorem layers_ae [IsProbabilityMeasure P] (N : Noise a P ℱ) :
    ∀ᵐ w ∂P, locallyFinite a (N.N w) := by
  refine ae_all_iff.mpr fun n => ?_
  have hm : Measurable (fun w => N.N w (part a n)) := (Measure.measurable_coe (mpart a n)).comp (noise_meas N)
  rw [← ae_map_iff (μ := P) hm.aemeasurable (measurableSet_Iio (a := (∞:ℝ≥0∞)))]
  have hc := (toRain N).counts _ (mpart a n) (finite_part a n)
  change P.map (fun w => N.N w (part a n)) = _ at hc
  rw [hc]
  unfold poisson
  rw [ae_map_iff (measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).aemeasurable
    (measurableSet_Iio (a := (∞:ℝ≥0∞)))]
  exact ae_of_all _ fun k => by simp

end StableHeat.Restart

#print axioms StableHeat.Restart.mpiece
#print axioms StableHeat.Restart.mjoin
#print axioms StableHeat.Restart.layers_recover
#print axioms StableHeat.Restart.layers_ae

