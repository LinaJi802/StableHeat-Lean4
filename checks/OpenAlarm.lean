import checks.JointProbability
import checks.MassExitLemma

noncomputable section
namespace StableHeat.Cut.Concentration
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w : World}
  {u v : States} {X Y : ℝ → States} {i j n : ℕ} {H : Target}

open Manuscript.Details (inf_lower inf_strict)
open ProbabilityTheory
variable {D : ℝ → World → ℝ} {f g : ℝ → ℝ} {L h : ℝ} {A : Set World}
  {τ σ : World → WithTop ℝ} {l : ℕ}

/-- The rational version of the first strictly positive reading, with
no upper bound in time. It may have value zero or infinity. -/
def alarmSet (D : ℝ → World → ℝ) (w : World) : Set (WithTop ℝ) :=
  {z | ∃ q : ℚ, z = ↑(q:ℝ) ∧ 0 ≤ (q:ℝ) ∧ 0 < D q w}

def alarm (D : ℝ → World → ℝ) (w : World) := sInf (alarmSet D w)

lemma alarm_lower (D w) : ↑(0:ℝ) ∈ lowerBounds (alarmSet D w) := by
  rintro _ ⟨q,rfl,hq,_⟩
  exact WithTop.coe_le_coe.mpr hq

lemma alarm_nn (D w) : ↑(0:ℝ) ≤ alarm D w := inf_lower fun _ h => alarm_lower _ _ h

lemma alarm_lt : alarm D w < ↑t ↔
    ∃ q : ℚ, (0:ℝ) ≤ (q:ℝ) ∧ (q:ℝ) < t ∧ 0 < D q w := by
  rw [alarm, inf_strict (show BddBelow (alarmSet D w) from ⟨_,alarm_lower ..⟩)]
  constructor
  · rintro ⟨_,⟨q,rfl,hq,hd⟩,ht⟩
    exact ⟨q,hq,WithTop.coe_lt_coe.mp ht,hd⟩
  rintro ⟨q,hq,ht,hd⟩
  exact ⟨_,⟨q,rfl,hq,hd⟩,WithTop.coe_lt_coe.mpr ht⟩

lemma alarm_stops (hm : ∀ s, Measurable[flow a s] (D s)) :
    IsStoppingTime (flow a) (alarm D) := by
  apply isStoppingTime_of_measurableSet_lt_of_isRightContinuous
  intro r
  have he : {w | alarm D w < ↑r} =
      ⋃ q : ℚ, ⋃ (_ : 0 ≤ (q:ℝ) ∧ (q:ℝ) < r), {w | 0 < D q w} := by
    ext w
    simp only [mem_ofPred_eq,mem_iUnion,exists_prop,alarm_lt,and_assoc]
  rw [he]
  exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun h =>
    measurableSet_lt measurable_const ((hm q).mono ((flow a).mono h.2.le) le_rfl)

lemma alarm_le (hr : IsRightContinuous (fun t => D (max t 0) w))
    (ht : 0 ≤ t) (h : 0 < D t w) : alarm D w ≤ ↑t := by
  have hl : 0 < D (max t 0) w := by rwa [max_eq_left ht]
  obtain ⟨z,hz,hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((hr t).tendsto.eventually (lt_mem_nhds hl))
  by_contra! hn
  obtain ⟨r,ht',hr'⟩ := exists_between (lt_min hn (WithTop.coe_lt_coe.mpr hz))
  lift r to ℝ using ne_top_of_lt hr'
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (WithTop.coe_lt_coe.mp ht')
  have hp := ht.trans hq.le
  have hi : 0 < D (max (q:ℝ) 0) w :=
    hu ⟨hq,hq'.trans (WithTop.coe_lt_coe.mp (lt_min_iff.mp hr').2)⟩
  rw [max_eq_left hp] at hi
  exact (lt_min_iff.mp hr').1.not_ge (alarm_lt.mpr ⟨q,hp,hq',hi⟩).le

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.alarm_nn
#print axioms StableHeat.Cut.Concentration.alarm_stops
#print axioms StableHeat.Cut.Concentration.alarm_le

