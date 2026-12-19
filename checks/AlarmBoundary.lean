import checks.OpenAlarm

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

lemma alarm_eq (hr : IsRightContinuous (fun t => D (max t 0) w)) :
    alarm D w = sInf {r : WithTop ℝ | ∃ t : ℝ, r = ↑t ∧ 0 ≤ t ∧ 0 < D t w} := by
  refine le_antisymm (inf_lower ?_) (inf_lower ?_)
  · rintro _ ⟨t,rfl,ht,hd⟩
    exact alarm_le hr ht hd
  rintro _ ⟨q,rfl,hq,h⟩
  refine csInf_le ⟨↑(0:ℝ),?_⟩ ⟨q,rfl,hq,h⟩
  rintro _ ⟨t,rfl,ht,_⟩
  exact WithTop.coe_le_coe.mpr ht

lemma alarm_zero (hr : IsRightContinuous (fun t => D (max t 0) w))
    (h : 0 < D 0 w) : alarm D w = ↑(0:ℝ) :=
  (alarm_le hr le_rfl h).antisymm (alarm_nn ..)

lemma alarm_never (h : ∀ t, 0 ≤ t → D t w ≤ 0) : alarm D w = ⊤ := by
  have he : alarmSet D w = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro _ ⟨q,_,hq,hh⟩
    exact hh.not_ge (h q hq)
  rw [alarm,he,WithTop.sInf_empty]

lemma alarm_later (hr : IsRightContinuous (fun t => D (max t 0) w))
    (ht : 0 ≤ t) (h : ∀ r ∈ Icc (0:ℝ) t, D r w ≤ 0) (he : D t w < 0) :
    ↑t < alarm D w := by
  have hl : D (max t 0) w < 0 := by rwa [max_eq_left ht]
  obtain ⟨z,hz,hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((hr t).tendsto.eventually (gt_mem_nhds hl))
  refine lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hz) (inf_lower ?_)
  rintro _ ⟨q,rfl,hq,hh⟩
  rw [WithTop.coe_le_coe]
  by_contra! hn
  rcases le_or_gt (q:ℝ) t with hq'|hq'
  · exact hh.not_ge (h q ⟨hq,hq'⟩)
  have hi : D (max (q:ℝ) 0) w < 0 := hu ⟨hq',hn⟩
  rw [max_eq_left hq] at hi
  exact hi.not_ge hh.le

lemma alarm_before (hr : IsRightContinuous (fun t => D (max t 0) w))
    (ht : 0 ≤ t) (h : ↑t < alarm D w) : D t w ≤ 0 :=
  le_of_not_gt fun hn => h.not_ge (alarm_le hr ht hn)

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.alarm_eq
#print axioms StableHeat.Cut.Concentration.alarm_zero
#print axioms StableHeat.Cut.Concentration.alarm_never
#print axioms StableHeat.Cut.Concentration.alarm_later
#print axioms StableHeat.Cut.Concentration.alarm_before

