import checks.MassExitLemma

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson Growth.Sampling.Quadratic
variable {Ω : Type*} {X Y : SPDE.Path Ω} {r s T : ℝ} {n : ℕ} {w : Ω}

lemma joint_right (hx : Cad (fun t => X t w)) (hy : Cad (fun t => Y t w))
    (hs : 0 ≤ s) : ContinuousWithinAt (fun r => jointMass X Y r w) (Ioi s) s := by
  have he (Q : SPDE.Path Ω) (hc : Cad (fun t => Q t w)) :
      ContinuousWithinAt (fun t => mass (Q t w)) (Ioi s) s := by
    have h := mass_cont.continuousAt.comp_continuousWithinAt (hc.isRightContinuous s)
    apply h.congr
    · intro t ht
      simp only [comp_apply,max_eq_left (hs.trans (le_of_lt ht))]
    simp only [comp_apply,max_eq_left hs]
  exact (he _ hx).add (he _ hy)

theorem exit_exact (hx : Cad (fun t => X t w)) (hy : Cad (fun t => Y t w)) (n : ℕ) :
    massTime X Y n w = massExit X Y n w := by
  refine le_antisymm (inf_lower ?_) (inf_lower fun t ht =>
    csInf_le (exceed_lower X Y n w) (rational_included _ _ _ _ ht))
  rintro _ ⟨s,rfl,hs,he⟩
  by_contra! hh
  obtain ⟨r,hr,hr'⟩ := exists_between hh
  lift r to ℝ using ne_top_of_lt hr'
  have hi := (joint_right hx hy hs).eventually (lt_mem_nhds he)
  obtain ⟨u,hu,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hi
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_min (show s < u from hu) (WithTop.coe_lt_coe.mp hr))
  have he' : (n:ℝ) < jointMass X Y q w := h ⟨hq,(lt_min_iff.mp hq').1⟩
  have hq'' : ((q:ℝ) : WithTop ℝ) < ↑r := WithTop.coe_lt_coe.mpr (lt_min_iff.mp hq').2
  exact (hq''.trans hr').not_ge (csInf_le (rational_lower _ _ _ _) ⟨q,rfl,hs.trans hq.le,he'⟩)

lemma exit_diverges (hx : Cad (fun t => X t w)) (hy : Cad (fun t => Y t w))
    (T : ℝ) : ∀ᶠ n : ℕ in atTop, (T : WithTop ℝ) < massTime X Y n w := by
  obtain ⟨B,_,hb⟩ := hx.mass (T := T+1)
  obtain ⟨C,_,hc⟩ := hy.mass (T := T+1)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (B+C))]
    with n hn
  refine lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (lt_add_one T)) (inf_lower ?_)
  rintro _ ⟨q,rfl,hq,he⟩
  rw [WithTop.coe_le_coe]
  by_contra! hl
  exact he.not_ge ((add_le_add (hb _ ⟨hq,hl.le⟩) (hc _ ⟨hq,hl.le⟩)).trans hn)

variable [m : MeasurableSpace Ω] {P : Measure Ω}
  {a : ℝ} {μ η : State} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {u v : SPDE.Density Ω}

theorem mass_stopping (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N η Y v) (n : ℕ) :
    IsStoppingTime ℱ (massTime X Y n) := by
  let _ := N.usual
  apply isStoppingTime_of_measurableSet_lt_of_isRightContinuous
  intro r
  rw [exit_lt]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun hq => ?_
  have hh : Measurable[ℱ q] (jointMass X Y q) :=
    (Cut.mass_meas.comp (hx.adapted _ hq.1)).add
      (Cut.mass_meas.comp (hy.adapted _ hq.1))
  exact measurableSet_lt measurable_const (hh.mono (ℱ.mono hq.2.le) le_rfl)

end Details

end Manuscript

#print axioms Manuscript.Details.joint_right
#print axioms Manuscript.Details.exit_exact
#print axioms Manuscript.Details.exit_diverges
#print axioms Manuscript.Details.mass_stopping

