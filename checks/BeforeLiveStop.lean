import checks.LiveStop

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Levy Cut Cloud
variable {a d v u x y z r t b s T R C : ℝ} {μ η : SPDE.State} {n k : ℕ}
  {ω : World} {p : Mark}

lemma liveStop_predictable (a d μ n) :
    MeasurableSet[pred (flow a)] {q : ℝ × World | q.1 ≤ liveStop a d μ n q.2} := by
  let _ := pred (flow a)
  have he : {q : ℝ × World | q.1 ≤ liveStop a d μ n q.2} =
      (⋃ r : ℚ, Ioi (r:ℝ) ×ˢ {ω | liveStop a d μ n ω ≤ (r:ℝ)})ᶜ := by
    ext q
    simp only [mem_compl_iff,mem_iUnion,mem_prod,mem_Ioi,mem_ofPred_eq]
    rw [← not_lt]
    refine not_congr ⟨?_,?_⟩
    · intro h
      obtain ⟨r,hr,hr'⟩ := (liveStop_lt _ _ _ _ _ _).mp h
      obtain ⟨s,hs,hs'⟩ := exists_rat_btwn hr.2
      exact ⟨s,hs',(Function.hittingAfter_le_of_mem hr.1
        (show liveCount a d μ r q.2 ∈ Ici (n:ℝ≥0∞) from hr')).trans (WithTop.coe_le_coe.mpr hs.le)⟩
    · rintro ⟨r,hr,he⟩
      exact he.trans_lt (WithTop.coe_lt_coe.mpr hr)
  rw [he]
  apply MeasurableSet.compl
  apply MeasurableSet.iUnion
  intro r
  exact MeasurableSpace.measurableSet_generateFrom ⟨(r:ℝ),_,(liveStop_stopping a d μ n) r,rfl⟩

lemma liveStop_known (a d μ n) :
    MeasurableSet {q : World × ℝ | q.2 ≤ liveStop a d μ n q.1} :=
  measurable_swap (SPDE.pred_le (flow a) _ (liveStop_predictable a d μ n))

def gateLimit (a d : ℝ) (μ : SPDE.State) (n : ℕ) : Values :=
  fun ω s y => if s ≤ liveStop a d μ n ω then Cut.limit a d μ ω s y else 0

lemma gateLimit_Borel (a d μ n) : Cut.Borel (gateLimit a d μ n) := by
  unfold Cut.Borel gateLimit
  apply Measurable.ite
  · exact (measurable_fst.prodMk measurable_snd.fst) (liveStop_known a d μ n)
  · exact mlimit a d μ
  · exact measurable_const

lemma gateLimit_before (a d μ n) : Cut.Before a (gateLimit a d μ n) := by
  intro ω t y p hp
  rw [gateLimit,gateLimit,if_congr (liveStop_earlier a d μ n ω p hp)
    (limit_before a d μ ω t y p hp) rfl]

end Details

end Manuscript

#print axioms Manuscript.Details.liveStop_predictable
#print axioms Manuscript.Details.liveStop_known
#print axioms Manuscript.Details.gateLimit_Borel
#print axioms Manuscript.Details.gateLimit_before

