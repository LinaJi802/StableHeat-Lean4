import checks.IntervalProof
import checks.NormalizedMoment
import checks.IntegerGain
import checks.Contract

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

open StableHeat Ordered

theorem lemma41_at_integers : IntegerGain.{u} := by
  intro a ha hp R hR L hL
  filter_upwards [Statement.gain_at_each_integer.{u} ha hp.2 hR hL] with n h
  intro Ω m P hP 𝓕 N μ η X Y v w z hn ho he hz hb' hy hm
  obtain ⟨hi,h₂⟩ := moment_bound hz hR hm
  exact h ((pair_iff (bundle hn)).mp ho) he hz hb' hy hi h₂

theorem lemma41_by_integers : Lemma41.{u} := by
  intro a ha hp R hR L hL
  obtain ⟨n,hn,hk⟩ := ((lemma41_at_integers.{u} a ha hp R hR L hL).and
    (eventually_gt_atTop 0)).exists
  refine ⟨n,by exact_mod_cast hk,exp (-(n:ℝ)),exp_pos _,?_⟩
  intro Ω m P hP 𝓕 N μ η X Y v w z h ho he hz hb' hy hm
  have hv := hn h ho he hz hb' hy hm
  exact ⟨hv.1,hv.2.1,hv.2.2.le⟩

end Manuscript

#print axioms Manuscript.lemma41_at_integers
#print axioms Manuscript.lemma41_by_integers

