import checks.LowSum
import checks.Contract

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

open StableHeat


open Remainders

theorem lemma212 : Lemma212.{u} := by
  intro a ha hΛ μ τ hτ T _ Ω m P hP 𝓕 N X Y u₀ v hn hx hy L hL
  rw [lambda_agrees ha] at hΛ
  have hu := (dynamics_iff hn ha).mp hx
  have hv := (dynamics_iff hn ha).mp hy
  apply (Jump.Tune.low T hu hv ha hτ hΛ hL).congr'
  filter_upwards [self_mem_nhdsWithin] with H hH
  apply congrArg (· / H)
  refine setIntegral_congr_fun measurableSet_Ioc ?_
  intro h hh
  let q := Jump.Tune.atH a hL H
  have he : q.δ = H^gamma a := Jump.Tune.atH_δ a hL (show 0 < H from hH)
  rw [← he]
  exact (lowSum_average q ha hτ.le hh.1 hn hx hy T).symm

end Manuscript

#print axioms Manuscript.lemma212

