import checks.JumpProof
import checks.LowProof
import checks.LayerBound
import checks.CriticalLimit
import checks.FluxByCalculus

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

open StableHeat Remainders

theorem lemma211_by_layers : Lemma211.{u} := by
  intro a ha
  constructor
  · intro δ hδ L hL A hA D u hu v hv
    let q : Jump.Tune := ⟨δ,L,hδ,hL⟩
    change coefficient a q.δ q.L D A u v ≤ _
    rw [coefficient_eq q (zero_lt_one.trans ha.1) hu hv]
    exact q.high_point_direct ha hA D hu hv
  intro μ τ hτ T _ Ω m P hP 𝓕 N X Y u₀ v hn hx hy
  obtain ⟨C,hC,hb⟩ := Details.source_layer_budget SPDE.spatialWeight T
    ((dynamics_iff hn ha).mp hx) ((dynamics_iff hn ha).mp hy) ha hτ
  refine ⟨C,hC,?_⟩
  intro δ hδ L hL h hh hs
  let q : Jump.Tune := ⟨δ,L,hδ,hL⟩
  have hw : highSum a δ L h = q.source a h := funext fun x => funext fun f =>
    funext (highSum_eq q a h x f)
  have hl := hb q h hh hs
  rw [hw]
  refine ⟨hl.int,?_⟩
  have he : q.sourceScale a = δ^(1+rate a)*L^(1+rate a-a) := by
    change δ^a * (L*δ)^Jump.tailExp a = _
    rw [Projection.raw_rate ha,mul_rpow q.L_pos.le hδ.le,mul_comm (L^Jump.tailExp a),
      ←mul_assoc,←rpow_add hδ]
    congr 2
    unfold Jump.tailExp Bands.Qr
    ring
  rw [← he]
  exact hl.le

theorem lemma212_by_ordered_limits : Lemma212.{u} := by
  intro a ha hΛ μ τ hτ T _ Ω m P hP 𝓕 N X Y u₀ v hn hx hy L hL
  rw [Projection.raw_lambda ha] at hΛ
  have hu := (dynamics_iff hn ha).mp hx
  have hv := (dynamics_iff hn ha).mp hy
  apply (Details.critical_limit SPDE.spatialWeight T hu hv ha hτ hΛ hL).congr'
  filter_upwards [self_mem_nhdsWithin] with H hH
  apply congrArg (· / H)
  refine setIntegral_congr_fun measurableSet_Ioc ?_
  intro h hh
  let q := Jump.Tune.atH a hL H
  have he : q.δ = H^gamma a := Jump.Tune.atH_δ a hL (show 0 < H from hH)
  rw [← he]
  exact (lowSum_average q ha hτ.le hh.1 hn hx hy T).symm

end Manuscript

#print axioms Manuscript.lemma211_by_layers
#print axioms Manuscript.lemma212_by_ordered_limits

