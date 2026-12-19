import checks.JumpAverages
import checks.Contract

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

open StableHeat


open Remainders

theorem lemma210 : Lemma210.{u} := by
  intro a ha
  refine ⟨pointwise_estimate ha,?_⟩
  intro μ τ hτ T _ Ω m P hP 𝓕 N X Y u₀ v hn hx hy
  have hu := (dynamics_iff hn ha).mp hx
  have hv := (dynamics_iff hn ha).mp hy
  obtain ⟨C,hC,hb⟩ := Jump.Tune.comp_average SPDE.spatialWeight T hu hv ha hτ
  refine ⟨C,hC,?_⟩
  intro δ hδ L hL h hh hs
  let q : Jump.Tune := ⟨δ,L,hδ,hL⟩
  obtain ⟨h₁,h₂⟩ := both_terms q ha hτ.le hh hn hx hy T
  refine ⟨(q.J_int SPDE.spatialWeight T hu hv ha hτ.le hh).congr h₁.symm,
    (q.S_int SPDE.spatialWeight hu hv ha hτ.le hh T).congr h₂.symm,?_⟩
  rw [rate_agrees ha]
  refine (integral_congr_ae h₁).trans_le ((hb q h hh hs).trans_eq ?_)
  exact congrArg (fun r => 512*r + C*Jump.heatPow a h*q.scale a) (integral_congr_ae h₂.symm)

lemma highSum_eq (q : Jump.Tune) (a h x) (f g : ℝ → ℝ) :
    highSum a q.δ q.L h x f g = q.source a h x f g := by
  simp only [highSum,total_eq,Remainders.kernel]
  rfl

theorem lemma211 : Lemma211.{u} := by
  intro a ha
  constructor
  · intro δ hδ L hL A hA D u hu v hv
    let q : Jump.Tune := ⟨δ,L,hδ,hL⟩
    change coefficient a q.δ q.L D A u v ≤ _
    rw [coefficient_eq q (zero_lt_one.trans ha.1) hu hv]
    exact q.high_point ha hA D hu hv
  intro μ τ hτ T _ Ω m P hP 𝓕 N X Y u₀ v hn hx hy
  obtain ⟨C,hC,hb⟩ := Jump.Tune.source_budget SPDE.spatialWeight T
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
    rw [rate_agrees ha,mul_rpow q.L_pos.le hδ.le,mul_comm (L^Jump.tailExp a),
      ←mul_assoc,←rpow_add hδ]
    congr 2
    unfold Jump.tailExp Bands.Qr
    ring
  rw [← he]
  exact hl.le

end Manuscript

#print axioms Manuscript.lemma210
#print axioms Manuscript.lemma211

