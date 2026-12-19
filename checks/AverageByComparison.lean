import checks.WindowUniform

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

open StableHeat

lemma smooth_average {Ω : Type*} (X : Path Ω) (s h y : ℝ) :
    smooth X s h y = fun w => SPDE.M h y (X s.toNNReal w) :=
  Statement.average_eq s h y

lemma moment_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Path Ω)
    {a : ℝ} (ha : a ∈ Ioo (1:ℝ) 2) (c C s h b x) (Y : Ω → ℝ) :
    MomentBound P X a c C s h b x Y ↔
      SPDE.JointBound P (fun r => X r.toNNReal) a c C s h b x Y := by
  rw [MomentBound,Projection.raw_rate ha,smooth_average]
  rfl

/-- Direct uniform proof via the classical difference quotient, followed by
monotone convergence in ε and dominated convergence in η. -/
theorem lemma26_by_comparison : Lemma26.{u} := by
  intro a ha μ τ hτ
  constructor
  · intro c hc J
    obtain ⟨C,hC,h⟩ := Details.joint_positive.{u} ha μ hτ hc J
    refine ⟨C,hC,?_⟩
    intro Ω m P hP 𝓕 N X v hn S
    have H := (dynamics_iff hn ha).mp S
    constructor
    · intro s hs r hr b hb x y hj η hη
      rw [moment_iff P X ha,smooth_average]
      exact h H s hs r hr b hb x y hj η hη
    filter_upwards [H.density_point] with z hz hs r hr b hb x hj
    rw [moment_iff P X ha]
    have hv := Details.zero_average (h:=r) (a:=a) (c:=c) (s:=z.1) (y:=z.2) (x:=x) (b:=b) (C:=C) H hz hc hr
      ((rpow_pos_of_pos hr (γ a)).trans_le hb)
      (h H z.1 hs r hr b hb x z.2 hj)
    exact hv
  obtain ⟨C,hC,h⟩ := Details.window_uniform.{u} ha μ hτ
  refine ⟨C,hC,?_⟩
  intro Ω m P hP 𝓕 N X v hn S s hs r hr b hb x
  rw [smooth_average,Projection.raw_rho ha,Projection.raw_lambda ha]
  exact h ((dynamics_iff hn ha).mp S) s hs r hr b hb x

end Manuscript

#print axioms Manuscript.smooth_average
#print axioms Manuscript.moment_iff
#print axioms Manuscript.lemma26_by_comparison

