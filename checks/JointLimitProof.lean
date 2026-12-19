import checks.FourthProof
import checks.EnvelopeByStopping
import checks.CoupledSeparation
import checks.SampledMulti
import checks.SecondProof

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

open StableHeat SPDE Restart

theorem proposition44_by_joint_limit : Proposition44 := by
  intro a ha hl μ hμ
  obtain ⟨Ω,m,P,hP,𝓕,R,X,Y,v,w,hx,hy,_,hg,_⟩ :=
    Mesh.Coupled.separation ha hl hμ
  exact ⟨Ω,m,P,hP,𝓕,R.N,X,Y,v,w,noise R,(solution_iff R ha).mpr hx,
    (solution_iff R ha).mpr hy,hg⟩

theorem main_by_joint_limit : Manuscript.Theorem12.{u} := by
  obtain ⟨hc,hd,_,he,hl,hr⟩ := threshold
  have ha := critical_spec.domain
  have eqn {a : ℝ} (h : a ∈ Ioo (1:ℝ) 2) : Manuscript.Λ a = Lambda a :=
    Statement.eigenvalue_eq h
  refine ⟨hc.congr (fun _ h => eqn h),?_,critical,ha,(eqn ha).trans he,?_,hl,hr,?_,?_,?_⟩
  · intro a h b k hab
    rw [eqn h,eqn k]
    exact hd h k hab
  · intro a h hk
    exact critical_spec.unique a h ((eqn h).symm.trans hk)
  · intro a h₁ h₂ μ Ω m P hP 𝓕 N hn X Y v w hx hy
    have h : a ∈ Ioo (1:ℝ) 2 := ⟨h₁,h₂.trans_lt ha.2⟩
    have hu := (Manuscript.dynamics_iff hn h).mp hx
    have hv := (Manuscript.dynamics_iff hn h).mp hy
    filter_upwards [Manuscript.Details.ordered_unique h ((critical_regimes h).1.mpr h₂) μ
      (Manuscript.bundle hn).extend.toNoise hu hv] with z hz t
    simpa only [Real.toNNReal_coe] using hz t t.coe_nonneg
  · intro a h₁ h₂ μ hm
    have h : a ∈ Ioo (1:ℝ) 2 := ⟨ha.1.trans h₁,h₂⟩
    have hb : Manuscript.Λ a < 1 := (eqn h).trans_lt ((critical_regimes h).2.mpr h₁)
    have hμ : μ ≠ 0 := fun h' => (hm.trans_eq (eval_one μ)).ne' ((mass_zero _).mpr h')
    obtain ⟨Ω,m,P,hP,𝓕,R,X,Y,v,w,hx,hy,_,hg,_⟩ := Mesh.Coupled.separation h hb hμ
    exact ⟨Ω,m,P,hP,𝓕,R.N,X,Y,v,w,Manuscript.noise R,(Manuscript.solution_iff R h).mpr hx,
      (Manuscript.solution_iff R h).mpr hy,hg⟩
  intro a h Ω m P hP 𝓕 N hn
  refine ⟨(Manuscript.dynamics_iff hn h).mpr (zero_solves _ h.1),?_⟩
  intro X v hx
  filter_upwards [((Manuscript.dynamics_iff hn h).mp hx).zero_path] with z hz t
  simpa only [Real.toNNReal_coe] using hz t t.coe_nonneg

end Manuscript

#print axioms Manuscript.proposition44_by_joint_limit
#print axioms Manuscript.main_by_joint_limit

