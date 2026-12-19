import checks.UniformDensity
import checks.Contract

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

open StableHeat

variable {a s τ b c C J η h x y : ℝ} {μ : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} {N : Ω → Measure Mark} {X : Path Ω} {v : Density Ω}
  {Ω' : Type*} [m' : MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {𝓖 : Filtration ℝ≥0 m'} {N' : Ω' → Measure Mark} {Y : Path Ω'} {u₀ : Density Ω'}

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
lemma MomentBound.transfer {U : Ω → ℝ} {V : Ω' → ℝ}
    (ht : IdentDistrib (fun w => exp (-(U w/b)) * smooth X s (c*h) x w)
      (fun w => exp (-(V w/b)) * smooth Y s (c*h) x w) P Q)
    (hb : MomentBound P X a c C s h b x U) : MomentBound Q Y a c C s h b x V :=
  ⟨ht.integrable_snd hb.1,ht.integral_eq.symm.trans_le hb.2⟩

theorem lemma26 : Lemma26.{u} := by
  intro a ha μ τ hτ
  refine ⟨?_,uniform_small ha μ hτ⟩
  intro c hc J
  obtain ⟨Ω,m,P,hP,𝓕,N,X,v,hn,S⟩ := existence a ha μ
  obtain ⟨C,hC,h₁,h₂⟩ := Statement.joint ((solution_iff (bundle hn) ha).mp S) ha hc J hτ
  refine ⟨C,hC,?_⟩
  intro Ω' m' Q hQ 𝓖 N' Y u₀ hn' S'
  constructor
  · intro s hs h hh b hb x y hj η hη
    have he := (state_distribution ha hn S hn' S' s.toNNReal).comp
      ((((heatMeasure_meas η y).div_const b).neg.exp).mul (heatMeasure_meas (c*h) x))
    exact MomentBound.transfer (X := X) (U := smooth X s η y) he (h₁ s hs h hh b hb x y hj η hη)
  filter_upwards [h₂,point_distribution ha hn S hn' S'] with z hz hd hs h hh b hb x hj
  have he := hd.comp (((measurable_snd.div_const b).neg.exp).mul
    ((heatMeasure_meas (c*h) x).comp measurable_fst))
  exact MomentBound.transfer (X := X) (U := fun w => v z.1.toNNReal w z.2)
    he (hz hs h hh b hb x hj)

theorem proposition27 : Proposition27.{u} := by
  intro a ha h μ Ω m P hP 𝓕 N hn X Y v w hx hy
  exact Statement.uniqueness ha h ((solution_iff (bundle hn) ha).mp hx)
    ((solution_iff (bundle hn) ha).mp hy)

theorem proposition214 : Proposition214 := enclosure

end Manuscript

#print axioms Manuscript.lemma26
#print axioms Manuscript.proposition27
#print axioms Manuscript.proposition214

