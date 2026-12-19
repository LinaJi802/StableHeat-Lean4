import checks.FourthProof
import checks.ConditionedEnvelope
import checks.ConditionedOrders
import checks.SampledMulti
import checks.SecondProof

noncomputable section
namespace StableHeat.Cut.Concentration
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w : World}
  {u v : States} {X Y : ℝ → States} {i j n : ℕ} {H : Target}

open Selection Selection.Randomized
open Function (uncurry)
variable {U : Rule} {c : Coins} {p q : Mark} {ω : World} {S : Finset Mark}
  {E : Type*} [MeasurableSpace E] {W : E → World} {g : E → Coins} {P : E → Mark}

open Joint

open HalfLine Statement

theorem separation_by_conditioning (ha : a ∈ Ioo (1:ℝ) 2) (hl : eigenvalue a < 1) (hμ : μ ≠ 0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (𝓖 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (N : HalfLine.Rain a P 𝓖)
      (X Y : Process Ω) (u v : SpaceDensity Ω),
      WeakEquation N μ X u ∧ WeakEquation N μ Y v ∧
      P.map (fun w t => X t w) = P.map (fun w t => Y t w) ∧
      0 < (∫ s in Icc (1:ℝ) 3, P.real {w | X s.toNNReal w ≠ Y s.toNNReal w}) ∧
      (∫ w, duration X Y w ∂P) =
        (∫ s in Icc (1:ℝ) 3, P.real {w | X s.toNNReal w ≠ Y s.toNNReal w}) ∧
      0 < P.real {w | 0 < duration X Y w} ∧
      ∃ ξ > 0, ξ ≤ P.real {w | ξ ≤ |integrated X w - integrated Y w|} := by
  rw [eigenvalue_eq ha] at hl
  obtain ⟨D,E,R,S,ξ,hξ,_,h⟩ := gap_runs_by_conditioning ha hl hμ
  have hx := restrict_solution (R := Counting.toRain (rain a))
    ((Paper.weakSolution_iff ha).mpr R.solution)
  have hy := restrict_solution (R := Counting.toRain (rain a))
    ((Paper.weakSolution_iff ha).mpr S.solution)
  have hi := positive_duration R S hξ h
  have ht := Paper.expected_duration (P := Q a) (X := R.state) (Y := S.state)
    R.state_joint S.state_joint
  have hj : (∫ s in Icc (1:ℝ) 3, (Q a).real
      {w | R.state s.toNNReal w ≠ S.state s.toNNReal w}) =
      ∫ s in Icc (1:ℝ) 3, (Q a).real {w | R.state s w ≠ S.state s w} := by
    refine setIntegral_congr_fun measurableSet_Icc (fun t hv => ?_)
    simp only [Real.coe_toNNReal _ (zero_le_one.trans hv.1)]
  refine ⟨_,_,_,inferInstance,_,_,_,_,_,_,(weakEquation_iff ha).mpr hx,
    (weakEquation_iff ha).mpr hy,hx.same_law hy ha,hi.trans_eq hj.symm,?_,?_,ξ,hξ,?_⟩
  · simpa only [duration_eq] using ht.trans hj.symm
  · simpa only [duration_eq] using
      (Paper.duration_pos (X := R.state) (Y := S.state) (hi.trans_eq ht.symm))
  simpa only [integrated_eq] using h

end StableHeat.Cut.Concentration

namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

open StableHeat SPDE Restart

theorem proposition44_by_conditioning : Proposition44 := by
  intro a ha hl μ hμ
  obtain ⟨Ω,m,P,hP,𝓕,R,X,Y,v,w,hx,hy,_,hg,_⟩ :=
    StableHeat.Cut.Concentration.separation_by_conditioning ha hl hμ
  exact ⟨Ω,m,P,hP,𝓕,R.N,X,Y,v,w,noise R,(solution_iff R ha).mpr hx,
    (solution_iff R ha).mpr hy,hg⟩

theorem main_by_conditioning : Manuscript.Theorem12.{u} := by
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
    obtain ⟨Ω,m,P,hP,𝓕,R,X,Y,v,w,hx,hy,_,hg,_⟩ := Cut.Concentration.separation_by_conditioning h hb hμ
    exact ⟨Ω,m,P,hP,𝓕,R.N,X,Y,v,w,Manuscript.noise R,(Manuscript.solution_iff R h).mpr hx,
      (Manuscript.solution_iff R h).mpr hy,hg⟩
  intro a h Ω m P hP 𝓕 N hn
  refine ⟨(Manuscript.dynamics_iff hn h).mpr (zero_solves _ h.1),?_⟩
  intro X v hx
  filter_upwards [((Manuscript.dynamics_iff hn h).mp hx).zero_path] with z hz t
  simpa only [Real.toNNReal_coe] using hz t t.coe_nonneg

end Manuscript

#print axioms StableHeat.Cut.Concentration.separation_by_conditioning
#print axioms Manuscript.proposition44_by_conditioning
#print axioms Manuscript.main_by_conditioning

