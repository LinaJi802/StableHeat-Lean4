import StableHeat.HalfLine.Marginal
import StableHeat.Area.Density

/-! Proposition 4.4 and the observation after Theorem 1.2. Even the integrals of total mass on [1,3] can differ. -/
noncomputable section
namespace StableHeat.HalfLine
open Set Real MeasureTheory ProbabilityTheory Function Filter Topology Poisson SPDE
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {𝓖 : Filtration ℝ≥0 m} {a s t : ℝ} {A : Set Ω}

open Joint (Q rain)

def integrated (X : Process Ω) (w : Ω) :=
  ∫ s in Icc (1:ℝ) 3, mass (X s.toNNReal w)

def duration (X Y : Process Ω) (w : Ω) :=
  volume.real {s : ℝ | s ∈ Icc (1:ℝ) 3 ∧ X s.toNNReal w ≠ Y s.toNNReal w}

omit m in
lemma integrated_eq (X : Path Ω) (w : Ω) :
    integrated (fun t => X t) w = Area.area X w := by
  refine setIntegral_congr_fun measurableSet_Icc (fun r hr => ?_)
  simp only [Real.coe_toNNReal _ (zero_le_one.trans hr.1)]

omit m in
lemma duration_eq (X Y : Path Ω) (w : Ω) :
    duration (fun t => X t) (fun t => Y t) w = Paper.duration X Y w := by
  unfold duration Paper.duration
  congr 1
  ext r
  simp only [mem_ofPred_eq]
  exact and_congr_right fun hr => by simp only [Real.coe_toNNReal _ (zero_le_one.trans hr.1)]

def Witness (a : ℝ) (μ : State) : Prop :=
  ∃ X Y u v, Solves (down (Counting.toRain (rain a))) μ X u ∧
    Solves (down (Counting.toRain (rain a))) μ Y v ∧
    (Q a).map (fun w t => X t w) = (Q a).map (fun w t => Y t w) ∧
    0 < (Q a).real {w | mass (X (7/4) w) ≠ mass (Y (7/4) w)} ∧
    (∃ ξ > 0, ξ < (Q a).real {w | ξ < |integrated X w - integrated Y w|}) ∧
    (∫ w, duration X Y w ∂Q a) =
      (∫ s in Icc (1:ℝ) 3, (Q a).real {w | X s.toNNReal w ≠ Y s.toNNReal w}) ∧
    0 < (∫ s in Icc (1:ℝ) 3, (Q a).real {w | X s.toNNReal w ≠ Y s.toNNReal w}) ∧
    0 < (Q a).real {w | 0 < duration X Y w}

theorem separation (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) {μ} (hμ : μ ≠ 0) :
    Witness a μ := by
  obtain ⟨_,_,R,S,he,hi⟩ := Joint.separated_runs ha hl hμ
  obtain ⟨ξ,hξ,h,_⟩ := Area.persist_both R S he
  have hx := restrict_solution (R := Counting.toRain (rain a))
    ((Paper.weakSolution_iff ha).mpr R.solution)
  have hy := restrict_solution (R := Counting.toRain (rain a))
    ((Paper.weakSolution_iff ha).mpr S.solution)
  have ht := Paper.expected_duration (P := Q a) (X := R.state) (Y := S.state)
    R.state_joint S.state_joint
  have hj : (∫ s in Icc (1:ℝ) 3, (Q a).real
      {w | R.state s.toNNReal w ≠ S.state s.toNNReal w}) =
      ∫ s in Icc (1:ℝ) 3, (Q a).real {w | R.state s w ≠ S.state s w} := by
    refine setIntegral_congr_fun measurableSet_Icc (fun r hr => ?_)
    simp only [Real.coe_toNNReal _ (zero_le_one.trans hr.1)]
  refine ⟨_,_,_,_,hx,hy,hx.same_law hy ha,?_,⟨ξ,hξ,?_⟩,?_,hi.trans_eq hj.symm,?_⟩
  · simpa using he
  · simpa only [integrated_eq] using h
  · simpa only [duration_eq] using ht.trans hj.symm
  · simpa only [duration_eq] using
      (Paper.duration_pos (X := R.state) (Y := S.state) (hi.trans_eq ht.symm))

theorem witness (ha : a ∈ Ioo (1:ℝ) 2) (hc : critical < a) {μ} (hm : 0 < mass μ) :
    Witness a μ :=
  separation ha ((critical_regimes ha).2.mpr hc) (fun h => hm.ne' ((mass_zero _).mpr h))

theorem point_mass (ha : a ∈ Ioo (1:ℝ) 2) (hc : critical < a) (x : ℝ) :
    Witness a (Cut.atom x) := by
  apply witness ha hc
  rw [← eval_one,Cut.eval_atom]
  exact one_pos

end StableHeat.HalfLine

