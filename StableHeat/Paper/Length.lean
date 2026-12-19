import StableHeat.Paper.Version
import StableHeat.Main

/-! The observation following Theorem 1.2. The two laws agree, yet the set of times of disagreement can have positive length. -/
noncomputable section
namespace StableHeat.Paper
open Real Set MeasureTheory Filter Topology Function SPDE Poisson Joint Heat
open scoped ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t r C : ℝ} {X Y : Path Ω} {u v : Density Ω} {N : Noise a P ℱ} {μ : State}
  {σ : Ω → ℝ} {τ : ℕ → Ω → ℝ} {f : ℝ → ℝ}
variable [IsProbabilityMeasure P]

def duration (X Y : Path Ω) (w : Ω) :=
  volume.real {s | s ∈ Icc (1:ℝ) 3 ∧ X s w ≠ Y s w}

lemma expected_duration (h : Measurable (fun z : Ω × ℝ => X z.2 z.1))
    (k : Measurable (fun z : Ω × ℝ => Y z.2 z.1)) :
    (∫ w, duration X Y w ∂P) = ∫ s in Icc (1:ℝ) 3, P.real {w | X s w ≠ Y s w} := by
  classical
  let F := fun w s => if X s w ≠ Y s w then (1:ℝ) else 0
  have hm : Measurable (uncurry F) := Measurable.ite (state_equal h k).compl
    measurable_const measurable_const
  let L := Icc (1:ℝ) 3
  have hj : Integrable (uncurry F) (P.prod (volume.restrict L)) :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun z => by
      simp only [uncurry,F]; split <;> simp)
  refine Eq.trans ?_ ((integral_integral_swap (f := F) hj).trans ?_)
  · refine integral_congr_ae (ae_of_all _ fun w => ?_)
    let A := {s | X s w ≠ Y s w}
    have hA : MeasurableSet A := measurable_prodMk_left (state_equal h k).compl
    have e : F w = A.indicator (fun _ => 1) := by ext; simp [F,A,indicator_apply]
    dsimp only
    rw [e,integral_indicator hA,setIntegral_const,smul_eq_mul,mul_one,
      measureReal_restrict_apply hA]
    exact congrArg volume.real (by ext; simp [A,L,and_comm])
  · refine integral_congr_ae (ae_of_all _ fun s => ?_)
    let A := {w | X s w ≠ Y s w}
    have hA : MeasurableSet A := measurable_prodMk_right (state_equal h k).compl
    have e : (fun w => F w s) = A.indicator (fun _ => 1) := by ext; simp [F,A,indicator_apply]
    dsimp only
    rw [e,integral_indicator hA,setIntegral_const,smul_eq_mul,mul_one]

lemma duration_pos (h : 0 < ∫ w, duration X Y w ∂P) :
    0 < P.real {w | 0 < duration X Y w} := by
  refine lt_of_le_of_ne measureReal_nonneg fun hh => h.ne' ?_
  apply integral_eq_zero_of_ae
  have hz := (measureReal_eq_zero_iff (measure_ne_top P _)).mp hh.symm
  have he : ∀ᵐ w ∂P, ¬ 0 < duration X Y w := ae_iff.mpr (by simpa using hz)
  filter_upwards [he] with w hw
  exact le_antisymm (not_lt.mp hw) measureReal_nonneg

/-- Simultaneous common noise, equality in law, and strict separation.
The mass comparison already holds at the deterministic time 7/4. -/
def Witness (a : ℝ) (μ : State) : Prop :=
  ∃ X Y u v, WeakSolution (rain a) μ X u ∧ WeakSolution (rain a) μ Y v ∧
    (Q a).map (samples X) = (Q a).map (samples Y) ∧
    0 < (Q a).real {w | mass (X (7/4) w) ≠ mass (Y (7/4) w)} ∧
    (∫ w, duration X Y w ∂Q a) = (∫ s in Icc (1:ℝ) 3, (Q a).real {w | X s w ≠ Y s w}) ∧
    0 < (∫ s in Icc (1:ℝ) 3, (Q a).real {w | X s w ≠ Y s w}) ∧
    0 < (Q a).real {w | 0 < duration X Y w}

theorem witness (ha : a ∈ Ioo (1:ℝ) 2) (hc : critical < a) (hm : 0 < mass μ) :
    Witness a μ := by
  obtain ⟨_,_,R,S,hp,ht⟩ := separated_runs ha ((critical_regimes ha).2.mpr hc)
    (fun he => hm.ne' ((mass_zero _).mpr he))
  have hd := expected_duration (P := Q a) (X := R.state) (Y := S.state) R.state_joint S.state_joint
  exact ⟨_,_,_,_,(weakSolution_iff ha).mpr R.solution,(weakSolution_iff ha).mpr S.solution,
    R.solution.same_law S.solution ha,hp,hd,ht,duration_pos (ht.trans_eq hd.symm)⟩

theorem point_mass (ha : a ∈ Ioo (1:ℝ) 2) (hc : critical < a) (x : ℝ) :
    Witness a (Cut.atom x) := by
  apply witness ha hc
  rw [← eval_one,Cut.eval_atom]
  exact one_pos

end StableHeat.Paper

