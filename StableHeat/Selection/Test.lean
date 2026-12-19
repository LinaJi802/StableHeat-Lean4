import StableHeat.Selection.Observation

/-! Measurable density windows and enlarged closed screening tests. -/
noncomputable section
namespace StableHeat.Selection
open Set Real MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Mix (grid grid_pos grid_le grid_lim grid_anti pulse pulse_pos Bounds Pass ledger)
open scoped ENNReal NNReal
variable {a b c d s t r h ε x y z η L C B β k D R : ℝ} {μ ν : State} {j i : ℕ}
  {ω : World} {p q : Mark} {H : Bounds} {u : ℕ → State} {e : ℕ → ℝ}


def relax (H : Bounds) : Bounds :=
  ⟨H.c₁/2,2*H.c₂,2*H.c₃,H.C₀+1,half_pos H.p₁,mul_pos two_pos H.p₂,
    mul_pos two_pos H.p₃,add_pos H.p₀ one_pos⟩

variable {E : Type*} [MeasurableSpace E] {m : E → State} {f g : E → ℝ}

lemma mledger (a L i) (hm : Measurable m) (hf : Measurable f) :
    Measurable fun z => ledger a L (f z) i (m z) := by
  refine Finset.measurable_fun_sum _ fun j _ => measurable_const.sub ?_
  apply Measurable.exp
  apply Measurable.neg
  refine Physical.param_eval hm (f := fun z => Mix.center (f z)
    (Mix.test a (grid (j+1)) (fun y => L*exp (-(1/64)*y^2)))) ?_
  unfold Function.uncurry Mix.center Mix.test
  fun_prop

lemma mpass (H a L η j) (hf : Measurable f) (hm : Measurable m) (hg : Measurable g) :
    MeasurableSet {z | Pass H a L η j (f z) (m z) (g z)} := by
  simp only [Pass,ofPred_and,ofPred_forall]
  exact (measurableSet_Icc.preimage (hg.const_mul _)).inter
    ((measurableSet_le (Cut.mass_meas.comp hm) measurable_const).inter
      (MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
        measurableSet_le (mledger _ _ _ hm hf) measurable_const))

lemma pass_eventually {ι : Type*} {l : Filter ι} {v : ι → State} {w : ι → ℝ}
    (hv : Tendsto v l (𝓝 μ)) (hw : Tendsto w l (𝓝 y))
    (hL : 0 ≤ L) (hp : Pass H a L η j x μ y) :
    ∀ᶠ n in l, Pass (relax H) a L η j x (v n) (w n) := by
  have hn := hw.const_mul (pulse a (grid j))
  have hl : ∀ᶠ n in l, ∀ i ≤ j, ledger a L x i (v n) ≤ η*i+(H.C₀+1) := by
    refine (eventually_all_finite (finite_Iic j)).mpr fun i hi => ?_
    exact (Cut.ledger_lim hv (tendsto_const_nhds (x := x)) a hL i).eventually
      (ge_mem_nhds (by linarith only [hp.2.2 i hi]))
  filter_upwards [hn.eventually (le_mem_nhds ((half_lt_self H.p₁).trans_le hp.1.1)),
    hn.eventually (ge_mem_nhds (show pulse a (grid j)*y < 2*H.c₂ by linarith only [H.p₂,hp.1.2])),
    ((mass_cont.tendsto _).comp hv).eventually (ge_mem_nhds
      (show mass μ < 2*H.c₃ by linarith only [H.p₃,hp.2.1])),hl] with i h₁ h₂ h₃ h₄
  exact ⟨⟨h₁,h₂⟩,h₃,h₄⟩

def candidate (a d : ℝ) (μ : State) (H : Bounds) (L η : ℝ) (j : ℕ) (t x : ℝ) :=
  {ω | Pass H a L η j x (Cut.state a d μ t ω) (Cut.density a d μ t ω x)}

lemma mcandidate (a d μ H L η j t x) : MeasurableSet (candidate a d μ H L η j t x) :=
  mpass _ _ _ _ _ measurable_const (Cut.mstate _ _ _ measurable_const measurable_id')
    ((Cut.predictable _ _ _).sample _ _)

end StableHeat.Selection
