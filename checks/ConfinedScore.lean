import checks.BoxTailControl
import StableHeat.Randomized.Mean

noncomputable section
namespace StableHeat.Selection.Randomized
open Real Set MeasureTheory Filter Topology Heat SPDE Cloud Mix
open scoped ENNReal NNReal

variable {a L η d t c r ε x y z : ℝ} {μ ν : State} {J i n : ℕ} {H : Bounds}
  {U : Rule} {R : ℕ → ℝ} {C B : ℝ≥0}

def escapeSet (a d : ℝ) (μ : State) (t : ℝ) (R : ℕ → ℝ) :=
  ⋃ k, {ω | Cut.state a d μ t ω (tailBox R k)ᶜ ≤ budget k}ᶜ

lemma escape_bound (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (ht : t ∈ Icc (1:ℝ) 2) (hR : screensTails μ B R) :
    base a (escapeSet a d μ t R) ≤ B := by
  refine (measure_iUnion_le _).trans ((tsum_le_tsum (fun k => ?_)).trans_eq (budget_sum B))
  exact Loeb.mass_markov (Cut.mstate a d μ measurable_const measurable_id')
    measurableSet_Icc.compl
    ((Joint.mass_lintegral ha hd μ (zero_le_one.trans ht.1) measurableSet_Icc.compl).trans_le
      (diffuse_two ht μ _)) (budget_pos k) (hR k)

lemma escape_meas (a d μ t R) : MeasurableSet (escapeSet a d μ t R) :=
  MeasurableSet.iUnion fun k => ((Loeb.mevent (E := ℝ) measurableSet_Icc.compl
    (budget k)).preimage (Cut.mstate a d μ measurable_const measurable_id')).compl

def restrictRule (H : Bounds) (L η : ℝ) (J : ℕ) (R : ℕ → ℝ) : Rule :=
  ⟨H,L,η,J,confined (2*H.c₃).toNNReal R,confined_compact ..,confined_meas ..⟩

def bare (H : Bounds) (a L η : ℝ) (J : ℕ) (x : ℝ) (ν : State) (v : ℝ) :=
  taper H η J (observe a L J x ν v)

lemma bare_meas {E : Type*} [MeasurableSpace E] {f g : E → ℝ} {m : E → State}
    (H a L η J) (hf : Measurable f) (hm : Measurable m) (hg : Measurable g) :
    Measurable fun e => bare H a L η J (f e) (m e) (g e) :=
  (taper_cont H η J).measurable.comp ((hg.const_mul _).prodMk
    ((Cut.mass_meas.comp hm).prodMk (Measurable.of_eval fun i => mledger a L i hm hf)))

lemma preserve_grade {ω : World} (hw : ω ∉ escapeSet a d μ t R)
    (H L η J x v) :
    grade (restrictRule H L η J R) a x (Cut.state a d μ t ω) v =
      bare H a L η J x (Cut.state a d μ t ω) v := by
  unfold grade
  split
  · rfl
  rename_i h
  symm
  refine le_antisymm (le_of_not_gt fun hp => h ⟨?_,?_⟩) (taper_range ..).1
  · apply NNReal.coe_le_coe.mp
    change mass _ ≤ ((2*H.c₃).toNNReal : ℝ)
    rw [Real.coe_toNNReal _ (mul_pos two_pos H.p₃).le]
    exact (taper_pos hp).2.1
  exact fun k => not_not.mp fun hn => hw (mem_iUnion.mpr ⟨k,hn⟩)

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.escape_bound
#print axioms StableHeat.Selection.Randomized.escape_meas
#print axioms StableHeat.Selection.Randomized.preserve_grade

