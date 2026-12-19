import checks.RankFiltration

noncomputable section
namespace StableHeat.Cut.Ranked
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat ProbabilityTheory
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
open Selection Selection.Randomized Concentration
open Function (uncurry)
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w ω : World}
  {u v : States} {i j k l n : ℕ} {H : Target} {U : Rule} {c : Coins}
  {p q : Mark} {S : Finset Mark} {o : Outcome} {A E : Set Outcome}
  {Λ : Type*} [MeasurableSpace Λ] {W : Λ → World} {g : Λ → Coins} {P Q : Λ → Mark}

def through (a : ℝ) (j k : ℕ) (t : ℝ) (w : World) (F : Mark → ℝ≥0∞) :=
  collect a j k w (fun p => flag (p.1 ≤ t) * F p)

lemma through_mark (a j k w F) (hp : t < p.1) :
    through a j k t (mark a w p) F = through a j k t w F := by
  unfold through collect
  rw [add_N,lintegral_add_measure,lintegral_dirac]
  dsimp only
  rw [no (not_le.mpr hp),zero_mul,mul_zero,add_zero]
  apply lintegral_congr
  intro q
  by_cases h : q.1 ≤ t
  · rw [atRank,atRank,index_insert a j w (h.trans hp.le)]
  rw [no h,zero_mul,mul_zero,mul_zero]

lemma through_read (a j k t) {F : Mark → ℝ≥0∞} (hf : Measurable F) :
    Measurable[flow a t] (fun w => through a j k t w F) :=
  past_map (mcollect a j k ((mflag (measurableSet_le measurable_fst measurable_const)).mul hf))
    fun w _ h => through_mark a j k w F h

def seen (a : ℝ) (j k : ℕ) (t : ℝ) := {w | through a j k t w (fun _ => 1) ≠ 0}

lemma seen_read (a j k t) : MeasurableSet[flow a t] (seen a j k t) :=
  ((through_read a j k t measurable_const) (measurableSet_singleton 0)).compl

lemma seen_mono (a j k) (h : s ≤ t) : seen a j k s ⊆ seen a j k t := by
  intro w hw
  refine ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hw) (lintegral_mono ?_))
  intro q
  refine mul_le_mul' le_rfl (mul_le_mul' ?_ le_rfl)
  by_cases hq : q.1 ≤ s
  · rw [yes hq,yes (hq.trans h)]
  rw [no hq]
  exact zero_le

lemma seen_on_insert (hp : atRank a j k (mark a w p) p) :
    mark a w p ∈ seen a j k p.1 := by
  change through a j k p.1 (mark a w p) (fun _ => 1) ≠ 0
  unfold through collect
  rw [add_N,lintegral_add_measure,lintegral_dirac,yes hp]
  dsimp only
  rw [yes (le_refl p.1)]
  simp

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.through_mark
#print axioms StableHeat.Cut.Ranked.through_read
#print axioms StableHeat.Cut.Ranked.seen_mono
#print axioms StableHeat.Cut.Ranked.seen_on_insert

