import checks.FirstMoments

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

/-- The remaining lifetime, truncated at zero if the first trial has ended. -/
def leftTime (j : ℕ) (p q : Mark) := horizon j - min (q.1-p.1) (horizon j)

lemma leftTime_nn (j p q) : 0 ≤ leftTime j p q := sub_nonneg.mpr (min_le_right ..)

def stopped (a d : ℝ) (μ : State) (j : ℕ) (p q : Mark) (ω : World) : States :=
  curve a d μ j (mark a ω q) p (min (q.1-p.1) (horizon j))

def observed (a d : ℝ) (μ : State) (j : ℕ) (p q : Mark) (ω : World) : TwoSeeds :=
  (stopped a d μ j p q ω,laterSeed a d μ j ω p q)

lemma observed_past (a d μ j p q) : Measurable[flow a q.1] (observed a d μ j p q) := by
  let s := p.1 + min (q.1-p.1) (horizon j)
  have hs : s ≤ q.1 := by dsimp [s];linarith only [min_le_left (q.1-p.1) (horizon j)]
  have hm := (adapted a d μ s).mono ((flow a).mono hs) le_rfl
  exact ((hm.comp ((adding_past a (hiPoint a j p) q.1).comp (adding_past a q q.1))).prodMk
    (hm.comp ((adding_past a (loPoint a j p) q.1).comp (adding_past a q q.1)))).prodMk
      (second_past a d μ j p q).snd

lemma earlier_path (ha : 0 < a) (hd : 0 ≤ d)
    (ht : p.1 < q.1) (hq : eligible a j q)
    (h₁ : Cut.Good a d μ (mark a ω (hiPoint a j p)))
    (h₂ : Cut.Good a d μ (mark a ω (loPoint a j p)))
    (he : N ϖ = recent q.1 (N ω)) (hr : 0 ≤ r) :
    curve a d μ j (mark a ω q) p (q.1-p.1+r) = evolve a d (earlier a d μ j ω p q) r ϖ := by
  have hi := arrive ha hd h₁ (positive_time (p := q) hq) (positive_jump hq).le
    (same_tail (p := hiPoint a j p) ht.le he)
  have lo := arrive ha hd h₂ (positive_time (p := q) hq) (positive_jump hq).le
    (same_tail (p := loPoint a j p) ht.le he)
  rw [curve,mark_comm a ω q (hiPoint ..),mark_comm a ω q (loPoint ..),
    show p.1+(q.1-p.1+r) = q.1+r by ring]
  exact Prod.ext (hi.state_eq hr) (lo.state_eq hr)

lemma later_path (ha : 0 < a) (hd : 0 ≤ d)
    (ht : p.1 < q.1) (hq : eligible a j q) (hw : Cut.Good a d μ (mark a ω p))
    (he : N ϖ = recent q.1 (N ω)) (hr : 0 ≤ r) :
    curve a d μ j (mark a ω p) q r = evolve a d (laterSeed a d μ j ω p q) r ϖ := by
  obtain ⟨h₁,h₂⟩ := full_size ha hq
  have hi := arrive (q := hiPoint a j q) ha hd hw (positive_time (p := q) hq) (h₁.le.trans h₂)
    (same_tail ht.le he)
  have lo := arrive (q := loPoint a j q) ha hd hw (positive_time (p := q) hq) h₁.le (same_tail ht.le he)
  exact Prod.ext (hi.state_eq hr) (lo.state_eq hr)


lemma past_both (U a d μ B K c) (ht : p.1 ≤ q.1) :
    MeasurableSet[flow a q.1] {ω |
      accepted U a d μ B K (mark a (mark a ω p) q) c p ∧
      accepted U a d μ B K (mark a (mark a ω p) q) c q} :=
  ((adding_past a q q.1).comp (adding_past a p q.1))
    (((flow a).mono ht _ (accepted_past ..)).inter (accepted_past ..))

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.observed_past
#print axioms StableHeat.Cut.Concentration.earlier_path
#print axioms StableHeat.Cut.Concentration.later_path
#print axioms StableHeat.Cut.Concentration.past_both

