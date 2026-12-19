import checks.SameArrival
import checks.BandPushforward

noncomputable section
namespace StableHeat.Selection.Randomized
open Real Set MeasureTheory Filter Topology Heat SPDE Cloud Mix
open scoped ENNReal NNReal

open Function (uncurry)
variable {a t x y z d L : ℝ} {i j k n : ℕ} {ω : World} {p q : Mark}
  {I : Finset ℕ} {B : Set ℝ} {F : World → ℝ≥0∞}

def otherNoise (a : ℝ) (j : ℕ) (ω : World) :=
  (N ω).restrict {p | eligible a j p}ᶜ

lemma otherNoise_meas (a j) : Measurable (otherNoise a j) := by
  apply Measure.measurable_of_measurable_coe
  intro D hD
  simp only [otherNoise,Measure.restrict_apply hD]
  exact mN_eval (hD.inter (meligible _ _ measurable_id').compl)

lemma otherNoise_insert (h : eligible a j p) (ω : World) :
    otherNoise a j (mark a ω p) = otherNoise a j ω := by
  ext D hD
  rw [otherNoise,otherNoise,Measure.restrict_apply hD,Measure.restrict_apply hD,add_N,
    add_apply,Measure.dirac_apply' _ (hD.inter (meligible a j measurable_id').compl),
    indicator_of_notMem (show p ∉ D ∩ {p | eligible a j p}ᶜ from fun hx => hx.2 h),add_zero]

abbrev Unmarked := Measure Mark × (ℕ → ℝ≥0∞ × ℝ × ℝ)

/-- All noise outside the candidate region, and the entire list of arrival
times and positions, including occurrence indicators for the list length. -/
def unmarked (a : ℝ) (j : ℕ) (ω : World) : Unmarked :=
  (otherNoise a j ω, fun i =>
    (flag (occurs a j i ω),(pick a j i ω).1,(pick a j i ω).2.1))

lemma unmarked_meas (a j) : Measurable (unmarked a j) :=
  (otherNoise_meas a j).prodMk (Measurable.of_eval (fun i =>
    (mflag (moccurs a j i)).prodMk ((mpick a j i).fst.prodMk (mpick a j i).snd.fst)))

lemma SameSite.list_eq (h : SameSite a j p q) (ω) :
    unmarked a j (mark a ω p) = unmarked a j (mark a ω q) := by
  apply Prod.ext
  · exact (otherNoise_insert h.left ω).trans (otherNoise_insert h.right ω).symm
  funext i
  exact Prod.ext (flag_eq (h.present ..)) (Prod.ext
    (h.coordinates ω i Prod.fst (fun _ => h.time))
    (h.coordinates ω i (fun p => p.2.1) (fun _ => h.space)))

def percentile (a : ℝ) (j i : ℕ) (ω : World) :=
  Manuscript.Marks.rank a j (pick a j i ω).2.2

lemma percentile_meas (a j i) : Measurable (percentile a j i) :=
  (Manuscript.Marks.rank_meas a j).comp (mpick a j i).snd.snd

lemma SameSite.percentile_unchanged (h : SameSite a j p q) (hi : index a j ω p ≠ i) :
    percentile a j i (mark a ω p) = percentile a j i (mark a ω q) := by
  rw [percentile,percentile,h.other_pick hi]

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.otherNoise_meas
#print axioms StableHeat.Selection.Randomized.otherNoise_insert
#print axioms StableHeat.Selection.Randomized.unmarked_meas
#print axioms StableHeat.Selection.Randomized.SameSite.list_eq
#print axioms StableHeat.Selection.Randomized.percentile_meas
#print axioms StableHeat.Selection.Randomized.SameSite.percentile_unchanged

