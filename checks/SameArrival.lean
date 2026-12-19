import StableHeat.Randomized.Involution

noncomputable section
namespace StableHeat.Selection.Randomized
open Real Set MeasureTheory Filter Topology Heat SPDE Cloud Mix
open scoped ENNReal NNReal

open Function (uncurry)
variable {a t x y z d L : ℝ} {i j k n : ℕ} {ω : World} {p q : Mark}
  {I : Finset ℕ} {B : Set ℝ} {F : World → ℝ≥0∞}

/-- The time and location are fixed, only the size in the band may vary. -/
structure SameSite (a : ℝ) (j : ℕ) (p q : Mark) : Prop where
  left : eligible a j p
  right : eligible a j q
  time : p.1 = q.1
  space : p.2.1 = q.2.1

namespace SameSite
variable (h : SameSite a j p q)
include h

lemma indices (ω r) : index a j (mark a ω p) r = index a j (mark a ω q) r := by
  rw [index,index,add_N,add_N,lintegral_add_measure,lintegral_add_measure,
    lintegral_dirac,lintegral_dirac,and_iff_right h.left,and_iff_right h.right,h.time]

lemma fixed (ω : World) (i) : atRank a j i ω p ↔ atRank a j i ω q := by
  rw [atRank,atRank,and_iff_right h.left,and_iff_right h.right,index_time a j ω h.time]

lemma collections (ω i) (G : Mark → ℝ≥0∞)
    (he : index a j ω p = i → G p = G q) :
    collect a j i (mark a ω p) G = collect a j i (mark a ω q) G := by
  rw [collect,collect,add_N,add_N,lintegral_add_measure,lintegral_add_measure,
    lintegral_dirac,lintegral_dirac,flag_eq (atRank_current ..),flag_eq (atRank_current ..),
    flag_eq (h.fixed ω i)]
  refine congrArg₂ (fun (x y : ℝ≥0∞) => x + y) ?_ ?_
  · apply lintegral_congr
    intro r
    rw [atRank,atRank,h.indices]
  by_cases hv : atRank a j i ω q
  · rw [he (((h.fixed ω i).mpr hv).2)]
  rw [no hv,zero_mul,zero_mul]

lemma present (ω i) : occurs a j i (mark a ω p) ↔ occurs a j i (mark a ω q) := by
  rw [occurs,occurs,h.collections ω i _ (fun _ => rfl)]

lemma coordinates (ω i) (g : Mark → ℝ) (he : index a j ω p = i → g p = g q) :
    coord a j i (mark a ω p) g = coord a j i (mark a ω q) g := by
  unfold coord
  rw [h.collections ω i _ (fun h => congrArg ENNReal.ofReal (he h)),
    h.collections ω i _ (fun h => congrArg ENNReal.ofReal (congrArg Neg.neg (he h)))]

lemma other_pick (hi : index a j ω p ≠ i) :
    pick a j i (mark a ω p) = pick a j i (mark a ω q) := by
  rw [pick,pick,h.coordinates ω i _ (fun _ => h.time),
    h.coordinates ω i _ (fun _ => h.space),h.coordinates ω i _ (fun hv => (hi hv).elim)]
end SameSite

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.SameSite.indices
#print axioms StableHeat.Selection.Randomized.SameSite.fixed
#print axioms StableHeat.Selection.Randomized.SameSite.collections
#print axioms StableHeat.Selection.Randomized.SameSite.present
#print axioms StableHeat.Selection.Randomized.SameSite.coordinates
#print axioms StableHeat.Selection.Randomized.SameSite.other_pick

