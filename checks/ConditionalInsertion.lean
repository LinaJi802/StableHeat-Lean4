import checks.SingleBandFactor

noncomputable section
namespace StableHeat.Selection.Randomized
open Real Set MeasureTheory Filter Topology Heat SPDE Cloud Mix
open scoped ENNReal NNReal

open Function (uncurry)
variable {a t x y z d L : ℝ} {i j k n : ℕ} {ω : World} {p q : Mark}
  {I : Finset ℕ} {B : Set ℝ} {F : World → ℝ≥0∞}
open Manuscript.Marks (rank rank_meas rank_borel)

lemma mark_factor (ha : a ∈ Ioo (1:ℝ) 2) (hB : MeasurableSet B)
    {G : Mark → ℝ≥0∞} (hm : Measurable G) (hG : ∀ {p q}, SameSite a j p q → G p = G q) :
    (∫⁻ p, flag (eligible a j p) * (flag (rank a j p.2.2 ∈ B) * G p) ∂intensity a) =
      uniform B * ∫⁻ p, flag (eligible a j p) * G p ∂intensity a := by
  have hf : Measurable (fun p : Mark => flag (rank a j p.2.2 ∈ B)) :=
    mflag (((rank_meas a j).comp measurable_snd.snd) hB)
  have he := mflag (meligible a j measurable_id')
  rw [split_mark a (f := fun p => flag (eligible a j p) * (flag (rank a j p.2.2 ∈ B) * G p))
    (he.mul (hf.mul hm)),split_mark a (f := fun p => flag (eligible a j p) * G p) (he.mul hm),
    ← lintegral_const_mul' _ _ (measure_ne_top uniform B)]
  exact lintegral_congr fun r => band_factor ha j hB G hG r.1 r.2

def Ignores (a : ℝ) (j i : ℕ) (F : World → ℝ≥0∞) : Prop :=
  ∀ {p q ω}, SameSite a j p q → index a j ω p = i → F (mark a ω p) = F (mark a ω q)

def insertedMean (a : ℝ) (j i : ℕ) (F : World → ℝ≥0∞) (p : Mark) :=
  ∫⁻ ω, flag (index a j ω p = i) * F (mark a ω p) ∂base a

lemma insertedMean_meas (a j i) (hm : Measurable F) : Measurable (insertedMean a j i F) := by
  refine Measurable.lintegral_prod_right' (ν := base a) (f :=
    fun z : Mark × World => flag (index a j z.2 z.1 = i)*F (mark a z.2 z.1)) ?_
  exact (mflag ((mindex a j measurable_snd measurable_fst)
    (measurableSet_singleton i))).mul (hm.comp (madd _ measurable_snd measurable_fst))

lemma insertedMean_same (h : Ignores a j i F) (hs : SameSite a j p q) :
    insertedMean a j i F p = insertedMean a j i F q := by
  refine lintegral_congr fun ω => ?_
  rw [← index_time a j ω hs.time]
  by_cases hi : index a j ω p = i
  · rw [h hs hi]
  rw [no hi,zero_mul,zero_mul]

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.mark_factor
#print axioms StableHeat.Selection.Randomized.insertedMean_meas
#print axioms StableHeat.Selection.Randomized.insertedMean_same

