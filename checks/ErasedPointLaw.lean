import checks.PercentileCondition

noncomputable section
namespace StableHeat.Selection.Randomized
open Real Set MeasureTheory Filter Topology Heat SPDE Cloud Mix
open scoped ENNReal NNReal

open Function (uncurry)
variable {a t x y z d L : ℝ} {i j k n : ℕ} {ω : World} {p q : Mark}
  {I : Finset ℕ} {B : Set ℝ} {F : World → ℝ≥0∞}
open Manuscript.Marks (rank rank_meas rank_borel)

abbrev Punctured := World × ℝ × ℝ

def puncture (ω : World) (p : Mark) : Punctured :=
  (wipe p.1 ω,p.1,p.2.1)

lemma puncture_meas : Measurable (uncurry puncture) :=
  (mwipe measurable_snd.fst measurable_fst).prodMk
    (measurable_snd.fst.prodMk measurable_snd.snd.fst)

def masked (a : ℝ) (j i : ℕ) (ω : World) := puncture ω (pick a j i ω)

lemma masked_meas (a j i) : Measurable (masked a j i) :=
  puncture_meas.comp (measurable_id'.prodMk (mpick ..))

lemma SameSite.puncture_eq (h : SameSite a j p q) (ω) :
    puncture (mark a ω p) p = puncture (mark a ω q) q := by
  rw [puncture,puncture,wipe_current,wipe_current,h.time,h.space]

lemma masked_factor (ha : a ∈ Ioo (1:ℝ) 2) (j i : ℕ) (hB : MeasurableSet B)
    {V : Punctured → ℝ≥0∞} (hv : Measurable V) :
    (∫⁻ ω in {ω | occurs a j i ω}, flag (percentile a j i ω ∈ B) * V (masked a j i ω) ∂base a) =
      uniform B * ∫⁻ ω in {ω | occurs a j i ω}, V (masked a j i ω) ∂base a := by
  let G := fun p => ∫⁻ ω, flag (index a j ω p = i) * V (puncture (mark a ω p) p) ∂base a
  have hm : Measurable G := by
    refine Measurable.lintegral_prod_right' (ν := base a) (f :=
      fun z : Mark × World => flag (index a j z.2 z.1 = i)*
        V (puncture (mark a z.2 z.1) z.1)) ?_
    exact (mflag ((mindex a j measurable_snd measurable_fst)
      (measurableSet_singleton i))).mul ((hv.comp puncture_meas).comp
        ((madd _ measurable_snd measurable_fst).prodMk measurable_fst))
  have he : ∀ {p q}, SameSite a j p q → G p = G q := by
    intro p q h
    exact lintegral_congr fun ω => by rw [index_time a j ω h.time,h.puncture_eq]
  have hg := mark_factor ha hB hm he
  have hk := pick_integral ha j i (X := fun ω p => V (puncture ω p)) (hv.comp puncture_meas)
  have h₁ := pick_integral ha j i
    (X := fun ω p => flag (rank a j p.2.2 ∈ B) * V (puncture ω p))
    ((mflag (((rank_meas a j).comp measurable_snd.snd.snd) hB)).mul (hv.comp puncture_meas))
  refine h₁.trans (Eq.trans ?_ (hg.trans (congrArg (uniform B * ·) (Eq.trans ?_ hk.symm))))
  · refine lintegral_congr fun p => ?_
    unfold G
    rw [← lintegral_const_mul' _ _ (flag_fin _),← lintegral_const_mul' _ _ (flag_fin _)]
    refine lintegral_congr fun ω => ?_
    rw [atRank,flag_and]
    ac_rfl
  refine lintegral_congr fun p => ?_
  unfold G
  rw [← lintegral_const_mul' _ _ (flag_fin _)]
  exact lintegral_congr fun ω => by rw [atRank,flag_and,mul_assoc]

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.puncture_meas
#print axioms StableHeat.Selection.Randomized.masked_meas
#print axioms StableHeat.Selection.Randomized.SameSite.puncture_eq
#print axioms StableHeat.Selection.Randomized.masked_factor

