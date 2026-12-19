import checks.RankedRemoval
import checks.FullBandPaths

noncomputable section
namespace StableHeat.Selection.Randomized
open Real Set MeasureTheory Filter Topology Heat SPDE Cloud Mix
open scoped ENNReal NNReal

open Function (uncurry)
variable {a t x y z d L : ℝ} {i j k n : ℕ} {ω : World} {p q : Mark}
  {I : Finset ℕ} {B : Set ℝ} {F : World → ℝ≥0∞}

variable {μ : State} {U : Rule} {C K v b : ℝ} {u : Coins} {H : Bounds}

variable {A : Set Record} {D : Set (World × Coins)} {W : Set World} {V : Set Coins}
  {F₁ : World → Coins → Mark → Prop}

variable {S : Finset Mark}
open Cut (States net)


lemma future_at_pair (a : ℝ) :
    ∀ᵐ z ∂(intensity a).prod (base a), 0 ≤ z.1.1 →
      N (future a z.1.1 z.2) = recent z.1.1 (N z.2) := by
  have hh : ∀ᵐ z ∂(intensity a).prod (base a), ∀ k,
      0 ≤ z.1.1 → recent z.1.1 (N z.2) (area (intensity a) k) < ∞ := by
    refine ae_all_iff.mpr fun k => ?_
    have hm : Measurable (fun z : Mark × World => recent z.1.1 (N z.2) (area (intensity a) k)) :=
      (Measure.measurable_coe (marea _ _)).comp
        (Manuscript.Details.random_recent measurable_snd measurable_fst.fst)
    apply (Measure.ae_prod_iff_ae_ae ?_).mpr
    · refine ae_of_all _ fun p => ?_
      by_cases hp : 0 ≤ p.1
      · filter_upwards [recent_finite a hp] with ω hw _
        exact hw k
      exact ae_of_all _ fun _ h => False.elim (hp h)
    · simp only [imp_iff_not_or]
      exact (measurableSet_le measurable_const measurable_fst.fst).compl.union
        (measurableSet_lt hm measurable_const)
  filter_upwards [hh] with z hz ht
  exact bins_N fun k => hz k ht

theorem removed_input (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ j i) :
    ∀ᵐ ω ∂arrivalLaw a j i,
      let z := removeRank a j i ω
      Cut.Good a d μ z.2 ∧
      Cut.Continuation a d μ z.2 z.1.1 (Cut.state a d μ z.1.1 z.2) (future a z.1.1 z.2) := by
  suffices hh : ∀ᵐ z ∂((intensity a).prod (base a)).restrict {z | atRank a j i z.2 z.1},
      Cut.Good a d μ z.2 ∧
      Cut.Continuation a d μ z.2 z.1.1 (Cut.state a d μ z.1.1 z.2) (future a z.1.1 z.2) from
    (removeRank_law ha j i).quasiMeasurePreserving.ae hh
  filter_upwards [ae_restrict_mem (matRank a j i measurable_snd measurable_fst),
    ae_restrict_of_ae (future_at_pair a),
    ae_restrict_of_ae (Measure.quasiMeasurePreserving_snd.ae (Cut.good ha hd μ))] with z hz hn hg
  have ht := (Cut.Concentration.positive_time (p := z.1) hz.1).le
  have h := zero_lt_one.trans ha.1
  exact ⟨hg,h,ht,hg.raw h hd.le _,hn ht⟩

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.future_at_pair
#print axioms StableHeat.Selection.Randomized.removed_input

