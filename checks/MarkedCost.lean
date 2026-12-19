import checks.LossFatou

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson Growth.Sampling.Quadratic
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {s t r l T ε K C : ℝ} {U V : Track Ω} {W : Ω → ℝ} {A : Set Ω}
open Growth.Sampling Grid
variable {a b c d : ℝ} {N : Noise a P ℱ} {F G : Edges Ω} {D J : Fee Ω} {q : ℕ → ℝ}

theorem marked_cost (h : Bright P ℱ T U) (g : Bright P ℱ T V)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < T) (hw : Weight ℱ P s W)
    (hn : ∀ w, 0 ≤ W w) (hm : MarkReal ℱ D) (hd : ∀ z, 0 ≤ D z)
    (hL : AtPoints P N s t (costEdge U V) D) :
    Integrable (fun z => W z.1 * D z) (roll P a s t) ∧
    bill P a s t W D ≤ priced P U V W s - priced P U V W t := by
  have h₀ := fun l r (hl : s ≤ l) (he : l ≤ r) (hr : r ≤ t) =>
    expected_loss h g (hs.trans hl) he (hr.trans_lt ht) (hw.later hl)
  have hb := mesh_bound (p := priced P U V W) (F := costEdge U V) hs hst
    (fun l r hl he hr => (h₀ l r hl he hr).1) (fun l r hl he hr => (h₀ l r hl he hr).2.le)
  have he := loss_fatou hs hst hw hn
    (ae_of_all _ fun _ _ _ _ _ _ => Geometric.gap_nn _ _ _ _)
    hm hL (fun n => (hb n).1) (fun n => (hb n).2) tendsto_const_nhds
  have hp := ae_of_all (roll P a s t) fun z => mul_nonneg (hn z.1) (hd z)
  have hi : Integrable (fun z => W z.1 * D z) (roll P a s t) :=
    ⟨((hw.meas.comp measurable_fst).mul hm.meas).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hp).mpr (he.2.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi,(ENNReal.ofReal_le_ofReal_iff he.1).mp ?_⟩
  rw [bill,ofReal_integral_eq_lintegral_ofReal hi hp]
  exact he.2

def saved (F G : Edges Ω) (w : Ω) (l r : ℝ) := min (F w l r) (G w l r)
def unspent (F G : Edges Ω) (w : Ω) (l r : ℝ) := max (G w l r - F w l r) 0

omit m in
lemma unspent_eq (W : Ω → ℝ) (F G : Edges Ω) (s t : ℝ) (n : ℕ) (w : Ω) :
    aggregate W (unspent F G) n s t w =
      aggregate W G n s t w - aggregate W (saved F G) n s t w := by
  have he : unspent F G = fun w l r => G w l r + (-1)*saved F G w l r := by
    funext w l r
    unfold saved unspent
    rcases le_total (F w l r) (G w l r) with h|h
    · rw [min_eq_left h,max_eq_left (sub_nonneg.mpr h)]
      ring
    rw [min_eq_right h,max_eq_right (sub_nonpos.mpr h)]
    ring
  rw [he,Claim.combine]
  ring

end Details

end Manuscript

#print axioms Manuscript.Details.marked_cost
#print axioms Manuscript.Details.unspent_eq

