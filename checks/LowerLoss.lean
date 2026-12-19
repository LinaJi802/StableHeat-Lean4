import checks.MarkedCost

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

/-- If G is an exact, purely discontinuous control and the amount of
F retained below G pays at least b on every partition, then the jumps
of F themselves pay at least b. No bound on F is required. -/
theorem lower_loss (hs : 0 ≤ s) (hst : s ≤ t) (hw : Weight ℱ P s W)
    (hn : ∀ w, 0 ≤ W w) (hm : MarkReal ℱ D) (hL : AtPoints P N s t F D)
    (hi : Integrable (fun z => W z.1 * D z) (roll P a s t))
    (hG : Claim P N W s t G J (bill P a s t W J))
    (hj : Integrable J (roll P a s t))
    (hI : ∀ n, Integrable (aggregate W (saved F G) n s t) P)
    (hb : ∀ n, b ≤ ∫ w, aggregate W (saved F G) n s t w ∂P) :
    b ≤ bill P a s t W D := by
  let H (z) := max (J z - D z) 0
  have hH : MarkReal ℱ H :=
    (hG.mark.sub hm).unary (f := fun x => max x 0) (measurable_id'.max measurable_const)
  have hp : AtPoints P N s t (unspent F G) H := by
    filter_upwards [hL,hG.jumps] with w hf hg p hr h
    exact ((hg p hr h).sub (hf p hr h)).max tendsto_const_nhds
  have he (n) : aggregate W (unspent F G) n s t =
      fun w => aggregate W G n s t w - aggregate W (saved F G) n s t w :=
    funext (unspent_eq W F G s t n)
  have hk (n) : Integrable (aggregate W (unspent F G) n s t) P := by
    rw [he]
    exact (hG.int n).sub (hI n)
  have hq (n) : (∫ w, aggregate W (unspent F G) n s t w ∂P) ≤
      (∫ w, aggregate W G n s t w ∂P) - b := by
    rw [he,integral_sub (hG.int n) (hI n)]
    exact sub_le_sub_left (hb n) _
  have hv := loss_fatou hs hst hw hn
    (ae_of_all _ fun _ _ _ _ _ _ => le_max_right _ _) hH hp hk hq (hG.lim.sub_const b)
  have ha : bill P a s t W J - bill P a s t W D ≤ bill P a s t W J - b := by
    apply (ENNReal.ofReal_le_ofReal_iff hv.1).mp
    change ENNReal.ofReal ((∫ z, W z.1 * J z ∂roll P a s t) -
      ∫ z, W z.1 * D z ∂roll P a s t) ≤ _
    rw [← integral_sub (hw.lift hj) hi]
    have hc : Integrable (fun z => max (W z.1 * J z - W z.1 * D z) 0) (roll P a s t) :=
      ((hw.lift hj).sub hi).pos_part
    refine (ENNReal.ofReal_le_ofReal (integral_mono ((hw.lift hj).sub hi) hc
      (fun _ => le_max_left _ _))).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal hc (ae_of_all _ fun _ => le_max_right _ _)]
    refine le_trans (lintegral_mono ?_) hv.2
    intro z
    dsimp only [H]
    rw [← mul_sub,mul_max_of_nonneg _ _ (hn z.1),mul_zero]
  linarith only [ha]

end Details

end Manuscript

#print axioms Manuscript.Details.lower_loss

