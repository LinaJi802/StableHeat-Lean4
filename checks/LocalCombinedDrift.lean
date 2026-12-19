import checks.CombinedDriftLimit
import checks.GapLogIsometry
import checks.LikelihoodIsometry

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {ρ : Ω × Mark → ℝ≥0∞}
  {G H : Ω × Mark → ℝ} {W W' : Ω → ℝ} {A : Set Ω}
variable {X Y L : Track Ω} {F F' : Edges Ω} {D J J' : Fee Ω} {c d : ℝ}
variable {X₀ Y₀ L₀ : Track Ω} {I K : Fee Ω}

variable {E : Fee Ω} {δ : ℝ} {w₀ : Ω} {p : Mark} {σ τ : Ω → ℝ}


open Joint

variable {ρ' : Ω × Mark → ℝ≥0∞}

lemma Shield.combined [IsProbabilityMeasure P] [IsFiniteMeasure Q]
    (h : Shield Q ℱ T τ X X₀ δ)
    (hg : ∀ᵐ q ∂roll Q a 0 T, multiplicativeGap X₀ J ρ q)
    (hm : MarkTest ℱ ρ) (C₀ : Balance N Q T ρ')
    (hx : Process Q N T ρ' X X₀ (revised 1 ρ' 0 J) J)
    (hs : s ∈ Icc (0:ℝ) T)
    (hk : Integrable (bracket ρ' (onBand s τ (realLog ρ))) (roll Q a 0 T)) :
    Integrable (onBand s τ (logBill ρ ρ')) (roll Q a 0 T) := by
  have ht := (h.step_law C₀ hx hs 0).1
  have hu := h.band_bound hg (s := s) (ρ' := ρ') 0
  have hd : MarkReal ℱ (onBand s τ (logBill ρ ρ')) :=
    h.cut.mark (after_mark (logBill_mark hm C₀.meas) s)
  refine (ht.abs.add (hk.const_mul 2)).mono' hd.meas.aestronglyMeasurable ?_
  filter_upwards [hu] with q hq
  rw [Real.norm_eq_abs]
  rw [Pi.add_apply,add_comm,← sub_le_iff_le_add]
  exact (abs_sub_abs_le_abs_sub _ _).trans (by rw [abs_sub_comm]; exact hq.2)

lemma Shift.combined_like [IsProbabilityMeasure P] [IsFiniteMeasure Q]
    {Q' : Measure Ω} [IsFiniteMeasure Q']
    (S : Shift Q Q' N T ρ ρ' L L₀ I)
    (M : GapModel Q N T ρ X X₀ Y Y₀ J K E) (h : Shield Q ℱ T τ X X₀ δ)
    (R : Ceiling Q N T s τ X Y E B) :
    Integrable (paidUntil τ (likeDrift ρ ρ' s E)) (roll Q' a 0 T) := by
  have h₀ := M.signature h R
  have hx := S.process h₀ (compRate_mark M.balance.meas h₀.points.mark)
  rw [likeDrift_cut] at hx
  exact hx.mean.int

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.Shield.combined
#print axioms StableHeat.Growth.Sampling.Quadratic.Shift.combined_like

