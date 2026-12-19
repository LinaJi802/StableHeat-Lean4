import checks.FiniteLogBoxes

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

def spaceBand (n : ℕ) := {p : Mark | p.2 ∈ jumpWindow n}
def inBand (Ω : Type*) (n : ℕ) : Set (Ω × Mark) := Prod.snd ⁻¹' spaceBand n
def boxFee (n : ℕ) (J : Fee Ω) : Fee Ω := (inBand Ω n).indicator J
def oneBox (Ω : Type*) (n : ℕ) : Fee Ω := boxFee n fun _ => 1

lemma spaceBand_meas (n : ℕ) : MeasurableSet (spaceBand n) :=
  measurable_snd (jumpWindow_meas n)

lemma inBand_meas (Ω : Type*) [MeasurableSpace Ω] (n : ℕ) : MeasurableSet (inBand Ω n) :=
  measurable_snd (spaceBand_meas n)

lemma boxFee_mark (hm : MarkReal ℱ J) (n : ℕ) : MarkReal ℱ (boxFee n J) := by
  let _ := pred ℱ
  unfold MarkReal at hm
  exact hm.indicator (measurable_snd (jumpWindow_meas n))

omit m in
lemma oneBox_nn (q : Ω × Mark) (n : ℕ) : 0 ≤ oneBox Ω n q :=
  indicator_nonneg (fun _ _ => zero_le_one) _

lemma oneBox_tally (N : Noise a P ℱ) (T : ℝ) (n : ℕ) (w : Ω) :
    receipts N (oneBox Ω n) 0 T w = N.N w (markRegion T n) := by
  have he : (fun p => ENNReal.ofReal (oneBox Ω n (w,p))) =
      (spaceBand n).indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext p
    by_cases h : p ∈ spaceBand n <;> simp [oneBox,boxFee,inBand,h]
  have hs : spaceBand n ∩ markSpan 0 T = markRegion T n := by
    ext p; exact and_comm
  rw [receipts,tally,he,lintegral_indicator (spaceBand_meas n),
    Measure.restrict_restrict (spaceBand_meas n),hs,setLIntegral_one]

lemma box_price (C₀ : Balance N Q T ρ) (ha : a ∈ Ioo (1:ℝ) 2)
    (hf : ∀ q, ρ q ≠ ∞) (n : ℕ) :
    Integrable (impulse ρ (oneBox Ω n)) (roll Q a 0 T) := by
  have hm : MarkReal ℱ (oneBox Ω n) := boxFee_mark (MarkReal.const ℱ 1) n
  refine ⟨((mark_rate C₀.meas).mul hm).meas.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun q =>
      mul_nonneg ENNReal.toReal_nonneg (oneBox_nn q n))).mpr ?_⟩
  have he : (∫⁻ w, receipts N (oneBox Ω n) 0 T w ∂Q) =
      ∫⁻ q, ENNReal.ofReal (impulse ρ (oneBox Ω n) q) ∂roll Q a 0 T := by
    refine (interval_balance C₀ le_rfl le_rfl hm.ofReal).trans ?_
    exact lintegral_congr fun q => by
      rw [impulse,ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (hf q)]
  refine he.symm.trans_lt ?_
  simp_rw [oneBox_tally]
  exact lt_top_iff_ne_top.mpr (C₀.finite _ (markRegion_box ha T n))

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.boxFee_mark
#print axioms StableHeat.Growth.Sampling.Quadratic.oneBox_tally
#print axioms StableHeat.Growth.Sampling.Quadratic.box_price

