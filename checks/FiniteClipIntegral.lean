import checks.PayingTwoSigns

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

lemma paid_totals (hK : ∀ᵐ w ∂Q, FiniteTotal N K T w) (hc : Cutoff ℱ T τ)
    (hm : MarkReal ℱ J) (hn : ∀ q, 0 ≤ J q) (hb : ∀ q, J q ≤ K q) :
    ∀ᵐ w ∂Q, FiniteTotal N (paidUntil τ J) T w := by
  filter_upwards [hK] with w hw
  refine hw.smaller (hc.mark hm) (paid_nn τ hn) fun q => ?_
  unfold paidUntil
  split
  · exact hb q
  exact (hn q).trans (hb q)

theorem clipped_sum [IsProbabilityMeasure P] [IsFiniteMeasure Q]
    (C₀ : Balance N Q T ρ) (hf : ∀ q, ρ q ≠ ∞) (hm : MarkReal ℱ J)
    (hk : ∀ᵐ w ∂Q, FiniteTotal N (absoluteFee J) T w) (n : ℕ) :
    let I := markedClip N T J n
    MarkReal ℱ I ∧ Integrable (impulse ρ I) (roll Q a 0 T) ∧
    TerminalIntegral Q N T ρ (compensatedSum N T ρ I) I := by
  have hg := sumGuard_cut (N := N) C₀.time (absFee_mark hm) n
  have x := shortPlus_bound J n
  have y := shortMinus_bound J n
  have hx := guarded_count C₀ hf (absFee_mark hm) hk (shortPlus_mark hm n)
    (fun q => (x q).1) (fun q => (x q).2.1) (fun q => (x q).2.2)
  have hy := guarded_count C₀ hf (absFee_mark hm) hk (shortMinus_mark hm n)
    (fun q => (y q).1) (fun q => (y q).2.1) (fun q => (y q).2.2)
  exact two_signs C₀ hx hy
    (paid_totals hk hg (shortPlus_mark hm n) (fun q => (x q).1) (fun q => (x q).2.1))
    (paid_totals hk hg (shortMinus_mark hm n) (fun q => (y q).1) (fun q => (y q).2.1))

lemma clip_full (hT : 0 ≤ T) (hk : FiniteTotal N (absoluteFee J) T w₀)
    (ht : p.1 ≤ T) :
    ∀ᶠ n in atTop, markedClip N T J n (w₀,p) = J (w₀,p) := by
  filter_upwards [sumGuard_full hT hk,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop |J (w₀,p)|)] with n hn he
  rw [markedClip_eq,ite_eq_left ⟨ht.trans_eq hn.symm,he⟩]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.paid_totals
#print axioms StableHeat.Growth.Sampling.Quadratic.clipped_sum
#print axioms StableHeat.Growth.Sampling.Quadratic.clip_full

