import checks.CollectedSides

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

variable {R : Ω × Mark → ℝ≥0∞}

variable {w : Ω} {p : Mark} {ν : Measure Mark}

lemma receipts_add (N : Noise a P ℱ) (J : Fee Ω) (w : Ω) (hs : 0 ≤ s) (hst : s ≤ t) :
    receipts N J 0 t w = receipts N J 0 s w + receipts N J s t w := by
  have he : markSpan 0 t = markSpan 0 s ∪ markSpan s t :=
    congrArg (fun A : Set ℝ => (Prod.fst : Mark → ℝ) ⁻¹' A)
      (Ioc_union_Ioc_eq_Ioc hs hst).symm
  have hd : Disjoint (markSpan 0 s) (markSpan s t) :=
    disjoint_left.mpr fun _ h h' => h'.1.not_ge h.2
  simp only [receipts,tally,he,Measure.restrict_union hd (markSpan_meas s t),lintegral_add_measure]

namespace FiniteTotal
variable (h : FiniteTotal N J T w)
include h

lemma sub (hs : 0 ≤ s) (ht : t ≤ T) : receipts N J s t w ≠ ∞ :=
  ne_top_of_le_ne_top h.finite (lintegral_mono_set fun _ hp => Ioc_subset_Ioc hs ht hp)

lemma ofReal (ht : t ≤ T) : ENNReal.ofReal (collected N J t w) = receipts N J 0 t w :=
  ENNReal.ofReal_toReal (h.sub le_rfl ht)

lemma increasing : MonotoneOn (fun r => collected N J r w) (Icc 0 T) :=
  fun _ _ _ ht he => ENNReal.toReal_mono (h.sub le_rfl ht.2)
    (lintegral_mono_set fun _ hp => Ioc_subset_Ioc_right he hp)

lemma total (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    ENNReal.ofReal (move (collected N J) w s t) = receipts N J s t w := by
  rw [move,collected,collected,receipts_add _ _ _ hs hst,
    ENNReal.toReal_add (h.sub le_rfl (hst.trans ht)) (h.sub hs ht),
    add_sub_cancel_left,ENNReal.ofReal_toReal (h.sub hs ht)]

end FiniteTotal

lemma counted (hm : MarkReal ℱ J) (hn : ∀ q, 0 ≤ J q)
    (hf : ∀ᵐ w ∂Q, FiniteTotal N J T w) : Counted Q N T (collected N J) J :=
  ⟨hm,hn,hf.mono fun _ h => h.increasing,fun _ _ hs hst ht => hf.mono fun _ h =>
    h.total hs hst ht⟩

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.receipts_add
#print axioms StableHeat.Growth.Sampling.Quadratic.FiniteTotal.total
#print axioms StableHeat.Growth.Sampling.Quadratic.counted

