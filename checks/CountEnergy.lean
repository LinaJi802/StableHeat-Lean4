import checks.CountCut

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

theorem finite_receipts (C₀ : Balance N Q T ρ) (hf : ∀ q, ρ q ≠ ∞)
    (hm : MarkReal ℱ J) (hn : ∀ q, 0 ≤ J q)
    (hi : Integrable (impulse ρ J) (roll Q a 0 T)) :
    ∀ᵐ w ∂Q, FiniteTotal N J T w := by
  have he : (∫⁻ w, receipts N J 0 T w ∂Q) =
      ∫⁻ q, ENNReal.ofReal (impulse ρ J q) ∂roll Q a 0 T := by
    refine (interval_balance C₀ le_rfl le_rfl hm.ofReal).trans ?_
    exact lintegral_congr fun q => by
      rw [impulse,ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (hf q)]
  have hu := (hasFiniteIntegral_iff_ofReal (f := impulse ρ J)
    (ae_of_all _ fun q => mul_nonneg ENNReal.toReal_nonneg (hn q))).mp hi.hasFiniteIntegral
  have hv := ae_lt_top' ((receipts_meas N hm T).mono (ℱ.le T) le_rfl).aemeasurable (he.trans_ne hu.ne)
  exact hv.mono fun _ hh => FiniteTotal.of_le N hm hn hh

theorem Process.jump_energy (h : Process Q N T ρ X X₀ D J)
    (C₀ : Balance N Q T ρ) (hf : ∀ q, ρ q ≠ ∞) :
    ∀ᵐ w ∂Q, FiniteTotal N (fun q => J q ^ 2) T w :=
  finite_receipts C₀ hf (h.points.mark.unary (f := fun u => u ^ 2)
    (measurable_id'.pow_const 2)) (fun _ => sq_nonneg _) h.energy

lemma FiniteTotal.compare (hs : SimpleMarks (N.N w)) (hm : MarkReal ℱ I)
    (hn : ∀ q, 0 ≤ I q)
    (hj : FiniteTotal N J T w) (hk : FiniteTotal N K T w)
    (hb : ∀ p : Mark, p.1 ∈ Ioc 0 T → N.N w {p} ≠ 0 → I (w,p) ≤ B * (J (w,p) + K (w,p))) :
    FiniteTotal N I T w := by
  have hi := ((hj.int.add hk.int).const_mul B).mono' (hm.meas.comp
    (measurable_prodMk_left (x := w))).aestronglyMeasurable
  have hu : Integrable (fun p => I (w,p)) ((N.N w).restrict (markSpan 0 T)) := by
    apply hi
    filter_upwards [ae_restrict_of_ae hs,ae_restrict_mem (markSpan_meas 0 T)] with p hp ht
    rw [Function.comp_apply,Real.norm_of_nonneg (hn _)]
    exact hb p ht (hp.2.1.trans_ne one_ne_zero)
  exact FiniteTotal.of_le N hm hn ((hasFiniteIntegral_iff_ofReal
    (ae_of_all _ fun _ => hn _)).mp hu.hasFiniteIntegral)

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.finite_receipts
#print axioms StableHeat.Growth.Sampling.Quadratic.Process.jump_energy
#print axioms StableHeat.Growth.Sampling.Quadratic.FiniteTotal.compare

