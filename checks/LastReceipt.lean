import checks.SignedBalance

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

variable {σ τ : Ω → ℝ}
open Joint

variable {R R' : Ω × ℝ → ℝ}

variable {U U₀ V V₀ : Track Ω} {E M : Fee Ω} {q : Ω × Mark}

lemma only_last {w : Ω} (hs : SimpleMarks (N.N w))
    (he : ∀ p : Mark, p.1 ∈ Ioc 0 T → N.N w {p} ≠ 0 →
      J (w,p) = if p.1 = t then C else 0)
    (hu : C ≠ 0 → t ∈ Ioc 0 T ∧ ∃ p : Mark, p.1 = t ∧ N.N w {p} ≠ 0) :
    ENNReal.ofReal C = receipts N J 0 T w := by
  let U := Cloud.level t
  have hm : MeasurableSet U := measurable_fst (measurableSet_singleton t)
  have hh : receipts N J 0 T w =
      ∫⁻ p in markSpan 0 T, U.indicator (fun _ => ENNReal.ofReal C) p ∂N.N w := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (markSpan_meas 0 T),ae_restrict_of_ae hs] with p hp hv
    rw [he p hp (hv.2.1.trans_ne one_ne_zero)]
    by_cases h : p.1 = t
    · rw [ite_eq_left h,indicator_of_mem (show p ∈ U from h)]
    rw [ite_eq_right h,indicator_of_notMem (show p ∉ U from h),ENNReal.ofReal_zero]
  rw [hh,lintegral_indicator hm,Measure.restrict_restrict hm,lintegral_const,
    Measure.restrict_apply_univ]
  by_cases hc : C = 0
  · simp [hc]
  obtain ⟨ht,p,rfl,hp⟩ := hu hc
  have he : U ⊆ markSpan 0 T := by
    intro q hq
    change q.1 ∈ Ioc 0 T
    rw [show q.1 = p.1 from hq]
    exact ht
  rw [inter_eq_left.mpr he,show N.N w U = 1 from (hs.atom hp).2.2,mul_one]

lemma signed_last {w : Ω} (hs : SimpleMarks (N.N w))
    (he : ∀ p : Mark, p.1 ∈ Ioc 0 T → N.N w {p} ≠ 0 →
      J (w,p) = if p.1 = t then C else 0)
    (hu : C ≠ 0 → t ∈ Ioc 0 T ∧ ∃ p : Mark, p.1 = t ∧ N.N w {p} ≠ 0) :
    ENNReal.ofReal C = receipts N J 0 T w ∧
      ENNReal.ofReal (-C) = receipts N (-J) 0 T w := by
  refine ⟨only_last hs he hu,only_last (t := t) hs ?_ (fun h => hu (neg_ne_zero.mp h))⟩
  intro p hp hv
  rw [Pi.neg_apply,he p hp hv]
  split <;> simp

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.only_last
#print axioms StableHeat.Growth.Sampling.Quadratic.signed_last

