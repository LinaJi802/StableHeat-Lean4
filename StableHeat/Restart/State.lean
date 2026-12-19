import StableHeat.Restart.Fixed

/-! Restart identity for the post-jump measure, simultaneously at all nonnegative elapsed times. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

variable {h r x y z : ℝ} {ϖ : World} {V W : Values}


lemma raw_zero (a d μ ω) : rawState a d μ 0 ω = μ := by
  ext A hA
  rw [rawState_apply _ _ _ _ _ hA]
  simp [first,diffuse,survival,response]

lemma state_zero (a d μ ω) : state a d μ 0 ω = μ :=
  FiniteMeasure.toMeasure_injective (by rw [state,raw_zero,trimState_eq _ (measure_lt_top _ _)])

namespace Continuation
variable (R : Continuation a d μ ω s ν ϖ)
include R

lemma first_eq (ht : 0 < t) {A} (hA : MeasurableSet A) :
    first a d ν t A = first a d μ (s+t) A +
      ∫⁻ p in (later s)ᶜ, response a d μ (s+t) ω p A ∂N ω := by
  have hu := add_pos_of_nonneg_of_pos R.hs ht
  have hm : Measurable (fun z : ℝ × Mark =>
      carry a d (s+t) z.1 z.2 * bill a d μ ω z.2) :=
    (mcarry _ _ measurable_const measurable_fst measurable_snd).mul
      (mbill _ _ _ measurable_const measurable_snd)
  rw [first_density _ _ _ ht hA,first_density _ _ _ hu hA]
  simp_rw [R.seed_eq ht]
  rw [lintegral_add_left (mseed _ _ _ measurable_const measurable_id'),
    lintegral_lintegral_swap (f := fun y p => carry a d (s+t) y p * bill a d μ ω p)
      hm.aemeasurable]
  congr 1
  refine setLIntegral_congr_fun (later_meas s).compl fun p hp => ?_
  have he : p.1 ≤ s := le_of_not_gt fun h => hp ((later_iff ..).mpr h)
  by_cases hv : 0 < p.1
  · exact (response_density _ _ _ _ ⟨hv,by linarith⟩ hA).symm
  simp [response,carry,hv]

lemma response_eq (hp : s < p.1) (t) :
    response a d ν t ϖ (rewind s p) = response a d μ (s+t) ω p := by
  have hu := R.hs.trans_lt hp
  have he : p.1-s ≤ t ↔ p.1 ≤ s+t := by constructor <;> intro h <;> linarith
  rw [response,response,R.bill_eq hp]
  simp only [rewind,mem_Ioc,sub_pos.mpr hp,hu,true_and,he,show t-(p.1-s) = s+t-p.1 by ring]

lemma raw_eq (ht : 0 ≤ t) : rawState a d μ (s+t) ω = rawState a d ν t ϖ := by
  rcases ht.eq_or_lt with e|e
  · rw [← e,add_zero,raw_zero,← R.start]
  ext A hA
  have hm : Measurable (fun p => response a d ν t ϖ p A) :=
    (Measure.measurable_coe hA).comp (mresponse _ _ _ measurable_const measurable_const measurable_id')
  rw [rawState_apply _ _ _ _ _ hA,rawState_apply _ _ _ _ _ hA,R.first_eq e hA,
    R.tail,recent,lintegral_map hm (rewind_meas _),add_assoc,
    add_comm (∫⁻ p in (later s)ᶜ, _ ∂N ω)]
  congr 1
  have h : (∫⁻ p in later s, response a d ν t ϖ (rewind s p) A ∂N ω) =
      ∫⁻ p in later s, response a d μ (s+t) ω p A ∂N ω :=
    setLIntegral_congr_fun (later_meas _) fun p hp => by rw [R.response_eq ((later_iff ..).mp hp)]
  rw [h,lintegral_add_compl _ (later_meas _)]

lemma state_eq (ht : 0 ≤ t) : state a d μ (s+t) ω = state a d ν t ϖ :=
  congrArg trimState (R.raw_eq ht)

end Continuation
end StableHeat.Cut
