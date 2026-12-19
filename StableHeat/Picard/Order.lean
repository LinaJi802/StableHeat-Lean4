import StableHeat.Picard.Expansion

/-! Order of the actual finite measures at all times. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

lemma response_mono (ha : 0 < a) {ω' : World}
    (h : limit a d μ ω ≤ limit a d ν ω') (t p A) :
    response a d μ t ω p A ≤ response a d ν t ω' p A := by
  simp only [response]
  split
  · simp only [smul_apply,smul_eq_mul]
    exact mul_le_mul_left (mul_le_mul_left (jump_mono ha d p.2.2 (h _ _)) _) _
  · exact le_rfl

theorem state_order (ha : 0 < a) (hd : 0 ≤ d) (hμ : (μ : Measure ℝ) ≤ ν)
    (h : Good a d μ ω) (h' : Good a d ν ω) (t) :
    (state a d μ t ω : Measure ℝ) ≤ state a d ν t ω := by
  rw [h.raw ha hd,h'.raw ha hd]
  refine Measure.le_iff.mpr fun A hA => ?_
  rw [rawState_apply _ _ _ _ _ hA,rawState_apply _ _ _ _ _ hA]
  apply add_le_add
  · simp only [first,smul_apply,smul_eq_mul]
    exact mul_le_mul_right (diffuse_mono hμ t A) _
  · exact lintegral_mono fun p => response_mono ha (comparison ha d hμ ω) t p A

theorem state_mark_order (ha : 0 < a) (hd : 0 ≤ d) {y z w} (hle : z ≤ w)
    (h : Good a d μ (mark a ω (s,y,z))) (h' : Good a d μ (mark a ω (s,y,w))) (t) :
    (state a d μ t (mark a ω (s,y,z)) : Measure ℝ) ≤ state a d μ t (mark a ω (s,y,w)) := by
  rw [h.raw ha hd,h'.raw ha hd]
  have hv := mark_order ha d μ ω s y hle
  refine Measure.le_iff.mpr fun A hA => ?_
  rw [rawState_apply _ _ _ _ _ hA,rawState_apply _ _ _ _ _ hA,
    show N (mark a ω (s,y,z)) = N ω + Measure.dirac (s,y,z) from add_N _ _ _,
    show N (mark a ω (s,y,w)) = N ω + Measure.dirac (s,y,w) from add_N _ _ _,
    lintegral_add_measure,lintegral_add_measure,lintegral_dirac,lintegral_dirac]
  refine add_le_add le_rfl (add_le_add (lintegral_mono fun p => response_mono ha hv t p A) ?_)
  simp only [response]
  split
  · simp only [smul_apply,smul_eq_mul,bill_insert]
    simp only [bill,pay,jump]
    exact mul_le_mul_left (mul_le_mul_left
      (tsub_le_tsub_right (mul_le_mul_right (ENNReal.ofReal_le_ofReal hle) _) _) _) _
  · exact le_rfl

end StableHeat.Cut
