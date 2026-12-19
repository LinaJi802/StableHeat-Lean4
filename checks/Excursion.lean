import checks.Conditional
import StableHeat.Capital.Log

/-! The upward excursion estimate (4.4). We use the supporting lines of
the entropy on finite first-hit events. This avoids any convention for
a stopping time which is infinite on the event of no crossing. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b x y s t r L k : ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u v} {m₀ : ℝ}

lemma cap_tangent (hle : k+1 ≤ b) (hx : 0 < x) (hy : 0 ≤ y) :
    (k+1)*y-exp k*x ≤ y*capped b x y := by
  have hp := mul_pos (exp_pos k) hx
  rw [capped,mul_min_of_nonneg _ _ hy]
  refine le_min (by nlinarith only [hp,mul_le_mul_of_nonneg_right hle hy]) ?_
  rcases hy.eq_or_lt with h|h
  · rw [← h,mul_zero,zero_mul]
    linarith only [hp]
  have hh := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (div_pos hp h)) h.le
  rw [sub_mul,div_mul_cancel₀ _ h.ne',log_div hp.ne' h.ne',
    log_mul (exp_pos _).ne' hx.ne',log_exp] at hh
  rw [log_div h.ne' hx.ne']
  linarith only [hh]

def crossing (D : ℝ → Ω → ℝ) (z k t : ℝ) := {w | exp k*z < D t w}

namespace Share
variable (W : Share H m₀)
local notation "Q₀" => shifted P X Y m₀
local notation "Mₜ" => capital X Y

include W

lemma paid_int (hb : 0 ≤ b) :
    Measurable[ℱ 1] (fun w => capped b m₀ (capital X Y 1 w)) ∧ Integrable (fun w => Mₜ 1 w * capped b m₀ (Mₜ 1 w)) P ∧
    Integrable (fun w => capped b m₀ (capital X Y 1 w)) Q₀ := by
  have ht : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have hm := H.cap_read ht.1
  have hf : Measurable[ℱ 1] (fun w => capped b m₀ (capital X Y 1 w)) := (capped_meas b).comp (measurable_const.prodMk hm)
  have hi : Integrable (fun w => Mₜ 1 w*capped b m₀ (Mₜ 1 w)) P := by
    refine (((H.cap_int ht).const_mul b).add (integrable_const m₀)).mono'
      ((hm.mul hf).mono (ℱ.le _) le_rfl).aestronglyMeasurable ?_
    filter_upwards [H.capital_nn ht] with w hw
    rw [Real.norm_eq_abs]
    exact cap_abs hb W.positive hw
  exact ⟨hf,hi,W.integrate ht hf hi⟩

lemma paid_lower (hb : 0 ≤ b) (hk : k+1 ≤ b) (hA : MeasurableSet[ℱ 1] A) :
    (k+1)*(Q₀).real A - exp k * P.real A ≤ ∫ w in A, capped b m₀ (Mₜ 1 w) ∂Q₀ := by
  have ht : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have hi := W.paid_int hb
  rw [W.event ht hA,W.restrict ht hi.1 hA,le_div_iff₀ W.positive]
  have hh := ((H.cap_int ht).const_mul (k+1)).integrableOn (s := A)
  refine le_trans ?_ (integral_mono_ae (hh.sub (integrable_const (exp k*m₀)))
    hi.2.1.integrableOn (ae_restrict_of_ae ((H.capital_nn ht).mono fun _ hw =>
      cap_tangent hk W.positive hw)))
  rw [integral_sub' hh (integrable_const _),integral_const_mul,setIntegral_const,smul_eq_mul]
  exact le_of_eq (by have := W.positive; field_simp)

omit W [IsProbabilityMeasure P] in
lemma crossing_read (H : Twin N μ η X Y u v) (ht : 0 ≤ t) (z k) :
    MeasurableSet[ℱ t] (crossing Mₜ z k t) :=
  measurableSet_lt measurable_const (H.cap_read ht)

lemma first_exit (hb : 0 ≤ b) (hk : k+1 ≤ b) (ht : t ∈ Icc (0:ℝ) 1)
    (hA : MeasurableSet[ℱ t] A) (hE : A ⊆ crossing Mₜ m₀ k t) :
    k*(Q₀).real A ≤ ∫ w in A, capped b m₀ (Mₜ 1 w) ∂Q₀ := by
  have hd := W.event_ge (C := exp k*m₀) ht hA (ae_of_all _ fun _ h => (hE h).le)
  rw [← mul_assoc,mul_div_cancel_right₀ _ W.positive.ne'] at hd
  refine le_trans ?_ (W.paid_lower hb hk (ℱ.mono ht.2 _ hA))
  linarith only [hd]

lemma finite_exit (hb : 0 ≤ b) (hk : k+1 ≤ b) (I : Finset ℝ)
    (hi : ∀ r ∈ I, r ∈ Icc (0:ℝ) 1) :
    k * (Q₀).real (⋃ r ∈ I, crossing Mₜ m₀ k r) ≤
      ∫ w in ⋃ r ∈ I, crossing Mₜ m₀ k r, capped b m₀ (Mₜ 1 w) ∂Q₀ := by
  classical
  let _ := W.prob
  have hh := (W.paid_int hb).2.2
  induction I using Finset.induction_on_max with
  | empty => simp
  | insert r I hm ih =>
    have hr := hi r (Finset.mem_insert_self ..)
    have hu t (ht : t ∈ I) := hi t (Finset.mem_insert_of_mem ht)
    let E := ⋃ v ∈ I, crossing Mₜ m₀ k v
    have hE : MeasurableSet[ℱ r] E := Finset.measurableSet_biUnion I
      (fun t hv => ℱ.mono (hm t hv).le _ (crossing_read H (hu t hv).1 _ _))
    have he := (crossing_read H hr.1 m₀ k).diff hE
    have hd : Disjoint E (crossing Mₜ m₀ k r \ E) := disjoint_sdiff_right
    rw [Finset.set_biUnion_insert,union_comm,← union_sdiff_self,
      measureReal_union hd (ℱ.le _ _ he) (measure_ne_top _ _) (measure_ne_top _ _),
      setIntegral_union hd (ℱ.le _ _ he) hh.integrableOn hh.integrableOn,mul_add]
    exact add_le_add (ih hu) (W.first_exit hb hk hr he sdiff_subset)

lemma grid_exit (hb : 0 ≤ b) (h₀ : 0 < k) (hk : k+1 ≤ b)
    (hl : (∫ w, capped b m₀ (Mₜ 1 w) ∂Q₀) ≤ L)
    (I : Finset ℝ) (hi : ∀ r ∈ I, r ∈ Icc (0:ℝ) 1) :
    (Q₀).real (⋃ r ∈ I, crossing Mₜ m₀ k r) ≤ (L + 1/exp 1)/k := by
  let E := ⋃ r ∈ I, crossing Mₜ m₀ k r
  have hE : MeasurableSet[ℱ 1] E := Finset.measurableSet_biUnion I
    (fun t ht => ℱ.mono (hi t ht).2 _ (crossing_read H (hi t ht).1 _ _))
  have hd := W.paid_lower hb (k := -1) (by linarith only [hb]) hE.compl
  rw [neg_add_cancel,zero_mul,zero_sub,exp_neg] at hd
  have he := mul_le_mul_of_nonneg_left (measureReal_le_one (μ := P) (s := Eᶜ))
    (inv_nonneg.mpr (exp_pos 1).le)
  rw [← integral_add_compl (ℱ.le _ _ hE) (W.paid_int hb).2.2] at hl
  rw [le_div_iff₀ h₀,one_div]
  linarith only [hl,hd,he,W.finite_exit hb hk I hi]

/-- Equation (4.4), in terms of the event that the exit time is at most one. -/
theorem upward_exit (h₀ : 0 < k) (hk : k+1 ≤ b)
    (hl : (∫ w, min b (log (Mₜ 1 w / m₀)) ∂Q₀) ≤ L) :
    NullMeasurableSet {w | ∃ r ∈ Icc (0:ℝ) 1, exp k*m₀ < Mₜ r w} Q₀ ∧
    (Q₀).real {w | ∃ r ∈ Icc (0:ℝ) 1, exp k*m₀ < Mₜ r w} ≤ (L + 1/exp 1)/k := by
  classical
  let _ := W.prob
  let E (I : Finset ℚ) := ⋃ r ∈ I.image (checkTime 0 1), crossing Mₜ m₀ k r
  have hi (I : Finset ℚ) (r) (hr : r ∈ I.image (checkTime 0 1)) : r ∈ Icc (0:ℝ) 1 := by
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hr
    exact check_mem zero_le_one q
  have hm : MeasurableSet (⋃ I, E I) := MeasurableSet.iUnion fun I =>
    Finset.measurableSet_biUnion _ fun r hr => ℱ.le _ _
      (crossing_read H (hi I r hr).1 _ _)
  have he : {w | ∃ r ∈ Icc (0:ℝ) 1, exp k*m₀ < Mₜ r w} =ᵐ[Q₀] ⋃ I, E I := by
    filter_upwards [W.backed.right] with w hw
    constructor
    · rintro ⟨r,hr,h⟩
      by_contra hn
      have ht : IsRightContinuous (fun v => -Mₜ (max v 0) w) := fun r => (hw r).neg
      have hh : -(exp k*m₀) ≤ -Mₜ r w :=
        check_right (f := fun v => -Mₜ v w) le_rfl hr ht (fun q => neg_le_neg (le_of_not_gt
          (fun hq => hn (mem_iUnion.mpr ⟨{q},mem_iUnion₂.mpr
            ⟨_,Finset.mem_image_of_mem _ (Finset.mem_singleton_self q),hq⟩⟩))))
      exact h.not_ge (neg_le_neg_iff.mp hh)
    intro h
    obtain ⟨I,hI⟩ := mem_iUnion.mp h
    obtain ⟨r,hr,hw⟩ := mem_iUnion₂.mp hI
    exact ⟨r,hi I r hr,hw⟩
  refine ⟨⟨_,hm,he⟩,?_⟩
  rw [measureReal_congr he]
  have hu : Monotone E := by
    intro I K h w hw
    obtain ⟨r,hr,hω⟩ := mem_iUnion₂.mp hw
    exact mem_iUnion₂.mpr ⟨r,Finset.image_mono _ h hr,hω⟩
  exact le_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iUnion_atTop (μ := Q₀) hu))
    (Eventually.of_forall fun I => W.grid_exit (by linarith) h₀ hk hl _ (hi I))

end Share
end StableHeat.Growth

#print axioms StableHeat.Growth.Share.upward_exit

