import checks.Depletion

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Absolute continuity and the derivative of the exact positive-part
cutoff, including the saturated portion of the interval. -/
variable {j : ℝ → ℝ}

lemma chi_scalar (hk : 0 < k) (hst : s ≤ t) (hi : IntegrableOn j (Ioc s t))
    (hn : ∀ᵐ v ∂volume.restrict (Ioc s t), 0 ≤ j v) :
    Scalar s t (chi k s j) (chiRate k s j) := by
  have h₁ : Scalar s t (debit s j) (consume j) := Scalar.primitive (consumed_int hi) hst
  have h₂ : Scalar s t (room k s j) (fun v => -(consume j v/k)) := by
    have hv := (Scalar.const 1 s t).sub (h₁.mul (Scalar.const k⁻¹ s t))
    unfold room
    simpa only [div_eq_mul_inv,mul_zero,add_zero,zero_sub] using hv
  have hl : LipschitzWith (max 0 1) (fun x : ℝ => max 0 x) :=
    (LipschitzWith.const 0).max LipschitzWith.id
  refine ⟨hl.comp_absolutelyContinuousOnInterval h₂.ac,?_⟩
  filter_upwards [h₂.diff,room_ae hk hst hi hn] with v hv hn'
  rcases hn'.lt_or_gt with h|h
  · rw [chiRate,ite_eq_right (not_lt.mpr h.le)]
    refine (hasDerivAt_const v (0:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hv.continuousAt.eventually (gt_mem_nhds h)] with w hw
    exact max_eq_left (le_of_lt hw)
  rw [chiRate,ite_eq_left h]
  refine hv.congr_of_eventuallyEq ?_
  filter_upwards [hv.continuousAt.eventually (lt_mem_nhds h)] with w hw
  exact max_eq_right (le_of_lt hw)

lemma chiRate_bounds (hk : 0 < k) (hn : 0 ≤ j v) (s) :
    chiRate k s j v ∈ Icc (-(consume j v/k)) 0 := by
  have h : 0 ≤ consume j v/k := div_nonneg (add_nonneg zero_le_one hn) hk.le
  unfold chiRate
  split <;> constructor <;> linarith

lemma chi_positive (hk : 0 < k) (he : 0 < chi k s j t) : debit s j t < k := by
  have hr := (lt_max_iff.mp he).resolve_left (lt_irrefl _)
  exact (div_lt_one hk).mp (sub_pos.mp hr)

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.chi_scalar
#print axioms StableHeat.Growth.Sampling.chiRate_bounds
#print axioms StableHeat.Growth.Sampling.chi_positive

