import StableHeat.WeakLp.Excess
import StableHeat.Paper.Modular

/-! Scaling in the compensated integral and terminal cost bound. -/
noncomputable section
namespace StableHeat.Poisson
open Set Real MeasureTheory Function Filter Topology
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {a s t r c v T L : ℝ} {N : Noise a P ℱ}
  {F G : Field Ω} {X Y Z V W : Ω → ℝ} {b : Prop} {A : Set Ω}

lemma toll_scaled (hc : 0 ≤ c) (x : ℝ) :
    toll (c*x) ≤ (c^2+c)*(4*toll x) := by
  apply le_trans (toll_smallLarge (c*x))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (smallLarge_toll x) (by positivity))
  rw [smallLarge,smallLarge,mul_min_of_nonneg _ _ (by positivity),mul_pow,abs_mul,abs_of_nonneg hc]
  exact min_le_min
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hc) (sq_nonneg x))
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg c)) (abs_nonneg x))

omit [IsProbabilityMeasure P] in
lemma IsIntegral.scale (h : IsIntegral N b s t F X) (hc : 0 ≤ c) :
    IsIntegral N b s t (fun w p => c*F w p) (fun w => c*X w) := by
  obtain ⟨h⟩ := h
  choose W hw using fun n => (h.simple n).scale hc
  refine ⟨⟨_,_,_,hw,h.fieldLimit.mono (fun _ he => he.const_mul c),?_,
    h.limit.mono (fun _ he => he.const_mul c),?_⟩⟩
  · obtain ⟨B,hB,hb⟩ := h.fieldDom
    refine ⟨_,(hB.const_mul 4).const_mul (c^2+c),fun n => ?_⟩
    filter_upwards [hb n] with q hq
    exact (toll_scaled hc _).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hq (by norm_num)) (by positivity))
  · obtain ⟨B,hB,hb⟩ := h.dom
    refine ⟨_,hB.const_mul c,fun n => ?_⟩
    filter_upwards [hb n] with w hh
    rw [norm_mul,Real.norm_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left hh hc

lemma IsIntegral.terminal (h : IsIntegral N b s t F X) (hc : 0 ≤ c) (A : Set Ω)
    (hi : Budget (P.prod (intensity a)) (fun q => toll (c*F q.1 q.2)) L) :
    c*(∫ w in A, |X w| ∂P) ≤ 2*P.real A + 2*L := by
  have hh := (h.scale hc).event_bound A
  simp only [abs_mul,abs_of_nonneg hc,integral_const_mul] at hh
  refine hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  have he := hi.le
  rw [integral_prod _ hi.int] at he
  exact he

end StableHeat.Poisson
