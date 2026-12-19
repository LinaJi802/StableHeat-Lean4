import checks.Increments
import StableHeat.Mix

/-! Equations (3.8), (3.11) and (3.12) in self-similar variables.
Both time ranges are included, with a factor λ or λ^(α-1) for a small test. -/
noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Shooting
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R : ℝ} {f g : ℝ → ℝ}

def Wg (a ε : ℝ) (f : ℝ → ℝ) (t z : ℝ) :=
  t * rateAt a (pulse a ε) f t (√t*z)

/-- The global deficit estimate in logarithmic coordinates. -/
theorem potential_deficit (ha : a ∈ Ioo (1:ℝ) 2) :
    ∃ C > 0, ∀ ε > 0, ∀ t > 0, ∀ z, StableHeat.W a z - Wg a ε zero t z ∈
      Icc 0 (C*(ε/t)^θ a) := by
  obtain ⟨C,hC,h⟩ := deficit ha
  refine ⟨C,hC,fun ε hε t ht z => ?_⟩
  have hb : potential a t (√t*z) - base a ε t (√t*z) ∈ Icc 0 (C*(ε/t)^θ a/t) :=
    ⟨sub_nonneg.mpr (base_le ha (pulse_pos a hε).le ht _),h _ hε _ ht _⟩
  have he : StableHeat.W a z - Wg a ε zero t z =
      t*(potential a t (√t*z)-base a ε t (√t*z)) := by
    rw [Wg,rateAt,Y_zero,base,potential,mul_div_cancel_left₀ _ (sqrt_pos_of_pos ht).ne',
      mul_sub,mul_div_cancel₀ _ ht.ne']
  rw [he]
  exact ⟨mul_nonneg ht.le hb.1,(mul_le_mul_of_nonneg_left hb.2 ht.le).trans_eq
    (mul_div_cancel₀ _ ht.ne')⟩

/-- An explicit two-sided time profile for the increment, before taking a supremum. -/
theorem response_bound (ha : a ∈ Ioo (1:ℝ) 2) (hb : 0 < b) :
    ∃ C ≥ 1, ∀ {ε h L : ℝ} {f g : ℝ → ℝ}, 0 < ε → ε ≤ h → 0 ≤ L →
    Gaussian b L f → Data g → ∀ t > 0, ∀ x,
    let m := pulse a ε
    let j := test a h f
    0 ≤ backgroundIncrement a m g j t x ∧
    backgroundIncrement a m g j t x ≤ Y a m j t x - Y a m zero t x ∧
    Y a m j t x - Y a m zero t x ≤
      h^(-p a) * (C*L) * min 1 ((t/h)^(-(Lambda a+1/2))) := by
  obtain ⟨M⟩ := model ha
  let R := max 1 (1/b)
  let C := max 1 (M.responseC R)
  have hC : 1 ≤ C := le_max_left _ _
  have hc := zero_lt_one.trans_le hC
  refine ⟨C,hC,?_⟩
  intro ε h L f g he hh hL hf hg t ht x
  have hp := he.trans_le hh
  have H : Input a (pulse a ε) g := ⟨ha,(pulse_pos a he).le,hg⟩
  have H₀ : Input a (pulse a ε) zero := ⟨ha,(pulse_pos a he).le,data_zero⟩
  have J : Local a R L h (test a h f) :=
    local_test hb (le_max_left _ _) (le_max_right _ _) hf.1 hL hf.2 hp
  have hm := H.diminishing J.hg ht x
  have ez : (fun y => zero y + test a h f y) = test a h f := by ext; simp [zero]
  have h₀ := (H₀.add_bounds J.hg ht x).2.trans (J.warm _ _)
  have h₁ := M.response he hh le_rfl data_zero J ht x
  rw [ez] at h₀ h₁
  dsimp only
  refine ⟨hm.1,hm.2,?_⟩
  rw [mul_min_of_nonneg _ _ (by positivity),mul_one]
  apply le_min
  · apply h₀.trans
    rw [mul_comm _ (C*L)]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hL hC) (by positivity)
  · have heq : h^(-p a) * (C*L) * (t/h)^(-(Lambda a+1/2)) =
        C * L * h^ρ a (Lambda a) * amp (Lambda a) t := by
      rw [div_rpow ht.le hp.le, rpow_neg hp.le (Lambda a+1/2),div_inv_eq_mul,amp,
        show ρ a (Lambda a) = -p a + (Lambda a+1/2) by unfold ρ; ring,rpow_add hp (-p a) (Lambda a+1/2)]
      ring
    rw [heq]
    exact h₁.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hL) (by positivity)) (amp_pos _ ht).le)

theorem potential_localization (ha : a ∈ Ioo (1:ℝ) 2) (hb : 0 < b) :
    ∃ C > 0, ∀ {ε h L : ℝ} {f g : ℝ → ℝ}, 0 < ε → ε ≤ h → 0 ≤ L →
    Gaussian b L f → Data g → ∀ t > 0, ∀ z,
    Wg a ε (fun y => g y + test a h f y) t z - Wg a ε g t z ∈
      Icc 0 (C*L^(a-1) * min (t/h) ((t/h)^(-θ a))) := by
  obtain ⟨C,hC,hb'⟩ := response_bound ha hb
  have hc := zero_lt_one.trans_le hC
  have ha' := zero_lt_one.trans ha.1
  refine ⟨a*C^(a-1),by positivity,?_⟩
  intro ε h L f g he hh hL hf hg t ht z
  let m := pulse a ε
  let j := test a h f
  let x := √t*z
  have hp := he.trans_le hh
  have H : Input a m g := ⟨ha,(pulse_pos a he).le,hg⟩
  obtain ⟨hn,hm,h₁⟩ := hb' he hh hL hf hg t ht x
  have hu := sub_nonneg.mp hn
  have hv := H.nn ht x
  have hp' := sub_nonneg.mpr ha.1.le
  have h₀ := diff_power ha hv hu
  let β := -(Lambda a+1/2)
  have h₂ (w : ℝ) (hw : 0 ≤ w) (hw' : min 1 ((t/h)^β) ≤ w) :
      Wg a ε (fun y => g y+j y) t z - Wg a ε g t z ≤
        a*C^(a-1)*L^(a-1) * ((t/h)*w^(a-1)) := by
    rw [Wg,Wg,rateAt,rateAt,← mul_sub,← mul_sub]
    have hu' := (hm.trans h₁).trans (mul_le_mul_of_nonneg_left hw' (by positivity))
    rw [mul_assoc] at hu'
    have hl := h₀.trans (rpow_le_rpow hn hu' hp')
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl ha'.le) ht.le).trans
    rw [factor_power ha.1 hp (by positivity),mul_rpow (by positivity) hw,mul_rpow hc.le hL]
    exact le_of_eq (by ring)
  refine ⟨?_,?_⟩
  · rw [Wg,Wg,rateAt,rateAt]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (rpow_le_rpow hv hu hp') ha'.le) ht.le)
  rw [mul_min_of_nonneg _ _ (by positivity)]
  refine le_min (by simpa using h₂ 1 zero_le_one (min_le_left _ _)) ?_
  have ht' := div_pos ht hp
  have hr := h₂ ((t/h)^β) (by positivity) (min_le_right _ _)
  rw [← rpow_mul ht'.le,show β*(a-1) = -θ a - 1 by
      unfold β θ ρ; linear_combination -p_mul ha.1,rpow_sub_one ht'.ne',
      mul_div_cancel₀ _ ht'.ne'] at hr
  exact hr

#print axioms StableHeat.Mix.potential_deficit
#print axioms StableHeat.Mix.response_bound
#print axioms StableHeat.Mix.potential_localization
end StableHeat.Mix
