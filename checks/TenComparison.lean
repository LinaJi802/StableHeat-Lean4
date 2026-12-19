import checks.HalfSlopeBarrier

noncomputable section
namespace Manuscript.Enclosure
open Real Set Filter Topology MeasureTheory Function StableHeat StableHeat.Form
open scoped ENNReal NNReal
variable {a b c x t l : ℝ} {f g u v V W : ℝ → ℝ}

variable (P : StableHeat.Profile a)

lemma quarter_decay :
    Tendsto (fun x => P.F x * exp (x^2/4)) atTop (𝓝 0) := by
  obtain ⟨C,_,hc⟩ := P.above (3/8) (by norm_num) (by norm_num)
  have he := tendsto_exp_atBot.comp
    ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).const_mul_atTop_of_neg
      (by norm_num : -(1/8:ℝ) < 0))
  have h := he.const_mul C
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun t => (mul_pos (P.pos t) (exp_pos _)).le) ?_
  intro t
  refine (mul_le_mul_of_nonneg_right (hc t) (exp_pos (t^2/4)).le).trans_eq ?_
  rw [mul_assoc,← exp_add]
  simp only [Function.comp_apply]
  congr 2
  ring

lemma lower_gaussian (ha : 19/10 < a) (h₀ : 5 ≤ P.U 10) :
    ∃ c > 0, ∀ t ≥ 10, c * exp (-(t^2)/4) ≤ P.F t := by
  let G := fun x => P.F x * exp (x^2/4)
  have hd (x) : HasDerivAt G ((P.U x-x/2)*G x) x := by
    refine ((P.dF x).mul ((((hasDerivAt_id' x).pow 2).div_const 4).exp)).congr_deriv ?_
    have hh := P.pos x
    unfold G StableHeat.Profile.U
    simp only [Pi.pow_apply]
    field_simp
    ring
  refine ⟨G 10,mul_pos (P.pos _) (exp_pos _),fun t ht => ?_⟩
  have hi := inc_of_hasDeriv ht (f := G) (fun z _ => (hd z).continuousAt.continuousWithinAt)
    (fun z hz => ⟨_,hd z,mul_nonneg (sub_nonneg.mpr (half_slope P ha h₀ hz.1.le))
      (mul_pos (P.pos _) (exp_pos _)).le⟩)
  rw [neg_div,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  exact hi

theorem ten_by_decay (ha : 19/10 < a) : P.U 10 < 5 := by
  by_contra! hn
  obtain ⟨c,hc,h⟩ := lower_gaussian P ha hn
  refine hc.not_ge (ge_of_tendsto (quarter_decay P) ?_)
  filter_upwards [eventually_ge_atTop 10] with t ht
  have he := h t ht
  rwa [neg_div,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)] at he

end Manuscript.Enclosure

#print axioms Manuscript.Enclosure.quarter_decay
#print axioms Manuscript.Enclosure.lower_gaussian
#print axioms Manuscript.Enclosure.ten_by_decay
