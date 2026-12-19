import checks.GuardWeight

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! A uniform estimate on the drift of the rescaled background,
with a positive coefficient of the background norm. -/
variable {φ : ℝ → ℝ}

lemma excess_nn (S : Scene f g) (hV : Data V) : ∀ᵐ y ∂volume, 0 ≤ excess V f g y :=
  S.order.mono fun y hy => mul_nonneg (sub_nonneg.mpr hy) (hV.nn y)

lemma weighted_integrable (S : Scene f g) {W : ℝ → ℝ} (hW : Data (fun y => V y*W y)) :
    Integrable (fun y => excess V f g y * W y) := by
  refine (excess_int S hW).1.congr (ae_of_all _ fun y => ?_)
  simp only [excess,mul_assoc]

lemma weighted_bound (S : Scene f g) (hV : Data V) (hW : Data W)
    (he : D = spread V f g) (hD : 0 < D) (hc : ∀ y, W y ≤ C) :
    PiD D V f g W ≤ C := by
  obtain ⟨hi,hu⟩ := excess_int S hV
  have hh := integral_mono_ae (weighted_integrable S (prod_data hV hW))
    (hi.mul_const C) ((excess_nn S hV).mono fun y hy =>
      mul_le_mul_of_nonneg_left (hc y) hy)
  rw [integral_mul_const,hu,← he] at hh
  rw [PiD,div_le_iff₀' hD]
  exact hh

lemma killed_test_bb (ha : a ∈ Ioo (1:ℝ) 2) (hφ : Data φ) (hm : BB (move a φ)) :
    BB (killed a φ) := by
  have he : killed a φ = fun y => move a φ y -
      a*((StableHeat.F a y)^(1/p a)*φ y) := by funext y; rw [killed,mul_assoc]
  rw [he]
  exact hm.sub ((prod_data (power_data (profile_data ha)
    (by have := one_lt_p ha; positivity)) hφ).toBB.scale _)

lemma bar_negative (S : Slice g) (ha : a ∈ Ioo (1:ℝ) 2) (hr : 0 < r)
    (hφ : Data φ) (hm : BB (move a φ))
    (hk : ∀ y, killed a φ y ≤ -c * φ y) (x) :
    bar a r x g (killed a φ) ≤ -c*bar a r x g φ := by
  have hi := S.integral (zoom_bb (killed_test_bb ha hφ hm) a r x)
  have hj := S.integral (zoom_bb hφ.toBB a r x)
  rw [bar,bar,pair,pair,← integral_const_mul]
  refine integral_mono hi (hj.const_mul _) fun y => ?_
  rw [zoom,zoom,mul_left_comm (-c),mul_left_comm (-c)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hk _) (by positivity)) (S.nn y)

theorem y_damping (ha : a ∈ Ioo (1:ℝ) 2) (hp : p a < 10/9) :
    ∃ A > 0, ∃ c > 0, ∃ K ≥ 0,
      ∀ {f g : ℝ → ℝ} {r x b D : ℝ}, Scene f g → 0 < r → b ≤ 1 →
        D = spread (infiniteTest a r x) f g → 0 < D →
        yDrift a b D r x f g (guardTest a A) ≤ K - c*bar a r x g (guardTest a A) := by
  obtain ⟨A,hA,c,hc,hd⟩ := strictly_killed ha hp
  have hw := guard_weight ha hp hA.le
  obtain ⟨B,hB⟩ := hw.bound
  have hB' := (abs_nonneg _).trans (hB 0)
  have hₚ := inv_nonneg.mpr (zero_le_one.trans (one_lt_p ha).le)
  refine ⟨A,hA,c,hc,(p a)⁻¹*B,mul_nonneg hₚ hB',?_⟩
  intro f g r x b D S hr hb he hD
  have hφ := guard_data ha hA.le
  have hm := guard_move_bb ha A
  have hu := (gy S ha hr hb hD hφ hm x).2
  have hl := bar_negative S.low ha hr hφ hm hd x
  have hh : Data (centered r x (powerTest a (guardTest a A))) :=
    ⟨⟨hw.meas.comp (show Measurable (coord r x) by unfold coord; fun_prop),B,fun y => hB _⟩,
      fun y => hw.nn _⟩
  have h₁ := weighted_bound S (infinite_data ha hr x) hh he hD
    (fun y => (le_abs_self _).trans (hB (coord r x y)))
  exact hu.trans ((add_le_add hl (mul_le_mul_of_nonneg_left h₁ hₚ)).trans_eq (by ring))

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.weighted_bound
#print axioms StableHeat.Growth.Sampling.bar_negative
#print axioms StableHeat.Growth.Sampling.y_damping

