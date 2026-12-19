import checks.ResidualOnCompacts

noncomputable section
namespace StableHeat.Gap
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal
open Form Shooting Mix
open scoped BoundedContinuousFunction
variable {a s t T x y z C D R c b ε : ℝ} {u v V : SpaceTime}
  {Q : Frame a} {F G : ℝ →ᵇ ℝ} {g : ℝ → ℝ}

lemma small_ratio (Q : Frame a) (R : ℝ) :
    ∃ η ∈ Ioc (0:ℝ) 1, ∀ q ∈ Ioc (0:ℝ) η,
      exp (Lambda a) * mehlerC * q^delta a ≤ exp (-(R^2)/2) * (unitFloor Q ^ 2 / 2) := by
  have hp := (delta_bounds Q.ha).1
  have h : ContinuousAt (fun q : ℝ => exp (Lambda a) * mehlerC * q^delta a) 0 :=
    by fun_prop (disch := first | exact hp.le | right; exact hp.le)
  have hf := h.eventually (gt_mem_nhds (show exp (Lambda a) * mehlerC * (0:ℝ)^delta a <
      exp (-(R^2)/2) * (unitFloor Q ^ 2 / 2) by
    rw [zero_rpow hp.ne',mul_zero]
    have := unitFloor_pos Q
    positivity))
  have hpos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  obtain ⟨η,h₁,h₂,h₃⟩ := ((hf.filter_mono nhdsWithin_le_nhds).and
    (hpos.and ((gt_mem_nhds (zero_lt_one : (0:ℝ) < 1) :
      ∀ᶠ x in 𝓝 (0:ℝ), x < 1).filter_mono nhdsWithin_le_nhds))).exists
  refine ⟨η,⟨h₂,h₃.le⟩,fun q hq => le_trans ?_ h₁.le⟩
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow hq.1.le hq.2 hp.le) (by unfold mehlerC; positivity)

theorem ground_long (Q : Frame a) (R : ℝ) :
    ∃ η ∈ Ioc (0:ℝ) 1, ∀ {s T : ℝ} {u : SpaceTime}, 0 < s → s ≤ T →
      s/(T/exp 1) ≤ η → Killed s T (Mix.potential a) u → u s = incoming a s 1 →
      ∀ z, |z| ≤ R → unitFloor Q ^ 2 / 2 ≤ gauged a u T z := by
  obtain ⟨η,hη,H⟩ := small_ratio Q R
  refine ⟨η,hη,?_⟩
  intro s T u hs ht hq hu he z hz
  have hp := div_pos (hs.trans_le ht) (exp_pos 1)
  have h₁ := ground_final_smoothing Q hs ((div_le_one hp).mp (hq.trans hη.2)) hu he z
  have h₂ : exp (-(R^2)/2) ≤ exp (-(z^2)/2) := by
    rw [exp_le_exp]
    linarith [sq_le_sq.mpr (hz.trans (le_abs_self _))]
  have h₃ := le_of_mul_le_mul_left ((h₁.trans (H _ ⟨div_pos hs hp,hq⟩)).trans
    (mul_le_mul_of_nonneg_right h₂ (by positivity))) (exp_pos _)
  have h₄ := (abs_le.mp h₃).1
  linarith [projected_floor Q z]

end StableHeat.Gap

#print axioms StableHeat.Gap.small_ratio
#print axioms StableHeat.Gap.ground_long

