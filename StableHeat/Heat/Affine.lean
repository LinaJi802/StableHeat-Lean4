import StableHeat.Heat.Primitive

/-! Parabolic changes of variables for a weak trajectory. -/
noncomputable section
namespace StableHeat.Heat
open Real Set MeasureTheory Filter Topology
variable {a b c d η s t : ℝ} {u F : SpaceTime}

def affine (c d η y : ℝ) (u : SpaceTime) : SpaceTime :=
  fun r z => d * u (c*(r+η)) (√c*(z-y))

lemma affine_back (hc : 0 < c) (d η y t x r : ℝ) (u : SpaceTime) :
    back (affine c d η y u) t x r =
      d * back u (c*(t+η)) (√c*(x-y)) (c*(r+η)) := by
  unfold back affine
  rw [P_scale]
  simp only [P,show c*(t+η)-c*(r+η) = c*(t-r) by ring,sqrt_mul hc.le]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun z => by dsimp only; congr 1; ring)

lemma BB.affine {f : ℝ → ℝ} (h : BB f) (c d y) :
    BB (fun z => d*f (√c*(z-y))) := by
  obtain ⟨B,hb⟩ := h.bound
  exact BB.scale ⟨h.meas.comp (measurable_const.mul (measurable_id.sub measurable_const)),
    B,fun _ => hb _⟩ _

lemma Strip.affine (h : Strip u) (hc : 0 < c) (he : 0 ≤ η) (d y : ℝ) :
    Strip (affine c d η y u) := by
  refine ⟨fun _ hr => (h.bb _ (mul_pos hc (add_pos_of_pos_of_nonneg hr he))).affine _ _ _,?_⟩
  intro s t hs ht
  have hp := mul_pos hc (add_pos_of_pos_of_nonneg hs he)
  have hq := mul_le_mul_of_nonneg_left (add_le_add_left ht η) hc.le
  obtain ⟨C,hC,hb⟩ := h.bound _ _ hp hq
  refine ⟨|d| * C,by positivity,fun r hr x => ?_⟩
  rw [Heat.affine,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg d)
  exact hb _ ⟨mul_le_mul_of_nonneg_left (add_le_add_left hr.1 _) hc.le,
    mul_le_mul_of_nonneg_left (add_le_add_left hr.2 _) hc.le⟩ _

lemma affine_integrable {f : ℝ → ℝ} (hc : 0 < c)
    (hi : IntervalIntegrable f volume (c*(s+η)) (c*(t+η))) :
    IntervalIntegrable (fun r => f (c*(r+η))) volume s t := by
  have h := hi.comp_mul_left (c := c)
  rw [mul_div_cancel_left₀ _ hc.ne',mul_div_cancel_left₀ _ hc.ne'] at h
  simpa only [add_sub_cancel_right] using h.comp_add_right η

lemma affine_integral (f : ℝ → ℝ) (c d η s t : ℝ) :
    (∫ r in s..t, (d*c)*f (c*(r+η))) = d*(∫ i in c*(s+η)..c*(t+η), f i) := by
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_add_right
    (fun z => f (c*z)) η,mul_assoc,← smul_eq_mul c,
    intervalIntegral.smul_integral_comp_mul_left]

theorem Trajectory.affine (h : Trajectory u F) (hc : 0 < c) (he : 0 ≤ η) (d y : ℝ) :
    Trajectory (affine c d η y u) (affine c (d*c) η y F) := by
  refine of_primitive (h.toStrip.affine hc he _ _)
    (fun _ hr => (h.source _ (mul_pos hc (add_pos_of_pos_of_nonneg hr he))).affine _ _ _) ?_ ?_
  · intro s t hs ht x
    have hp := mul_pos hc (add_pos_of_pos_of_nonneg hs he)
    have hq := mul_le_mul_of_nonneg_left (add_le_add_left ht η) hc.le
    apply ((affine_integrable hc (h.back_integrable hp hq (√c*(x-y)))).const_mul (d*c)).congr
    exact fun r _ => (affine_back hc _ _ _ _ _ _ _).symm
  · intro s r t hs hr x
    have hp := mul_pos hc (add_pos_of_pos_of_nonneg hs he)
    have hq : c*(r+η) ∈ Icc (c*(s+η)) (c*(t+η)) :=
      ⟨mul_le_mul_of_nonneg_left (add_le_add_left hr.1 _) hc.le,
        mul_le_mul_of_nonneg_left (add_le_add_left hr.2 _) hc.le⟩
    simp only [affine_back hc]
    rw [affine_integral (back F _ _) c d η s r,h.increment hp hq,mul_sub]

end StableHeat.Heat
