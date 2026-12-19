import StableHeat.Low.Power

/-! Directional cost below B, split into retained and discarded jumps. -/
noncomputable section
namespace StableHeat.Jump.Tune
open Real Set MeasureTheory Filter Topology SPDE Bands
variable {a h τ x C : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ m} {M₀ : Poisson.Noise a P ℱ}
  {X Y : Path Ω} {u v : Density Ω} {μ : State} {f g : ℝ → ℝ}

variable (q : Tune)

def smallS (a h : ℝ) (u v : Density Ω) (w : Site Ω) :=
  below q.B (Aₛ u v h w) (q.Sₛ a h u v w)

def smallOut (a h : ℝ) (u v : Density Ω) (w : Site Ω) :=
  q.smallS a h u v w - q.Rₛ a h u v w

lemma crude_site (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (hf : Slice f) (hg : Slice g) (x) :
    below q.B (A h x f g) (q.S a h x f g) ∈
      Icc 0 (Both.cap a*heatPow a h*(2*q.L)^(a-1)*Bands.low (2-a) q.B (A h x f g)) := by
  have hc := Both.cap_pos a
  have ht := heatPow_pos a hh
  have hl := q.L_pos
  refine ⟨below_nn _ _ (q.S_nn a hh hf hg _),?_⟩
  rw [below]
  split
  next hA =>
    refine (q.scalar_bound ha.1 hh hf hg x).le.trans ?_
    rw [mul_left_comm,mul_assoc (Both.cap a*heatPow a h),low_eq (sub_pos.mpr ha.2)
      (A_nn hh hf.nn hg.nn x) hA]
    apply mul_le_mul_of_nonneg_left _ (mul_pos hc ht).le
    rcases (A_nn hh hf.nn hg.nn x).eq_or_lt with he|hp
    · rw [← he,mul_zero]; positivity
    exact q.width_small ha hp hA
  next => exact mul_nonneg (by positivity) (low_nn _ _ _)

lemma discarded_site (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (hf : Slice f) (hg : Slice g) (x) :
    below q.B (A h x f g) (q.S a h x f g) - q.R a h x f g ∈
      Icc 0 (8/q.L^2 * (Both.cap a*heatPow a h)*Bands.low (2-a) q.B (A h x f g)) := by
  have hc := Both.cap_pos a
  have ht := heatPow_pos a hh
  have hl := q.L_pos
  by_cases hA : A h x f g ≤ q.B
  · rw [below,ite_eq_left hA]
    refine ⟨sub_nonneg.mpr ?_,sub_le_iff_le_add'.mpr (q.sign_bound ha hh hf hg hA)⟩
    rw [R,below,ite_eq_left hA,S]
    apply integral_mono (q.kept_budget ha.1 hh hf hg x).int
      (q.scalar_bound ha.1 hh hf hg x).int
    intro y
    unfold kept
    split
    · exact le_rfl
    exact q.scalar_nn _ hh hf hg _ _
  rw [R,below,below,ite_eq_right hA,ite_eq_right hA,sub_zero]
  exact ⟨le_rfl,mul_nonneg (by positivity) (low_nn _ _ _)⟩

lemma out_constant (a h C : ℝ) :
    8/q.L^2 * (Both.cap a*heatPow a h)*(C*q.B^(2-a+Qr a)) =
      8*Both.cap a*C*heatPow a h*q.δ^sourceExp a*q.L^(Qr a-a) := by
  have hl := q.L_pos
  rw [B,mul_rpow hl.le q.dp.le,show 2-a+Qr a=sourceExp a by unfold sourceExp;ring]
  rw [show sourceExp a = 2+(Qr a-a) by unfold sourceExp;ring,rpow_add hl,
    rpow_two]
  field_simp

lemma smallS_meas (hu : Predictable ℱ u) (hv : Predictable ℱ v) (a h : ℝ) :
    Measurable (q.smallS a h u v) :=
  below_meas (mA hu hv measurable_id' measurable_const)
    (q.mSₛ a hu hv measurable_id' measurable_const) _

end StableHeat.Jump.Tune

#print axioms StableHeat.Jump.Tune.crude_site
#print axioms StableHeat.Jump.Tune.discarded_site
#print axioms StableHeat.Jump.Tune.out_constant
