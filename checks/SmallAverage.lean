import checks.SmallDirection
import checks.DensityBands

/-! Equations (2.34)–(2.35) for the entire low-density part of S and
for the discarded jumps. Keep the intermediate truncated moment. -/
noncomputable section
namespace StableHeat.Jump.Tune
open Real Set MeasureTheory Filter Topology SPDE Bands
variable {a h τ x C : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ m} {M₀ : Poisson.Noise a P ℱ}
  {X Y : Path Ω} {u v : Density Ω} {μ : State} {f g : ℝ → ℝ}

variable (θ : Measure ℝ) [IsFiniteMeasure θ] (T : ℝ)

theorem small_average (hx : Solution M₀ μ X u) (hy : Solution M₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) :
    ∃ C > 0, ∀ q : Tune, ∀ h > 0, h^γ a ≤ q.B →
      let Z := zone θ P τ T
      let I := ∫ w, Bands.low (2-a) q.B (Aₛ u v h w) ∂Z
      Budget Z (q.smallS a h u v) (Both.cap a*heatPow a h*(2*q.L)^(a-1)*I) ∧
      Both.cap a*heatPow a h*(2*q.L)^(a-1)*I ≤
        Both.cap a*2^(a-1)*C*q.L^(1+Qr a)*q.δ^(2+Qr a-a)*heatPow a h ∧
      Budget Z (q.smallOut a h u v) (8/q.L^2 * (Both.cap a*heatPow a h)*I) ∧
      8/q.L^2 * (Both.cap a*heatPow a h)*I ≤
        8*Both.cap a*C*heatPow a h*q.δ^(2+Qr a-a)*q.L^(Qr a-a) := by
  obtain ⟨C,hC,h⟩ := low_zone_direct θ T hx hy ha hτ (sub_pos.mpr ha.2)
  refine ⟨C,hC,fun q r hr hb => ?_⟩
  have hi := h r hr q.B hb
  have ht := heatPow_pos a hr
  have hc₀ := Both.cap_pos a
  have hl := q.L_pos
  let Z := zone θ P τ T
  let F := fun w => Bands.low (2-a) q.B (Aₛ u v r w)
  have hj : Budget Z F (∫ w, F w ∂Z) := ⟨hi.nn,hi.int,le_rfl⟩
  have he : ∀ᵐ w ∂Z, q.smallS a r u v w ∈
      Icc 0 (Both.cap a*heatPow a r*(2*q.L)^(a-1)*F w) ∧
      q.smallOut a r u v w ∈ Icc 0 (8/q.L^2 * (Both.cap a*heatPow a r)*F w) := by
    filter_upwards [site_slices θ hx hτ.le T,site_slices θ hy hτ.le T] with w hf hg
    exact ⟨q.crude_site ha hr hf.slice hg.slice w.1,q.discarded_site ha hr hf.slice hg.slice w.1⟩
  have hm := q.smallS_meas hx.predictable hy.predictable a r
  have hn : Measurable (q.smallOut a r u v) :=
    hm.sub (q.mRₛ a hx.predictable hy.predictable measurable_id' measurable_const)
  have hp : 0 ≤ Both.cap a*heatPow a r*(2*q.L)^(a-1) := by positivity
  have hk : 0 ≤ 8/q.L^2 * (Both.cap a*heatPow a r) := by positivity
  exact ⟨(hj.scale hp).mono hm (he.mono fun _ hy => hy.1.1) (he.mono fun _ hy => hy.1.2),
    (mul_le_mul_of_nonneg_left hi.le hp).trans_eq (q.crude_constant _ _ _),
    (hj.scale hk).mono hn (he.mono fun _ hy => hy.2.1) (he.mono fun _ hy => hy.2.2),
    (mul_le_mul_of_nonneg_left hi.le hk).trans_eq (q.out_constant _ _ _)⟩

end StableHeat.Jump.Tune

#print axioms StableHeat.Jump.Tune.small_average
