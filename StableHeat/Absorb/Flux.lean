import StableHeat.Absorb.Weight

/-! Uniform absorption inequality for the integrated compensator.
The only dependence of the error on L is through the two displayed
quantities. The coefficient of the deficit is independent of L. -/
noncomputable section
namespace StableHeat.Jump.Tune
open Set Real Filter Topology MeasureTheory SPDE Bands Physical
variable (q : Tune) {a τ T h : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ m} {M₀ : Poisson.Noise a P ℱ}
  {X Y : Path Ω} {u v : Density Ω} {μ : State}

lemma cost_eq (a h B D : ℝ) :
    q.k a h * (B*q.sourceScale a)+5*(D*heatPow a h*q.scale a) =
      (price a*B+5*D)*heatPow a h*q.scale a := by
  unfold k
  rw [show price a*q.δ^(1-a)*heatPow a h*(B*q.sourceScale a) =
    price a*B*heatPow a h*(q.δ^(1-a)*q.sourceScale a) by ring,q.source_scale]; ring

def mean (P : Measure Ω) (τ T a : ℝ) (u v : Density Ω) (h : ℝ) :=
  q.meanR spatialWeight T P τ a h u v

lemma debit_budget (T) (hx : Solution M₀ μ X u) (hy : Solution M₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) :
    ∃ C > 0, ∀ q : Tune, ∀ h > 0, h^γ a ≤ q.δ →
    Budget (zone spatialWeight P τ T) (q.debit a h u v)
      (C*heatPow a h*q.scale a+512*q.mean P τ T a u v h) := by
  obtain ⟨B,hB,hb⟩ := source_budget spatialWeight T hx hy ha hτ
  obtain ⟨D,hD,hd⟩ := bias_budget spatialWeight T hx hy ha hτ
  obtain ⟨E,hE,he⟩ := R_budget spatialWeight T hx hy ha hτ
  have hp := price_pos a
  refine ⟨price a*B+5*D,by positivity,fun t r hr ht => ?_⟩
  have hi := he t r hr (ht.trans t.dB)
  have hj : Budget (zone spatialWeight P τ T) (t.Rₛ a r u v) (t.mean P τ T a u v r) :=
    ⟨hi.nn,hi.int,le_rfl⟩
  rw [← t.cost_eq]
  exact (((hb t r hr ht).scale (t.k_pos _ hr).le).add
    ((hd t r hr (ht.trans t.dB)).scale (by norm_num : (0:ℝ) ≤ 5))).add (hj.scale (by norm_num))

def residual (C T a : ℝ) (P : Measure Ω) (τ : ℝ) (u v : Density Ω) (h : ℝ) :=
  unitCap T * (C*heatPow a h*q.scale a + 512*q.mean P τ T a u v h)

theorem absorption (T) (hx : Solution M₀ μ X u) (hy : Solution M₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) :
    ∃ C > 0, ∀ q : Tune, ∀ h ∈ Ioc (0:ℝ) 1, h^γ a ≤ q.δ →
    flux q τ T P a u v h ≤ q.k a h * deficit q τ T P X Y u v h +
      q.residual C T a P τ u v h := by
  obtain ⟨C,hC,hc⟩ := debit_budget T hx hy ha hτ
  refine ⟨C,hC,fun t r hr ht => ?_⟩
  have hi := hc t r hr.1 ht
  have hg := (spaceGap_int t hx hy hτ.le hr T).const_mul (t.k a r)
  have hd := hi.int.const_mul (unitCap T)
  rw [t.flux_integral hx hy ha hτ.le hr T,deficit_jensen t hx hy hτ.le hr T]
  refine (integral_mono_ae (t.weightedJ_int hx hy ha hτ.le hr T) (hg.add hd)
    (t.weighted_bound hx hy ha hτ.le hr T)).trans ?_
  rw [integral_add' hg hd,integral_const_mul,integral_const_mul,residual]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hi.le (unitCap_pos T).le)

end StableHeat.Jump.Tune
