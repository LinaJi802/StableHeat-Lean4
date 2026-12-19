import StableHeat.Absorb.Scale
import StableHeat.Factor.Action

/-! Equation (2.40) with the exponential integrating factor, including
absolute continuity at the left endpoint. The main proof also gives a
shorter direct absorption argument on a fixed fraction of the interval. -/
noncomputable section
namespace StableHeat
open Real Set Filter Topology MeasureTheory Growth

namespace Balance
variable {H : ℝ} {k D G J e : ℝ → ℝ}

def factor (k : ℝ → ℝ) (r : ℝ) := exp (-(∫ v in Ioc 0 r, k v))

lemma factor_le (hn : ∀ r > 0, 0 ≤ k r) (r) : factor k r ≤ 1 := by
  rw [factor,exp_le_one_iff,neg_nonpos]
  exact setIntegral_nonneg measurableSet_Ioc (fun v hv => hn v hv.1)

lemma factor_scalar (hH : 0 < H) (hn : ∀ r > 0, 0 ≤ k r) (hi : IntegrableOn k (Ioc 0 H)) :
    Scalar 0 H (factor k) (fun r => factor k r * (0-k r)) := by
  let F := fun r => (0:ℝ) - ∫ v in Ioc 0 r, k v
  have hh : Scalar 0 H F (fun r => 0-k r) :=
    (Scalar.const 0 0 H).sub (Scalar.primitive hi hH.le)
  have hl : LipschitzOnWith 1 exp (Iic 0) :=
    (convex_Iic (0:ℝ)).lipschitzOnWith_of_nnNorm_deriv_le (fun _ _ =>
      Real.differentiableAt_exp) fun x hx => by
      rw [Real.deriv_exp]
      exact_mod_cast (show ‖exp x‖ ≤ 1 by
        rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
        exact exp_le_one_iff.mpr hx)
  have he (r) : factor k r = exp (F r) := by simp [factor,F]
  have ha := hl.comp_absolutelyContinuousOnInterval (g := F)
    (fun r _ => exp_le_one_iff.mp (by rw [← he]; exact factor_le hn r)) hh.ac
  refine ⟨ha.congr (fun r _ => (he r).symm),?_⟩
  filter_upwards [hh.diff] with r hr
  rw [show factor k = fun u => exp (F u) from funext he]
  exact hr.exp

theorem Increment.weighted (b : Increment D G J) (hx : H ∈ Ioc (0:ℝ) 1)
    (hn : ∀ r > 0, 0 ≤ k r) (hk : IntegrableOn k (Ioc 0 H)) (he : IntegrableOn e (Ioc 0 H))
    (hJ : ∀ h ∈ Ioc 0 H, J h ≤ k h*D h + e h) :
    (∫ r in Ioc 0 H, factor k r * G r) ≤
      -factor k H * D H + ∫ r in Ioc 0 H, factor k r * e r := by
  have hs := factor_scalar hx.1 hn hk
  have hu : Ioc 0 H ⊆ Ioc (0:ℝ) 1 := Ioc_subset_Ioc_right hx.2
  have hj := b.full.mono_set hu
  have hg := b.input.mono_set hu
  have hi {f : ℝ → ℝ} (hf : IntegrableOn f (Ioc 0 H)) :
      IntegrableOn (fun r => factor k r*f r) (Ioc 0 H) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1.le).mp
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1.le).mpr hf).continuousOn_mul
        hs.ac.continuousOn)
  have hd := (Scalar.primitive hj hx.1.le).sub (Scalar.primitive hg hx.1.le)
  have hp := hs.mul hd
  have ht := hp.integral hx.1.le
  have h₀ := hp.int hx.1.le
  have h₁ := hi hg
  have hh := integral_mono_ae (h₀.add h₁) (hi he) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    simp only [Pi.add_apply]
    rw [← eq_sub_of_add_eq (b.primitive (hu hr))]
    linarith only [mul_le_mul_of_nonneg_left (hJ r hr) (show 0 ≤ factor k r from (exp_pos _).le)])
  rw [integral_add' h₀ h₁,ht,← eq_sub_of_add_eq (b.primitive hx)] at hh
  simp only [Ioc_self,Measure.restrict_empty,integral_zero_measure,sub_zero,mul_zero] at hh
  linarith only [hh]

end Balance

namespace Jump.Tune
open SPDE Bands Physical
variable {a H L τ T : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ m} {M₀ : Poisson.Noise a P ℱ}
  {X Y : Path Ω} {u v : Density Ω} {μ : State}

/-- Exact leading power and a remainder converging to zero, as in (2.39). -/
theorem residual_asymptotic (hx : Solution M₀ μ X u) (hy : Solution M₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) (hl : 1 ≤ Lambda a)
    (T C : ℝ) (hL : 1 ≤ L) :
    ∃ R : ℝ → ℝ, Tendsto R (𝓝[>] 0) (𝓝 0) ∧ ∀ H ∈ Ioc (0:ℝ) 1,
      (∫ r in Ioc 0 H, (atH a hL H).residual C T a P τ u v r)/H =
        (unitCap T*C/drain a)*H^(Lambda a-1)*L^(1+Qr a-a) + R H := by
  refine ⟨fun H => unitCap T*512*tailAvg T P τ a hL u v H,?_,fun H hH => ?_⟩
  · have h : Tendsto (tailAvg T P τ a hL u v) (𝓝[>] 0) (𝓝 0) :=
      low T hx hy ha hτ hl hL
    simpa only [mul_zero] using h.const_mul (unitCap T*512)
  obtain ⟨B,_,hb⟩ := small_time spatialWeight T hx hy ha hτ hl hL
  have hi := hb H hH 1 ⟨zero_lt_one,le_rfl⟩
  rw [one_mul] at hi
  have hj : IntegrableOn ((atH a hL H).mean P τ T a u v) (Ioc 0 H) := hi.int
  have hk := ((heatPow_int ha hH.1.le).const_mul C).mul_const ((atH a hL H).scale a)
  unfold residual
  rw [integral_const_mul,integral_add hk (hj.const_mul 512),integral_const_mul,
    integral_mul_const,integral_const_mul,heatPow_total ha hH.1.le,scale,
    atH_L,atH_δ _ _ hH.1,rpow_sub hH.1,rpow_one,← drain_scale ha hH.1]
  unfold tailAvg window mean tailExp
  ring

lemma factor_range (ha : a ∈ Ioo (1:ℝ) 2) (hL : 1 ≤ L) (hH : 0 < H) :
    ∀ r ∈ Icc (0:ℝ) H, Balance.factor ((atH a hL H).k a) r ∈
      Icc (exp (-(price a/drain a))) 1 := by
  intro r hr
  let q := atH a hL H
  have hi : IntegrableOn (q.k a) (Ioc 0 H) := (heatPow_int ha hH.le).const_mul _
  have ht : (∫ r in Ioc 0 H, q.k a r) = price a/drain a := by
    simpa [q] using k_mass ha hH zero_lt_one hL
  refine ⟨exp_le_exp.mpr (neg_le_neg ?_),Balance.factor_le (fun t ht => (q.k_pos _ ht).le) r⟩
  rw [← ht]
  exact setIntegral_mono_set hi ((ae_restrict_mem measurableSet_Ioc).mono fun _ hh =>
    (q.k_pos _ hh.1).le) (Eventually.of_forall (Ioc_subset_Ioc_right hr.2))

/-- Equation (2.40) for the actual deficit and the two solutions. -/
theorem averaged (hx : Solution M₀ μ X u) (hy : Solution M₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) (ht : τ ≤ T) (hl : 1 ≤ Lambda a) :
    ∃ C > 0, ∀ {L : ℝ} (hL : 1 ≤ L), ∀ H ∈ Ioc (0:ℝ) 1,
      let q := atH a hL H
      let w := Balance.factor (q.k a)
      (∫ h in Ioc 0 H, w h * (score q T P X Y T h - score q T P X Y τ h)) ≤
        -w H * deficit q τ T P X Y u v H +
          ∫ h in Ioc 0 H, w h * q.residual C T a P τ u v h := by
  obtain ⟨C,hC,hc⟩ := absorption T hx hy ha hτ
  refine ⟨C,hC,fun {L} hL H hH => ?_⟩
  let q := atH a hL H
  have hi : IntegrableOn (q.k a) (Ioc 0 H) := (heatPow_int ha hH.1.le).const_mul _
  exact (increments q hx hy ha hτ.le ht).weighted hH (fun _ hr => (q.k_pos _ hr).le)
    hi (residual_budget T hx hy ha hτ hl hL hH hC.le).int
    (fun _ hh => hc q _ ⟨hh.1,hh.2.trans hH.2⟩ (atH_unit ha hL hh))

end Jump.Tune
end StableHeat

#print axioms StableHeat.Balance.Increment.weighted
#print axioms StableHeat.Jump.Tune.residual_asymptotic
#print axioms StableHeat.Jump.Tune.factor_range
#print axioms StableHeat.Jump.Tune.averaged

