import StableHeat.Bridge.Dense
import StableHeat.Bridge.Transfer

/-! Expected absolute difference between a limiting innovation and a finite schedule. -/
noncomputable section
namespace StableHeat.Joint
open Real Set MeasureTheory Filter Topology Poisson Cloud Loeb
open scoped ENNReal NNReal BoundedContinuousFunction
open SPDE Heat
variable {a s t r h ε C : ℝ} {μ ν : State} {d : ℕ → ℝ} {f g : ℝ → ℝ}

open Clock Function
variable {T : ℝ} {D : Set ℝ} {j k : ℕ}

variable {G H : Poisson.Field Space} {Y : ℕ → Poisson.Field World}

open SPDE.Dynkin
variable {x y z b : ℝ} {U V : ℝ × ℝ → ℝ}


namespace Run
variable (R : Run a μ d)


lemma output_int (hs : 0 ≤ s) (hst : s ≤ t) (hf : Smooth f) :
    Integrable (R.rawOutput s t f) (dist a) := by
  obtain ⟨C,hC⟩ := probe_bnd s t hf
  have hi := test_int (R.u_panel t).int (b := fun q => probeDrift s t f q.1)
    ((probe_meas s t hf).comp (f := Prod.fst) measurable_fst) (C := C) (fun _ => hC _)
  exact ((R.eval_int (hs.trans hst) hf.bb hf.smooth.continuous).sub
    (R.eval_int hs hf.bb hf.smooth.continuous)).sub
      (hi.integral_prod_right.const_mul (1/2:ℝ))

lemma output_bound (hs : 0 ≤ s) (hst : s ≤ t) (hf : Smooth f)
    (hg : Plan a (stages a) t s G) (hb : Budget (dist a) (charge a (R.input s t f) G) C)
    (hc : 0 < C) (he : 0 < ε) :
    Budget (dist a) (fun w => |R.rawOutput s t f w - payment a G w|)
      (4*ε + 2*(1+ε⁻¹)*(4*C+C)) := by
  obtain ⟨Y,hY⟩ := lift_plan hg
  have hk (n) := aware_plan (hY.plan n)
  have hi (n) := single_aware R.ha (R.hd n) μ hs hst hf.bb
  have hm := (R.output_meas hs hst hf).sub (payment_meas hg)
  refine ((R.tracks_single hs hst hf).sub (hY.tracks hg)).abs.fatou
    (fun n => continuous_abs.measurable.comp ((hi n).centered_meas.sub (hk n).centered_meas))
    (continuous_abs.measurable.comp hm) ?_
  filter_upwards [R.charge_transfer hs hf.bb hg hY hb hc] with n hn
  refine ⟨ae_of_all _ fun _ => abs_nonneg _,((hi n).centered_int.sub (hk n).centered_int).abs,?_⟩
  have h₁ : Known (flow a) (single a (d n) μ s t f) :=
    Cut.reward_known _ _ _ _ _ (hf.bb.meas.comp measurable_snd)
  refine ((hi n).estimate_sub (hk n) h₁ (hY.plan n).known hs hst
    (Cut.reward_time _ _ _ _ _ _) (hY.plan n).time he).trans ?_
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have heq := integral_prod _ (toll_int ((hi n).sub (hk n)).int)
  exact heq.le.trans hn

lemma close_output (hs : 0 ≤ s) (hst : s ≤ t) (hf : Smooth f)
    (he : 0 < ε) :
    ∃ G, Plan a (stages a) t s G ∧ ((∀ x, 0 ≤ f x) → ∀ w p, 0 ≤ G w p) ∧
      gap ((dist a).prod (intensity a)) (uncurry (R.input s t f)) (uncurry G) ≤ ENNReal.ofReal ε ∧
      dev (dist a) (R.rawOutput s t f) (payment a G) ≤ ENNReal.ofReal ε := by
  let e := ε/8
  have hp : 0 < e := by unfold e; positivity
  let c := ε/(20*(1+e⁻¹))
  have hc : 0 < c := by unfold c; positivity
  have hh : c ≤ ε := div_le_self he.le (by linarith [inv_pos.mpr hp])
  have hpos (h : ∀ x, 0 ≤ f x) :
      ∀ᵐ q ∂(dist a).prod (intensity a), 0 ≤ R.input s t f q.1 q.2 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const
      (R.input_known s t hf.bb.meas).meas)).mpr (ae_of_all _ (R.input_pos h s t))
  obtain ⟨G,hG,hp',hg⟩ := (R.input_known s t hf.bb.meas).signed hs hst
    (R.input_int hs t hf.bb) (R.input_time _ _ _) hpos hc
  refine ⟨G,hG,hp',(hg.bigger hh).cap,?_⟩
  have hb := R.output_bound hs hst hf hG (charge_budget hg) hc hp
  have heq : 4*e + 2*(1+e⁻¹)*(4*c+c) = ε := by
    have hh : 1+e⁻¹ ≠ 0 := by positivity
    unfold c
    field_simp
    unfold e
    ring
  simp only [dev,Real.eNorm_eq_ofReal_abs]
  exact (hb.bigger heq.le).cap

end Run
end StableHeat.Joint

