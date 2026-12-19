import StableHeat.SPDE.Borel
import StableHeat.Heat.Response

/-! Passing to the linearized conditional expectation at zero. -/
noncomputable section
namespace StableHeat.SPDE
open Real Set Filter MeasureTheory Topology Heat Poisson
variable {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {a s t B : ℝ} {d : ℕ → ℝ}

lemma eval_scale (μ : State) (c : ℝ) (g : ℝ → ℝ) :
    eval μ (fun y => c*g y) = c * eval μ g := integral_const_mul _ _

lemma eval_add (μ : State) {w : ℝ → ℝ} (hg : BB g) (hw : BB w) :
    eval μ (fun y => g y + w y) = eval μ g + eval μ w :=
  integral_add hg.integrable hw.integrable

lemma small_exp {v : ℝ} (hv : 0 ≤ v) :
    v/(1+v) ≤ 1-exp (-v) ∧ 1-exp (-v) ≤ v := by
  have hp := (show 0 < 1+v by positivity)
  rw [div_le_iff₀ hp]
  constructor
  · have h : exp (-v)*(1+v) ≤ 1 := by
      rw [exp_neg,inv_mul_le_iff₀ (exp_pos _),mul_one,add_comm]
      exact add_one_le_exp _
    linarith
  · linarith [add_one_le_exp (-v)]

lemma first_limit (μ : State) (hd : ∀ n, 0 < d n) (hl : Tendsto d atTop (𝓝 0))
    (hf : ∀ n, Data (f n)) (hb : ∀ n x, |f n x| ≤ d n * B)
    (he : ∀ x, Tendsto (fun n => f n x / d n) atTop (𝓝 (g x))) :
    Tendsto (fun n => (1-transform (f n) μ)/d n) atTop (𝓝 (eval μ g)) := by
  have hu : Tendsto (fun n => eval μ (f n) / d n) atTop (𝓝 (eval μ g)) := by
    have hw := eval_limit μ (f := fun n x => f n x / d n)
      (fun n => (hf n).meas.div_const _) (B := B) (fun n x => ?_) he
    · simpa only [eval,integral_div] using hw
    rw [abs_div,abs_of_pos (hd n),div_le_iff₀ (hd n),mul_comm B]
    exact hb _ _
  have hz : Tendsto (fun n => eval μ (f n)) atTop (𝓝 0) := by
    simpa only [div_mul_cancel₀ _ (hd _).ne',mul_zero] using hu.mul hl
  have hlo := hu.div (hz.const_add 1) (by norm_num)
  rw [add_zero,div_one] at hlo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hu (fun n => ?_) (fun n => ?_)
  · simp only [Pi.div_apply]
    rw [div_right_comm]
    exact div_le_div_of_nonneg_right (small_exp (eval_nn μ (hf n).nn)).1 (hd n).le
  · exact div_le_div_of_nonneg_right (small_exp (eval_nn μ (hf n).nn)).2 (hd n).le

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X : Path Ω} {μ : State} {u : Density Ω}

lemma Segment.eval_integrable (h : Segment N μ X u t) (ht : 0 ≤ t) (hg : Data g) :
    Integrable (fun ω => eval (X t ω) g) P := by
  obtain ⟨C,hc⟩ := hg.bound
  have hm := (eval_meas_nn hg.meas hg.nn).comp ((h.adapted t ht).mono (ℱ.le _) le_rfl)
  exact ((h.mass_bound ht).1.const_mul C).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact bound_eval _ hc)

lemma Segment.first_limit_set (h : Segment N μ X u t) (ht : 0 ≤ t) (A : Set Ω)
    (hd : ∀ n, 0 < d n) (hl : Tendsto d atTop (𝓝 0))
    (hf : ∀ n, Data (f n)) (hb : ∀ n x, |f n x| ≤ d n * B)
    (he : ∀ x, Tendsto (fun n => f n x / d n) atTop (𝓝 (g x))) :
    Tendsto (fun n => ((∫ _ in A, (1:ℝ) ∂P) - ∫ ω in A, transform (f n) (X t ω) ∂P)/d n)
      atTop (𝓝 (∫ ω in A, eval (X t ω) g ∂P)) := by
  let F := fun n ω => (1-transform (f n) (X t ω))/d n
  have hi n := (h.transform_integrable ht (hf n).meas (hf n).nn).integrableOn (s := A)
  have hF : Tendsto (fun n => ∫ ω in A, F n ω ∂P) atTop
      (𝓝 (∫ ω in A, eval (X t ω) g ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω => B*mass (X t ω))
      (fun n => (((integrable_const (1:ℝ)).sub (hi n)).div_const (d n)).aestronglyMeasurable)
      ((h.mass_bound ht).1.const_mul B).integrableOn (fun n => ae_of_all _ fun ω => ?_)
      (ae_of_all _ fun ω => first_limit _ hd hl hf hb he)
    have hn := eval_nn (X t ω) (hf n).nn
    have hp := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hn))
    unfold F transform
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg hp (hd n).le),div_le_iff₀ (hd n)]
    refine (small_exp hn).2.trans ((le_abs_self _).trans ((bound_eval _ (hb n)).trans ?_))
    exact le_of_eq (by ring)
  apply hF.congr'
  exact .of_forall fun n => by
    dsimp only [F]
    rw [integral_div,integral_sub (integrable_const _) (hi n)]

theorem Segment.mean_set (h : Segment N μ X u t) (ha : a ∈ Ioo (1:ℝ) 2)
    (hg : Data g) (hs : 0 ≤ s) (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    (∫ ω in A, eval (X t ω) g ∂P) =
      ∫ ω in A, eval (X s ω) (Heat.P (t-s) g) ∂P := by
  obtain ⟨B,hb⟩ := hg.bound
  let d := fun n : ℕ => 1/((n:ℝ)+1)
  have hd (n) : 0 < d n := by unfold d; positivity
  have hl : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let w := fun n y => d n*g y
  have hw (n) : Data (w n) := hg.scale (hd n).le
  have hb' (n y) : |w n y| ≤ d n * B := by
    unfold w
    rw [abs_mul,abs_of_pos (hd _)]
    exact mul_le_mul_of_nonneg_left (hb _) (hd _).le
  have he (x) : Tendsto (fun n => w n x / d n) atTop (𝓝 (g x)) :=
    tendsto_const_nhds.congr' (.of_forall fun n => (mul_div_cancel_left₀ (g x) (hd n).ne').symm)
  have h₁ := h.first_limit_set (hs.trans hst) A hd hl hw hb' he
  have h₂ := (h.shrink hst).first_limit_set hs A hd hl (fun n => (hw n).sol ha (t-s))
    (fun n => (hw n).estimate ha (hb' n) (t-s)) (hg.response ha hd hl (sub_nonneg.mpr hst))
  apply tendsto_nhds_unique _ h₂
  apply h₁.congr'
  exact .of_forall fun n => by dsimp only; rw [h.laplace_set ha (hw n) hs hst hA]

lemma Solution.eval_integrable (h : Solution N μ X u) (ht : 0 ≤ t) (hg : Data g) :
    Integrable (fun ω => eval (X t ω) g) P :=
  (h.segment t).eval_integrable ht hg

theorem Solution.mean_set (h : Solution N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hg : Data g) (hs : 0 ≤ s) (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    (∫ ω in A, eval (X t ω) g ∂P) =
      ∫ ω in A, eval (X s ω) (Heat.P (t-s) g) ∂P :=
  (h.segment t).mean_set ha hg hs hst hA

theorem Solution.conditional_mean (h : Solution N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hg : Data g) (hs : 0 ≤ s) (hst : s ≤ t) :
    P[(fun ω => eval (X t ω) g) | ℱ s] =ᵐ[P]
      (fun ω => eval (X s ω) (Heat.P (t-s) g)) := by
  have hd := hg.propagate (t-s)
  have hm := (eval_meas_nn hd.meas hd.nn).comp (h.adapted s hs)
  exact (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le _)
    (h.eval_integrable (hs.trans hst) hg)
    (fun _ _ _ => (h.eval_integrable hs hd).integrableOn)
    (fun _ hA _ => (h.mean_set ha hg hs hst hA).symm) hm.aestronglyMeasurable).symm

end StableHeat.SPDE
