import StableHeat.Transform.Dirac
import StableHeat.Density.Laplace

/-! Joint Laplace transform at a density point. -/
noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal
open SPDE Poisson
variable {a b c d l s t r T L ε δ h x y z C D R : ℝ} {f g : ℝ → ℝ} {μ : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X : Path Ω} {u : Density Ω}


def center (x : ℝ) (f : ℝ → ℝ) (y : ℝ) := f (y-x)
def obs (μ : State) (x : ℝ) (f : ℝ → ℝ) := eval μ (center x f)
def Z (μ : State) (x : ℝ) (f : ℝ → ℝ) := exp (-obs μ x f)

lemma center_data (hf : Data f) (x) : Data (center x f) := by
  simpa only [center,neg_add_eq_sub] using! hf.translation (-x)
lemma obs_nn (μ : State) (x) (hf : Data f) : 0 ≤ obs μ x f := eval_nn _ (center_data hf x).nn
lemma obs_bound (μ : State) (x) (hb : ∀ y, |f y| ≤ C) : |obs μ x f| ≤ C * mass μ :=
  bound_eval _ (fun _ => hb _)
lemma obs_sub (μ : State) (x) (hf : Data f) (hg : Data g) :
    obs μ x (fun y => f y - g y) = obs μ x f - obs μ x g :=
  integral_sub (center_data hf x).integrable (center_data hg x).integrable
lemma obs_scale (μ : State) (x C f) : obs μ x (fun y => C * f y) = C*obs μ x f :=
  eval_scale _ _ _
lemma Z_bd (μ : State) (x) (hf : Data f) : Z μ x f ∈ Ioc (0:ℝ) 1 :=
  ⟨exp_pos _,exp_le_one_iff.mpr (neg_nonpos.mpr (obs_nn μ x hf))⟩
lemma Z_add (μ : State) (x) (hf : Data f) (hg : Data g) :
    Z μ x (fun y => f y+g y) = Z μ x f * Z μ x g := by
  have he : obs μ x (fun y => f y+g y) = obs μ x f + obs μ x g :=
    eval_add μ (center_data hf x).toBB (center_data hg x).toBB
  rw [Z,he,neg_add,exp_add]; rfl
@[simp] lemma Z_zero (μ : State) (x) : Z μ x zero = 1 := by simp [Z,obs,center,zero,eval]

lemma obs_heat (μ : State) (x) (hf : Data f) (hc : Continuous f) :
    Tendsto (fun n => obs μ x (Heat.P (mesh n) f)) atTop (𝓝 (obs μ x f)) := by
  obtain ⟨B,hB⟩ := hf.bound
  apply eval_limit μ (B := B) (fun n => (center_data (hf.propagate _) x).meas)
    (fun n y => P_bound hB _ _)
  intro y
  simpa only [center,P_zero] using!
    (P_time hf.toBB hc (y-x)).continuousAt.tendsto.comp
      (mesh_limit.mono_right nhdsWithin_le_nhds)

lemma lap_initial (H : Input a L f) (hc : Continuous f) (ht : 0 < t) (μ : State) (x) :
    Tendsto (fun n => transform (functionV a (center x (input L f (mesh n))) t) μ)
      atTop (𝓝 (Z μ x (Y a L f t))) := by
  obtain ⟨B,hB⟩ := H.limit_bound ht
  apply Real.continuous_exp.continuousAt.tendsto.comp
  apply Tendsto.neg
  have hh (n : ℕ) := center_data (H.data (mesh_pos n)) x
  refine eval_limit μ (fun n => ((hh n).sol H.ha t).meas) (B := B) ?_ ?_
  · intro n y
    rw [abs_of_nonneg (((hh n).sol H.ha t).nn _)]
    apply ((hh n).le H.ha t y).trans
    have he := H.raw.advance (mesh_pos n) (le_add_of_nonneg_left ht.le) (y-x)
    rw [add_sub_cancel_right] at he
    have he' := P_translate (input L f (mesh n)) (-x) t y
    simp only [neg_add_eq_sub] at he'
    unfold center
    rw [he',he]
    exact hB _ (le_add_of_nonneg_right (mesh_pos n).le) _
  · intro y
    have hn (n) := (H.data (mesh_pos n)).translate H.ha (-x) t y
    simp only [neg_add_eq_sub] at hn
    apply ((H.dirac_limit hc ht (y-x)).comp mesh_limit).congr'
    exact .of_forall fun n => (hn n).symm

lemma lap_joint (S : Solution N μ X u) (hd : DensityPoint P X u t x)
    (H : Input a L f) (hc : Continuous f) :
    (∫ ω, exp (-(L*u t ω x)) * Z (X t ω) x f ∂P) = Z μ x (Y a L f t) := by
  let g := fun n => center x (input L f (mesh n))
  have hg n : Data (g n) := center_data (H.data (mesh_pos n)) _
  have hv : Tendsto (fun n => ∫ ω, transform (g n) (X t ω) ∂P) atTop
      (𝓝 (∫ ω, exp (-(L*u t ω x))*Z (X t ω) x f ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (S.transform_integrable hd.1.le (hg n).meas (hg n).nn).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun _ => transform_bound (hg _).nn _) ?_
    filter_upwards [hd.2] with ω hω
    have he (n) : transform (g n) (X t ω) =
        exp (-(L*M (mesh n) x (X t ω) + obs (X t ω) x (Heat.P (mesh n) f))) := by
      rw [transform,← show eval (X t ω) (fun y => L*heatTest (mesh n) x y) =
          L*M (mesh n) x (X t ω) from eval_scale _ _ _,obs,
        ← eval_add _ ((heatTest_data (mesh_pos n) x).scale H.hL).toBB
          (center_data (H.hf.propagate _) x).toBB]
      rfl
    rw [Z,← exp_add,← neg_add]
    simp only [he]
    exact Real.continuous_exp.continuousAt.tendsto.comp
      ((hω.const_mul L).add (obs_heat _ x H.hf hc)).neg
  exact tendsto_nhds_unique (hv.congr' (.of_forall fun n => S.laplace H.ha (hg n) hd.1.le))
    (lap_initial H hc hd.1 μ x)

end StableHeat.Mix
