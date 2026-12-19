import checks.StoppedMassMean

noncomputable section
namespace StableHeat.Cut.ShortDip
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal NNReal
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open Growth.SourceStop (Bounded Endpoint)
open Growth.Sampling.Quadratic (Cutoff)
open ProbabilityTheory Function
variable {a d T t s h r x y z m b c k L C B β δ ε ξ : ℝ} {μ ν : State} {ω : World}
  {J i j n : ℕ} {A : Set World} {f g : ℝ → ℝ}
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P Q : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {X Y : Path Ω} {U V : Density Ω} {D : ℝ → Ω → ℝ} {τ σ : World → ℝ} {E : Set Ω} {ρ : Ω → ℝ}
  {D₀ w₀ : ℕ → ℝ} {μ₀ ν₀ : ℕ → State} {p : Mark}
  {F G : World → Mark → ℝ}
local notation "p₀" => StableHeat.p

def volumeMass (a d : ℝ) (μ ν : State) (τ σ : World → ℝ) (w : World) :=
  ∫ t in Ioc (τ w) (σ w), excess a d μ ν t w

lemma translate_integral (f : ℝ → ℝ) (x) (hr : 0 ≤ r) :
    (∫ t in Ioc x (x+r), f t) = ∫ v in Ioc (0:ℝ) r, f (x+v) := by
  have he := intervalIntegral.integral_comp_add_left (a := 0) (b := r) f x
  rwa [add_zero,intervalIntegral.integral_of_le hr,
    intervalIntegral.integral_of_le (by linarith : x ≤ x+r),eq_comm] at he
variable (H : Couple a d μ ν m)
local notation "Mₜ" => excess a d μ ν
local notation "P₀" => base a
local notation "Q₀" => biased a d μ ν m
include H

lemma mass_window_int (hτ : Bounded (flow a) τ) (hb : ∀ w, τ w+r ≤ 1) :
    Integrable (fun q : ℝ × World => Mₜ (τ q.2+q.1) q.2)
      ((Joint.spanTime r).prod (P₀)) := by
  have ht := ((time_meas hτ).comp (measurable_snd (α := ℝ))).add measurable_fst
  have hm : Measurable (fun q : ℝ × World => Mₜ (τ q.2+q.1) q.2) :=
    (mass_meas.comp (mstate _ _ _ ht measurable_snd)).sub
      (mass_meas.comp (mstate _ _ _ ht measurable_snd))
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (endpoint H).stopped_int
      (delay hτ ht.1.le (fun w => (add_le_add_right ht.2 _).trans (hb w)))
  · refine (integrable_const m).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    refine (shifted_mean H hτ hb t ⟨ht.1.le,ht.2⟩).symm.trans (integral_congr_ae ?_)
    filter_upwards [H.ordered] with w hw
    exact ((Real.norm_eq_abs _).trans
      (abs_of_nonneg (sub_nonneg.mpr (Growth.mass_le (hw _))))).symm

theorem stopped_volume (hτ : Bounded (flow a) τ) (hr : 0 ≤ r)
    (hb : ∀ w, τ w+r ≤ 1) :
    Integrable (volumeMass a d μ ν τ (fun w => τ w+r)) (P₀) ∧
    (∫ w, volumeMass a d μ ν τ (fun v => τ v+r) w ∂P₀) = r*m := by
  have hi := mass_window_int H hτ hb
  have he : volumeMass a d μ ν τ (fun v => τ v+r) =
      fun w => ∫ t in Ioc (0:ℝ) r, Mₜ (τ w+t) w :=
    funext fun w => translate_integral (fun t => Mₜ t w) (τ w) hr
  rw [he]
  refine ⟨hi.integral_prod_right,?_⟩
  rw [← integral_integral_swap hi]
  have hlim : ∀ᵐ t ∂Joint.spanTime r, (∫ w, Mₜ (τ w+t) w ∂P₀) = m := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact shifted_mean H hτ hb t ⟨ht.1.le,ht.2⟩
  rw [integral_congr_ae hlim,Joint.spanTime,setIntegral_const,Real.volume_real_Ioc_of_le hr,
    smul_eq_mul,sub_zero]

end StableHeat.Cut.ShortDip

#print axioms StableHeat.Cut.ShortDip.translate_integral
#print axioms StableHeat.Cut.ShortDip.mass_window_int
#print axioms StableHeat.Cut.ShortDip.stopped_volume

