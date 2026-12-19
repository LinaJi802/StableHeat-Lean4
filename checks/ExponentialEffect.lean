import checks.DampedRatio

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D ε δ : ℝ} {f g : ℝ → ℝ} {u v F G : SpaceTime}
open SPDE Poisson
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {μ : State} {X : Path Ω} {w : Density Ω}
variable {h b c R : ℝ} {I : Window h l}

lemma damping_bounds (ha : a ∈ Ioo (1:ℝ) 2) (he : 0 < ε) (ht : 0 < T)
    (hf : Data f) (μ x) : damping μ a ε T x f ∈ Ioc (0:ℝ) 1 := by
  have H : Input a (pulse a ε) f := ⟨ha,(pulse_pos _ he).le,hf⟩
  refine ⟨exp_pos _,exp_le_one_iff.mpr (neg_nonpos.mpr (eval_nn _ (fun y => ?_)))⟩
  rw [center,Y_zero]
  exact sub_nonneg.mpr (H.dominates ht _)

lemma damping_step (ha : a ∈ Ioo (1:ℝ) 2) (he : 0 < ε) (ht : 0 < T)
    (hf : Data f) (hg : Data g) (μ x) :
    damping μ a ε T x (fun y => f y+g y) =
      exp (-obs μ x (fun z => Y a (pulse a ε) (fun y => g y+f y) T z -
        Y a (pulse a ε) g T z)) * damping μ a ε T x g := by
  have hh (k) (hk : Data k) : Data (Y a (pulse a ε) k T) :=
    Input.evolved ⟨ha,(pulse_pos _ he).le,hk⟩ ht
  unfold damping
  rw [show (fun y => f y+g y) = fun y => g y+f y by ext; ring,
    obs_sub μ x (hh _ (hg.add hf)) (hh _ data_zero),
    obs_sub μ x (hh _ (hg.add hf)) (hh _ hg),obs_sub μ x (hh _ hg) (hh _ data_zero),← exp_add]
  congr 1
  ring

lemma Model.damping_effect (M : Model a) (he : 0 < ε) (hh : ε ≤ h)
    (J : Local a R L h f) (hg : Data g) (ht : 1 ≤ T) (μ x) :
    |damping μ a ε T x (fun y => f y+g y) - damping μ a ε T x g| ≤
      M.responseC R * mass μ * L * (h/T)^ρ a (Lambda a) := by
  have ht' := zero_lt_one.trans_le ht
  have hv := M.obs_Y_change he hh hg J ht μ x
  have hu := small_exp hv.1
  have hn := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hv.1))
  have hd := damping_bounds M.ha he ht' hg μ x
  rw [abs_sub_comm,damping_step M.ha he ht' J.hg hg,← one_sub_mul,abs_mul,
    abs_of_nonneg hn,abs_of_nonneg hd.1.le]
  exact (mul_le_of_le_one_right hn hd.2).trans (hu.2.trans hv.2)

end StableHeat.Mix

#print axioms StableHeat.Mix.damping_bounds
#print axioms StableHeat.Mix.damping_step
#print axioms StableHeat.Mix.Model.damping_effect

