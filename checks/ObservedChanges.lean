import checks.TerminalChanges

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE
variable {a b c d l s t r T L ε δ h x y z C D R : ℝ} {f g : ℝ → ℝ} {μ : State}
open Shooting
variable {j k : ℝ → ℝ} {m : ℝ} {U V : SpaceTime}

lemma ordered_obs (μ : SPDE.State) (x) (hf : Data f) (hg : Data g) (h : ∀ y, f y ≤ g y) :
    obs μ x f ≤ obs μ x g :=
  integral_mono (center_data hf x).integrable (center_data hg x).integrable (fun _ => h _)

lemma Model.obs_Y_change (M : Model a) (he : 0 < ε) (hh : ε ≤ h)
    (hf : Data f) (J : Local a R L h g) (ht : 1 ≤ T) (μ x) :
    obs μ x (fun z => Y a (pulse a ε) (fun y => f y+g y) T z - Y a (pulse a ε) f T z) ∈
      Icc 0 (M.responseC R * mass μ * L * (h/T)^ρ a (Lambda a)) := by
  have ht' := zero_lt_one.trans_le ht
  have H : Input a (pulse a ε) f := ⟨M.ha,(pulse_pos a he).le,hf⟩
  have hn := fun z => sub_nonneg.mpr (H.add_bounds J.hg ht' z).1
  have hh' := J.hh
  have hL := J.hL
  have hc := M.response_pos J.hR
  refine ⟨eval_nn μ (fun _ => hn _),(le_abs_self _).trans
    ((obs_bound μ x (C := M.responseC R*L*h^ρ a (Lambda a)*amp (Lambda a) T)
      (fun y => by rw [abs_of_nonneg (hn y)]; exact M.response he hh le_rfl hf J ht' y)).trans ?_)⟩
  have hb : amp (Lambda a) T ≤ T^(-ρ a (Lambda a)) := by
    apply rpow_le_rpow_of_exponent_le ht
    unfold ρ; linarith [one_lt_p M.ha]
  have hm := mass_nn μ
  rw [div_rpow hh'.le ht'.le,div_eq_mul_inv,← rpow_neg ht'.le]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb
    (by positivity : 0 ≤ M.responseC R*L*h^ρ a (Lambda a))) hm).trans_eq (by ring)

lemma Model.obs_B_change (M : Model a) (he : ε ∈ Ioc (0:ℝ) 1) (hh : ε ≤ h)
    (hf : Data f) (J : Local a R L h g) (ht : h ≤ T) (μ x) :
    exp (-((a+M.lateFee R)*L^(a-1))) * obs μ x (B a (pulse a ε) f T) ≤
      obs μ x (B a (pulse a ε) (fun y => f y+g y) T) := by
  rw [exp_neg,inv_mul_le_iff₀ (exp_pos _),← obs_scale]
  exact ordered_obs μ x (terminal_data M.ha he.1 (J.hh.trans_le ht) hf)
    ((terminal_data M.ha he.1 (J.hh.trans_le ht) (hf.add J.hg)).scale (exp_pos _).le)
    (M.B_whole he hf J hh ht)

end StableHeat.Mix

#print axioms StableHeat.Mix.Model.obs_Y_change
#print axioms StableHeat.Mix.Model.obs_B_change

