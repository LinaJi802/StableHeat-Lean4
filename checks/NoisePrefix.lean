import checks.NoiseVariance

noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d h s t r T L K ε δ k x y C : ℝ} {f g : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u v} {D : ℝ → Ω → ℝ} {m₀ : ℝ} {U : Ω → ℝ}


namespace Dyadic
open Mix (grid grid_pos grid_le grid_anti grid_succ grid_zero grid_ratio)
variable {z V B ξ j₀ : ℝ} {φ ψ : ℝ → ℝ} {F G : Surface} {J i j : ℕ}


local notation "Q₀" => shifted P X Y m₀
variable (W : Share H m₀)
local notation "Bⱼ" => endNoise Y u v a L ξ J
local notation "Zⱼ" => noiseArray Y u v a L ξ J
include W

lemma lower_prefix (hd : δ ∈ Ioc (0:ℝ) 1) (hL : 0 < L) (hl : 2*L^(a-1) ≤ δ) :
    Likely Q₀ (1/50) (fun w => ∀ i ≤ J,
      -(∑ j ∈ Finset.range i, Bⱼ (j+1) w) ≤ δ*i+cushion δ) := by
  let _ := W.prob
  have hz := noise_array W (J := J) (ξ := ξ) hL
  have hr : Fluct Q₀ Zⱼ J 11 decayStep := by
    refine ⟨hz.lp,by norm_num,hz.range,fun i j hij hj => (hz.est i j hij hj).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (by linarith only [hl,hd.2]) (pow_nonneg decay_mem.1.le _)
  have hv := hr.likely (fun _ hi => end_noise_meas W hL hi) hd.1 (by norm_num : (0:ℝ) < 1/50)
  refine hv.mono fun w hw i hi => ?_
  rcases i.eq_zero_or_pos with e|e
  · subst i; simpa using cushion_nn hd.1
  have he := hw i hi 0 e
  simp only [partialSum,Finset.range_zero,Finset.sum_empty,sub_zero] at he
  exact (neg_le_abs _).trans he

lemma screen_expense (hL : 0 < L) (hj : j < J) :
    ∀ᵐ w ∂Q₀, 1 - bg Y a L (epoch J (j+1)) (grid (j+1)) ξ w ≤
      Mix.bill a L ξ j η - Bⱼ (j+1) w + L^(a-1) := by
  let _ := W.prob
  have hh := grid_pos (j+1)
  have ht : 0 ≤ epoch J (j+1) := epoch_nn hj
  have hs := epoch_le J (j+1)
  have hd := screen_signal W (ξ := ξ) hL hh (epoch_mem hj)
  filter_upwards [hd.displacement,screen_start H (T := epoch J (j+1)) (h := grid (j+1))
    (ξ := ξ) (L := L) (a := a) (m₀ := m₀)] with w hw he
  have hc := hw _ ⟨ht,le_rfl⟩
  rw [scaled_rate H.ha hL hh] at hc
  have hb := (mul_le_mul_of_nonneg_left hs
    (show 0 ≤ L^(a-1)/grid (j+1) by positivity)).trans_eq (div_mul_cancel₀ _ hh.ne')
  unfold endNoise
  dsimp only [noisePart,baselinePath]
  rw [screen_terminal,he]
  linarith only [(abs_le.mp (hc.trans hb)).1,start_bill hL j ⟨ht,hs⟩ a ξ η]

end Dyadic

end StableHeat.Growth

#print axioms StableHeat.Growth.Dyadic.lower_prefix
#print axioms StableHeat.Growth.Dyadic.screen_expense

