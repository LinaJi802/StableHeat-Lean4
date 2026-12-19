import checks.EscapingHeat

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE
variable {a b c d l s t r T L ε δ h x y z C D R : ℝ} {f g : ℝ → ℝ} {μ : State}
variable {U V : SpaceTime} {ι : Type*} {L' : Filter ι} {X Y τ : ι → ℝ}

lemma W_escape (ha : a ∈ Ioo (1:ℝ) 2) (hx : Tendsto (fun i => |X i|) L' atTop) :
    Tendsto (fun i => StableHeat.W a (X i)) L' (𝓝 0) := by
  obtain ⟨B,_,hb⟩ := (spectral.1 a ha).upper_bound (1/3) (by norm_num) (by norm_num)
  have hu := (tendsto_pow_atTop (n := 2) (by norm_num)).comp hx
  have hv : Tendsto (fun i => B*exp (-(1/3)*(X i)^2)) L' (𝓝 0) := by
    have hh := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      ((tendsto_const_nhds (x := (1:ℝ)/3)).pos_mul_atTop (by norm_num) hu))
    simpa only [Function.comp_def,sq_abs,neg_mul,mul_zero] using! hh.const_mul B
  have he : Tendsto (fun i => StableHeat.F a (X i)) L' (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv
      (fun i => ((spectral.1 a ha).positive _).le) (fun i => hb _)
  have hp := sub_pos.mpr ha.1
  simpa only [StableHeat.W,zero_rpow hp.ne',mul_zero] using!
    (he.rpow_const (.inr hp.le)).const_mul a

lemma Wg_escape [L'.IsCountablyGenerated] (ha : a ∈ Ioo (1:ℝ) 2)
    (he : 0 < ε) (hg : Data g) (hc : AtInfinity g)
    (hx : Tendsto (fun i => |X i|) L' atTop) (hτ : Tendsto τ L' (𝓝 t)) (ht : 0 < t) :
    Tendsto (fun i => Wg a ε g (τ i) (X i)) L' (𝓝 0) := by
  have H : Input a (pulse a ε) g := ⟨ha,(pulse_pos _ he).le,hg⟩
  have hh := H.Y_escape hc (space_scale hx hτ.sqrt (sqrt_pos_of_pos ht)) hτ ht
  have hp := sub_pos.mpr ha.1
  simpa only [Wg,rateAt,zero_rpow hp.ne',mul_zero] using!
    hτ.mul ((hh.rpow_const (.inr hp.le)).const_mul a)

end StableHeat.Mix

#print axioms StableHeat.Mix.W_escape
#print axioms StableHeat.Mix.Wg_escape

