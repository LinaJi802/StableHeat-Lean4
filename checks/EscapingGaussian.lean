import checks.UniformSupremum

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE
variable {a b c d l s t r T L ε δ h x y z C D R : ℝ} {f g : ℝ → ℝ} {μ : State}
variable {U V : SpaceTime} {ι : Type*} {L' : Filter ι} {X Y τ : ι → ℝ}

def AtInfinity (f : ℝ → ℝ) := Tendsto f (comap (fun x : ℝ => |x|) atTop) (𝓝 0)

lemma gaussian_escape (hx : Tendsto (fun i => |X i|) L' atTop) :
    Tendsto (fun i => exp (-(X i)^2)) L' (𝓝 0) := by
  have hh := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    ((tendsto_pow_atTop (n := 2) (by norm_num)).comp hx))
  simpa only [Function.comp_def,sq_abs] using! hh

lemma space_scale (hx : Tendsto (fun i => |X i|) L' atTop)
    (hy : Tendsto Y L' (𝓝 y)) (hp : 0 < y) :
    Tendsto (fun i => |Y i * X i|) L' atTop := by
  simp only [abs_mul]
  exact hy.abs.pos_mul_atTop (abs_pos.mpr hp.ne') hx

lemma kernel_escape (hx : Tendsto (fun i => |X i|) L' atTop)
    (hτ : Tendsto τ L' (𝓝 t)) (ht : 0 < t) :
    Tendsto (fun i => K (τ i) (X i)) L' (𝓝 0) := by
  have h₁ : Tendsto (fun i => (2*τ i)⁻¹) L' (𝓝 ((2*t)⁻¹)) :=
    (hτ.const_mul 2).inv₀ (by positivity)
  have h₂ := (tendsto_pow_atTop (n := 2) (by norm_num)).comp hx
  have h₃ := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (h₂.atTop_mul_pos (by positivity) h₁))
  have hh := ((tendsto_const_nhds (x := Form.Z)).div hτ.sqrt (sqrt_pos_of_pos ht).ne').mul h₃
  simpa only [K,div_eq_mul_inv,neg_mul,Function.comp_def,sq_abs,mul_zero] using! hh

lemma Local.decays (J : Local a R L h f) : AtInfinity f := by
  have hc : 0 < (√(R*h))⁻¹ := inv_pos.mpr (sqrt_pos_of_pos (mul_pos J.hR' J.hh))
  have ht := gaussian_escape (X := fun x : ℝ => (√(R*h))⁻¹*x)
    (space_scale (L' := comap abs atTop) (X := id) tendsto_comap tendsto_const_nhds hc)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ J.hg.nn J.bound
  simpa only [mul_zero,div_eq_inv_mul] using! ht.const_mul (L*h^(-p a))

end StableHeat.Mix

#print axioms StableHeat.Mix.gaussian_escape
#print axioms StableHeat.Mix.kernel_escape
#print axioms StableHeat.Mix.Local.decays

