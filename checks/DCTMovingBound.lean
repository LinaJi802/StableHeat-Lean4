import checks.VaryingPath

noncomputable section
namespace StableHeat.Joint
open Real Set MeasureTheory Filter Topology
open SPDE hiding delta delta_nn
open Heat Cloud Loeb Function
open scoped ENNReal NNReal
variable {a s t r T x : ℝ} {μ ν : State} {D : ℕ → ℝ} {U V : ℕ → State}

/-- A moving integrable envelope. The excess over twice its limit has vanishing integral. -/
lemma vanish_under_moving_bound {E : Type*} [MeasurableSpace E] {m : Measure E}
    {F G : ℕ → E → ℝ} {g : E → ℝ}
    (hf : ∀ n, Integrable (F n) m) (hg : ∀ n, Integrable (G n) m) (hi : Integrable g m)
    (hn : ∀ n x, 0 ≤ F n x) (hp : ∀ x, 0 ≤ g x)
    (hb : ∀ n, ∀ᵐ x ∂m, F n x ≤ G n x + g x)
    (hu : ∀ᵐ x ∂m, Tendsto (fun n => F n x) atTop (𝓝 0))
    (hv : Tendsto (fun n => Loeb.delta m (G n) g) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, F n x ∂m) atTop (𝓝 0) := by
  let H := fun n x => min (F n x) (2 * g x)
  have hH n : Integrable (H n) m := (hf n).inf (hi.const_mul 2)
  have ht : Tendsto (fun n => ∫ x, H n x ∂m) atTop (𝓝 (∫ _ : E, (0:ℝ) ∂m)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n => (hH n).1)
      (hi.const_mul 2) (fun n => ae_of_all _ fun x => ?_) ?_
    · rw [norm_eq_abs,abs_of_nonneg (le_min (hn n x) (mul_nonneg zero_le_two (hp x)))]
      exact min_le_right _ _
    filter_upwards [hu] with x hx
    have hl := hx.min (tendsto_const_nhds (x := 2*g x))
    rwa [min_eq_left (mul_nonneg zero_le_two (hp x))] at hl
  rw [integral_zero] at ht
  have hw := ht.add hv
  rw [zero_add] at hw
  refine squeeze_zero (fun _ => integral_nonneg (hn _)) (fun n => ?_) hw
  unfold Loeb.delta
  have ha : Integrable (fun x => |G n x - g x|) m := ((hg n).sub hi).abs
  rw [← integral_add (hH n) ha]
  refine integral_mono_ae (hf n) ((hH n).add ((hg n).sub hi).abs) ?_
  filter_upwards [hb n] with x hx
  dsimp only [H,Pi.add_apply,Pi.sub_apply]
  grind

end StableHeat.Joint

#print axioms StableHeat.Joint.vanish_under_moving_bound

