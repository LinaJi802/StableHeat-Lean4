import checks.LogExpansion

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {ρ : Ω × Mark → ℝ≥0∞}
  {G H : Ω × Mark → ℝ} {W W' : Ω → ℝ} {A : Set Ω}
variable {X Y L : Track Ω} {F F' : Edges Ω} {D J J' : Fee Ω} {c d : ℝ}
variable {X₀ Y₀ L₀ : Track Ω} {I K : Fee Ω}

variable {E : Fee Ω} {δ : ℝ} {w₀ : Ω} {p : Mark} {σ τ : Ω → ℝ}


open Joint

variable {U V : ℕ → Ω → ℝ} {x y : ℝ}

lemma lower_sq_limit (hu : ∀ n, Integrable (fun w => (U n w)^2) Q)
    (hv : ∀ n, Integrable (fun w => (V n w)^2) Q)
    (hd : ∀ n, Integrable (fun w => (U n w - V n w)^2) Q)
    (hx : Tendsto (fun n => ∫ w, (U n w)^2 ∂Q) atTop (𝓝 x))
    (hy : Tendsto (fun n => ∫ w, (V n w)^2 ∂Q) atTop (𝓝 y))
    (he : Tendsto (fun n => ∫ w, (U n w - V n w)^2 ∂Q) atTop (𝓝 0)) :
    x ≤ y := by
  have h₀ : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h : Tendsto (fun s : ℝ => (1-s)*x) (𝓝[>] 0) (𝓝 x) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub h₀).mul_const x
  apply le_of_tendsto h
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hp : 0 < s := hs
  have ht := le_of_tendsto_of_tendsto (hx.const_mul (1-s))
    (hy.add (he.const_mul (1/s))) (by
      filter_upwards with n
      have hi := integral_mono ((hu n).const_mul (1-s))
        ((hv n).add ((hd n).const_mul (1/s))) (fun w => lower_sq_bound hp _ _)
      simp only [Pi.add_apply,integral_add (hv n) ((hd n).const_mul (1/s)),
        integral_const_mul] at hi
      exact hi)
  simpa using ht

lemma square_equality (hu : ∀ n, Integrable (fun w => (U n w)^2) Q)
    (hv : ∀ n, Integrable (fun w => (V n w)^2) Q)
    (hd : ∀ n, Integrable (fun w => (U n w - V n w)^2) Q)
    (hx : Tendsto (fun n => ∫ w, (U n w)^2 ∂Q) atTop (𝓝 x))
    (hy : Tendsto (fun n => ∫ w, (V n w)^2 ∂Q) atTop (𝓝 y))
    (he : Tendsto (fun n => ∫ w, (U n w - V n w)^2 ∂Q) atTop (𝓝 0)) :
    x = y := by
  have hr (n) : (fun w => (V n w - U n w)^2) = (fun w => (U n w - V n w)^2) := by
    funext w
    exact sub_sq_comm _ _
  exact le_antisymm (lower_sq_limit hu hv hd hx hy he)
    (lower_sq_limit hv hu (fun n => by rw [hr]; exact hd n) hy hx (by simp_rw [hr]; exact he))

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.lower_sq_limit
#print axioms StableHeat.Growth.Sampling.Quadratic.square_equality

