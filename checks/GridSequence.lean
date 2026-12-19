import checks.ExponentialRule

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


variable {V V₀ : ℕ → Track Ω} {ζ : ℕ → Ω → ℝ} {fees : ℕ → Fee Ω}

/-- Versions are chosen by countable limits. These equalities apply on one
full-measure event for all times, including the terminal time. -/
def along (V : ℕ → Track Ω) (s : ℝ) (w : Ω) := liminf (fun n => V n s w) atTop

def agrees (T : ℝ) (X Y : Track Ω) (w : Ω) :=
  ∀ r ∈ Icc (0:ℝ) T, X r w = Y r w

omit m in
lemma agrees.prior (he : agrees T X Y w₀)
    (hx : Tendsto (fun t => X t w₀) (𝓝[<] r) (𝓝 u))
    (hy : Tendsto (fun t => Y t w₀) (𝓝[<] r) (𝓝 v)) (hr : r ∈ Ioc (0:ℝ) T) : u = v := by
  apply tendsto_nhds_unique (hx.congr' _) hy
  filter_upwards [(past_filter hr) self_mem_nhdsWithin] with t ht
  exact he _ ht

lemma along_eq (h : ∀ᵐ w ∂Q, ∀ᶠ n in atTop, agrees T (V n) X w) :
    ∀ᵐ w ∂Q, agrees T (along V) X w := by
  filter_upwards [h] with w hw r hr
  apply Tendsto.liminf_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [hw] with n hn
  exact (hn r hr).symm

lemma along_left (h : ∀ᵐ w ∂Q, ∀ᶠ n in atTop, agrees T (V n) X w)
    (hv : ∀ n, Trace Q ℱ T (V n) (V₀ n)) :
    ∀ᵐ w ∂Q, ∀ᶠ n in atTop, ∀ r ∈ Ioc (0:ℝ) T, V₀ n r w = along V₀ r w := by
  filter_upwards [h,ae_all_iff.mpr fun n => (hv n).left] with w hw hl
  filter_upwards [hw] with n hn r hr
  symm
  apply Tendsto.liminf_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [hw] with k hk
  have he : agrees T (V n) (V k) w := fun t ht => (hn t ht).trans (hk t ht).symm
  exact he.prior (hl _ _ hr) (hl _ _ hr) hr

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.agrees.prior
#print axioms StableHeat.Growth.Sampling.Quadratic.along_eq
#print axioms StableHeat.Growth.Sampling.Quadratic.along_left

