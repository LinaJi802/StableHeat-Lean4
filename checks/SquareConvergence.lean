import checks.SquareFatou

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}

variable {Ω : Type*} [m : MeasurableSpace Ω] {Q : Measure Ω}
  {U V W : Ω → ℝ} {L : ℕ → Ω → ℝ} {E : ℕ → ℝ}

lemma sq_stable (hi : ∀ n, Integrable (fun w => (L n w)^2) Q)
    (hd : ∀ n k, Integrable (fun w => (L n w - L k w)^2) Q)
    (h : ∀ᵐ w ∂Q, Tendsto (fun n => L n w) atTop (𝓝 (W w)))
    (he : Tendsto (fun n => ∫ w, (L n w)^2 ∂Q) atTop (𝓝 B))
    (hc : ∀ n, Tendsto (fun k => ∫ w, (L n w - L k w)^2 ∂Q) atTop (𝓝 (E n)))
    (hl : Tendsto E atTop (𝓝 0)) :
    Integrable (fun w => (W w)^2) Q ∧ (∫ w, (W w)^2 ∂Q) = B := by
  have hu := sq_fatou hi h he
  have hv (n : ℕ) : Budget Q (fun w => (L n w - W w)^2) (E n) :=
    sq_fatou (L := fun k w => L n w - L k w) (hd n)
      (h.mono fun _ hw => tendsto_const_nhds.sub hw) (hc n)
  have hx (s : ℝ) (hs : 0 < s) : (1-s)*B ≤ ∫ w, (W w)^2 ∂Q := by
    have hj := le_of_tendsto_of_tendsto (he.const_mul (1-s))
      ((hl.const_mul (1/s)).const_add (∫ w, (W w)^2 ∂Q)) (by
      filter_upwards with n
      have hk := integral_mono ((hi n).const_mul (1-s))
        (hu.int.add ((hv n).int.const_mul (1/s))) (fun w => lower_sq_bound hs _ _)
      simp only [Pi.add_apply,integral_add hu.int ((hv n).int.const_mul (1/s)),
        integral_const_mul] at hk
      exact hk.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hv n).le (by positivity))))
    simpa using hj
  refine ⟨hu.int,le_antisymm hu.le ?_⟩
  have h0 : Tendsto (fun s : ℝ => (1-s)*B) (𝓝[>] 0) (𝓝 B) := by
    have h₀ : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub h₀).mul_const B
  exact le_of_tendsto h0 (by filter_upwards [self_mem_nhdsWithin] with s hs; exact hx s hs)

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.sq_stable

