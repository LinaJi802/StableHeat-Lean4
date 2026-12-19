import checks.JumpConvergence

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

variable {U V : Ω → ℝ} {Lₙ : ℕ → Ω → ℝ} {Jₙ : ℕ → Fee Ω} {Λ : Measure (Ω × Mark)}

theorem PairNorm.limit (h : JumpLimit Λ ρ Jₙ J)
    (hw : ∀ᵐ w ∂Q, Tendsto (fun n => Lₙ n w) atTop (𝓝 (W w)))
    (hi : Integrable (bracket ρ I) Λ)
    (hs : ∀ n, Integrable (bracket ρ (Jₙ n)) Λ)
    (hp : ∀ n, PairNorm Q Λ ρ (Lₙ n) (Jₙ n) U I)
    (hq : ∀ n k, PairNorm Q Λ ρ (Lₙ n) (Jₙ n) (Lₙ k) (Jₙ k)) :
    PairNorm Q Λ ρ W J U I := by
  let Z := fun n w => Lₙ n w - U w
  let E := fun n => ∫ q, bracket ρ (Jₙ n - J) q ∂Λ
  have hv (n) := h.distance (hs n) (fun k => (hq k n).energy)
  have hh (n) : Integrable (bracket ρ (Jₙ n - J)) Λ := by
    rw [bracket_comm]
    exact (hv n).1
  have he : Tendsto E atTop (𝓝 0) := by
    simpa only [sub_self,show bracket ρ 0 = 0 from funext fun q => by simp [bracket,impulse],
      Pi.zero_apply,integral_zero] using (h.distance h.energy hh).2
  have hd (n k) : (fun w => (Z n w - Z k w)^2) =
      (fun w => (Lₙ k w - Lₙ n w)^2) := by
    funext w
    dsimp only [Z]
    ring
  have hc (n) : Tendsto (fun k => ∫ w, (Z n w - Z k w)^2 ∂Q) atTop (𝓝 (E n)) := by
    unfold E
    rw [bracket_comm]
    apply (hv n).2.congr'
    filter_upwards with k
    rw [hd,(hq k n).norm]
  obtain ⟨hi',hv'⟩ := h.distance hi (fun n => (hp n).energy)
  have hg := sq_stable (L := Z) (W := fun w => W w - U w) (fun n => (hp n).int)
    (fun n k => by rw [hd]; exact (hq k n).int)
    (hw.mono fun w h => h.sub tendsto_const_nhds)
    (hv'.congr' (.of_forall (fun n => (hp n).norm.symm))) hc he
  exact ⟨hg.1,hi',hg.2⟩

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.PairNorm.limit

