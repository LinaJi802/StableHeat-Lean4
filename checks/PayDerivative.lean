import checks.OffsetDomination

noncomputable section
namespace StableHeat.Physical
open Set Real Filter Topology MeasureTheory SPDE Heat Bands Jump
open scoped ENNReal NNReal
variable (q : Tune) {a τ T s t h ε : ℝ} {f g : ℝ → ℝ}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N₀ : Poisson.Noise a P ℱ} {X Y : Path Ω}
  {u v : Density Ω} {μ : State}

open Manuscript.Details
variable {b d x : ℝ}

lemma pay_diff (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (hs : 0 ≤ s) (hh : 0 < h) (ht : h < t) (he : 0 ≤ ε) (x : ℝ) :
    Integrable (fun w => deriv (fun r => offset q ε X Y s r x w) t) P ∧
    HasDerivAt (fun r => pay q ε P X Y s r x)
      (∫ w, deriv (fun r => offset q ε X Y s r x w) t ∂P) t ∧
    DCap (fun r => pay q ε P X Y s r x) t (2*speed h*(2*mass μ)) := by
  let F (r : ℝ) := offset q ε X Y s r x
  have hm (r) : Measurable (F r) :=
    moffset q hx hy hs ε measurable_const measurable_const measurable_id'
  have hi : Integrable (F t) P :=
    (offset_cost q hx hy hs hh ht.le he x).int.mono'
      (hm t).aestronglyMeasurable (ae_of_all _ fun _ => le_rfl)
  have hd := (mass_pair hx hy hs).scale (mul_nonneg zero_le_two (speed_pos hh).le)
  obtain ⟨h₁,h₂,h₃⟩ := integrate_derivative (F := F) (Ioi_mem_nhds ht)
    (fun r _ => (hm r).aestronglyMeasurable) hi hd.int
    (ae_of_all _ (fun w r hr => offset_slope q X Y s hh hr he x w))
  exact ⟨h₁,h₂,h₃.mono hd.le⟩

lemma pay_abs (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (hs : 0 ≤ s) (hh : 0 < h) (ht : h ≤ t) (he : 0 ≤ ε) (x) :
    |pay q ε P X Y s t x| ≤ Form.Z/√h*(2*mass μ) :=
  (abs_integral_le_integral_abs).trans (offset_cost q hx hy hs hh ht he x).le

end StableHeat.Physical

#print axioms StableHeat.Physical.pay_diff
#print axioms StableHeat.Physical.pay_abs

