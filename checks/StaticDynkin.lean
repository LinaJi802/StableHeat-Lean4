import checks.StaticFields

noncomputable section
namespace StableHeat.Physical
open Set Real Filter Topology MeasureTheory SPDE Heat Bands Jump
open scoped ENNReal NNReal
variable (q : Tune) {a τ T s t h ε : ℝ} {f g : ℝ → ℝ}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N₀ : Poisson.Noise a P ℱ} {X Y : Path Ω}
  {u v : Density Ω} {μ : State}

open SPDE.Dynkin
variable {b d x : ℝ}

lemma fixed_increment (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hs : 0 ≤ s) (ht : s ≤ t)
    (hf : Smooth f) (hg : Smooth g) (hn : ∀ y, 0 ≤ f y) (hm : ∀ y, 0 ≤ g y) :
    Dynkin.Identity P X Y u v a s t (fun _ => f) (fun _ => g)
      (fun _ => halfLap f) (fun _ => halfLap g) := by
  obtain ⟨B,h₁,h₂⟩ := smooth_caps hf hn
  obtain ⟨C,h₃,h₄⟩ := smooth_caps hg hm
  have hk := le_max_left B C
  have hj := le_max_right B C
  exact ⟨full_int (hx.segment t) (hy.segment t) (zero_lt_one.trans ha.1)
      (h₁.mono hk) (h₃.mono hj) (h₂.mono hk) (h₄.mono hj) hs,
    (Dynkin.fixed (hx.segment t) (hy.segment t) ha hf hg hn hm hs ht).symm⟩

def still (P : Measure Ω) (a s t : ℝ) (f : ℝ → ℝ) (X Y : Path Ω) (u v : Density Ω) :=
  Ito.sample P a s t (focus false f) (focus true f)
    (focus false (halfLap f)) (focus true (halfLap f)) X Y u v

theorem fixed_calculus (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hs : 0 ≤ s) (ht : s ≤ t)
    (hf : Smooth f) (hn : ∀ y, 0 ≤ f y) {F : Jet.Test Bool} (hF : Jet.Generated F) :
    (still P a s t f X Y u v).Law F := by
  refine Ito.calculus (hx.segment t) (hy.segment t) ha (focus_family hf hn false)
    (focus_family hf hn true) hs (hs.trans ht) (fun l hl => ?_) hF
  rw [focus_sum,focus_sum,focus_sum,focus_sum,← scale_halfLap hf,← scale_halfLap hf]
  exact fixed_increment hx hy ha hs ht (scale_smooth hf _) (scale_smooth hf _)
    (fun y => mul_nonneg (hl _) (hn y)) (fun y => mul_nonneg (hl _) (hn y))

end StableHeat.Physical

#print axioms StableHeat.Physical.fixed_increment
#print axioms StableHeat.Physical.fixed_calculus

