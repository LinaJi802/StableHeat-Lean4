import checks.LinearEdges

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

variable {f : ℝ → ℝ → ℝ}

def lift₂ (f : ℝ → ℝ → ℝ) (X Y : Track Ω) (t : ℝ) (w : Ω) := f (X t w) (Y t w)

def shift₂ (f : ℝ → ℝ → ℝ) (X₀ Y₀ : Track Ω) (J K : Fee Ω) (q : Ω × Mark) :=
  f (pastValue X₀ q + J q) (pastValue Y₀ q + K q) - f (pastValue X₀ q) (pastValue Y₀ q)

lemma Trace.pair (hx : Trace Q ℱ T X X₀) (hy : Trace Q ℱ T Y Y₀)
    (hf : Continuous (Function.uncurry f)) :
    Trace Q ℱ T (lift₂ f X Y) (lift₂ f X₀ Y₀) := by
  refine ⟨?_,fun r hr => ?_,?_,?_,?_⟩
  · obtain ⟨B,hB⟩ := hx.bound
    obtain ⟨C,hC⟩ := hy.bound
    obtain ⟨M,hM⟩ := ((isCompact_Icc (a := -B) (b := B)).prod
      (isCompact_Icc (a := -C) (b := C))).exists_bound_of_continuousOn hf.continuousOn
    refine ⟨M,?_⟩
    filter_upwards [hB,hC] with w h₁ h₂ t ht
    exact (Real.norm_eq_abs _).symm.trans_le (hM (X t w,Y t w)
      ⟨abs_le.mp (h₁ t ht),abs_le.mp (h₂ t ht)⟩)
  · have h₁ := hx.read r hr
    have h₂ := hy.read r hr
    let _ := ℱ r
    exact hf.measurable.comp (h₁.prodMk h₂)
  · let _ := pred ℱ
    exact hf.measurable.comp (Measurable.prodMk hx.past hy.past)
  · filter_upwards [hx.right,hy.right] with w h₁ h₂ r hr
    exact (hf.tendsto _).comp ((h₁ r hr).prodMk_nhds (h₂ r hr))
  · filter_upwards [hx.left,hy.left] with w h₁ h₂ r hr
    exact (hf.tendsto _).comp ((h₁ r hr).prodMk_nhds (h₂ r hr))

lemma Changes.pair (hx : Changes Q N T X X₀ J) (hy : Changes Q N T Y Y₀ K)
    (hx' : Earlier ℱ X₀) (hy' : Earlier ℱ Y₀) (hf : Measurable (Function.uncurry f)) :
    Changes Q N T (lift₂ f X Y) (lift₂ f X₀ Y₀) (shift₂ f X₀ Y₀ J K) := by
  refine ⟨((hx'.mark.add hx.mark).pair (hy'.mark.add hy.mark) hf).sub
    (hx'.mark.pair hy'.mark hf),?_⟩
  filter_upwards [hx.jumps,hy.jumps] with w h₁ h₂ p hp hn
  simp only [shift₂,lift₂,pastValue,← h₁ p hp hn,← h₂ p hp hn,add_sub_cancel]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.Trace.pair
#print axioms StableHeat.Growth.Sampling.Quadratic.Changes.pair

