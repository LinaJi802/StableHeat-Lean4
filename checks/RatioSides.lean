import checks.RelativePath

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

variable (M : GapModel Q N T ρ X X₀ Y Y₀ J K E)

include M

lemma GapModel.ratio_right : ∀ᵐ w ∂Q, ∀ r ∈ Icc (0:ℝ) T,
    Tendsto (fun t => ratioLog X Y t w) (𝓝[Icc r T] r) (𝓝 (ratioLog X Y r w)) := by
  filter_upwards [M.both,M.gap.trace.right,M.low.trace.right] with w hw hx hy r hr
  obtain ⟨δ,hd,hb,_⟩ := hw
  have hu := hb r hr
  exact ((hx r hr).log (hd.trans_le hu.1).ne').sub
    ((hy r hr).log (hd.trans_le (hu.1.trans hu.2.1)).ne')

lemma GapModel.ratio_left : ∀ᵐ w ∂Q, ∀ r ∈ Ioc (0:ℝ) T,
    Tendsto (fun t => ratioLog X Y t w) (𝓝[<] r) (𝓝 (ratioLog X₀ Y₀ r w)) := by
  filter_upwards [M.both,M.gap.trace.left,M.low.trace.left] with w hw hx hy r hr
  obtain ⟨δ,hd,_,hb⟩ := hw
  have hu := hb r hr
  exact ((hx r hr).log (hd.trans_le hu.1).ne').sub
    ((hy r hr).log (hd.trans_le (hu.1.trans hu.2.1)).ne')

lemma GapModel.ratio_jump : ∀ᵐ w ∂Q, ∀ p : Mark, p.1 ∈ Ioc (0:ℝ) T → N.N w {p} ≠ 0 →
    ratioLog X Y p.1 w - ratioLog X₀ Y₀ p.1 w = log (1+E (w,p)) := by
  filter_upwards [M.both,M.change,M.gap.points.jumps,M.low.points.jumps]
    with w hw hh hx hy p hp hn
  obtain ⟨δ,hd,hb,hc⟩ := hw
  obtain ⟨hu,hv,_⟩ := hc p.1 hp
  obtain ⟨hi,hj,_⟩ := hb p.1 (Ioc_subset_Icc_self hp)
  have hk : 0 < Y₀ p.1 w + K (w,p) := by
    rw [← hy p hp hn,add_sub_cancel]
    exact hd.trans_le (hi.trans hj)
  have ht := Update.relative (hh p hp hn) (hd.trans_le hu) (hd.trans_le (hu.trans hv)) hk
  simp only [pastValue,← hx p hp hn,← hy p hp hn,add_sub_cancel] at ht
  exact ht

lemma GapModel.ratio_up : ∀ᵐ w ∂Q, ∀ r ∈ Ioc (0:ℝ) T, ratioLog X₀ Y₀ r w ≤ ratioLog X Y r w := by
  filter_upwards [M.change,M.ratio_jump,M.off] with w hh hj ho r hr
  by_cases hn : ∀ p : Mark, p.1 = r → N.N w {p} = 0
  · obtain ⟨hx,hy⟩ := ho r hr hn
    simp [ratioLog,hx,hy]
  push Not at hn
  obtain ⟨p,rfl,hp⟩ := hn
  apply sub_nonneg.mp
  rw [hj p hr hp]
  exact Real.log_nonneg (le_add_of_nonneg_right (Update.nn (hh p hr hp)))

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.GapModel.ratio_right
#print axioms StableHeat.Growth.Sampling.Quadratic.GapModel.ratio_left
#print axioms StableHeat.Growth.Sampling.Quadratic.GapModel.ratio_up

