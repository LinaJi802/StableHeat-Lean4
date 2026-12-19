import checks.GuardCut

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


omit m in
lemma guard_lower (hr : 0 ≤ r) (hd : r < guardCut T δ X w₀)
    (h : Tendsto (fun t => X t w₀) (𝓝[Icc r T] r) (𝓝 (X r w₀))) (ht : r < T) :
    δ ≤ X r w₀ := by
  by_contra! hx
  have hu : 𝓝[>] r ≤ 𝓝[Icc r T] r :=
    (nhdsWithin_mono _ Ioi_subset_Ici_self).trans (nhdsWithin_le_of_mem (Icc_mem_nhdsGE ht))
  obtain ⟨v,hv,hg⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    ((h.mono_left hu).eventually (gt_mem_nhds hx))
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_min (show r < v from hv) (lt_min hd ht))
  rw [lt_min_iff,lt_min_iff] at hq'
  have hi : X q w₀ < δ := hg ⟨hq,hq'.1.le⟩
  have hn : (q:ℝ) ∈ guardSet T δ X w₀ :=
    Or.inr ⟨q,rfl,⟨hr.trans hq.le,hq'.2.2.le⟩,hi⟩
  exact hq'.2.1.not_ge (csInf_le ⟨0,guard_bdd (hr.trans ht.le) δ X w₀⟩ hn)

structure Shield (Q : Measure Ω) (ℱ : Filtration ℝ m) (T : ℝ) (τ : Ω → ℝ)
    (X X₀ : Track Ω) (δ : ℝ) : Prop where
  cut : Cutoff ℱ T τ
  pos : 0 < δ
  start : ∀ᵐ w ∂Q, δ ≤ X 0 w
  lower : ∀ᵐ w ∂Q, ∀ r ∈ Ico (0:ℝ) (τ w), δ ≤ X r w
  before : ∀ᵐ w ∂Q, ∀ r ∈ Ioc (0:ℝ) (τ w), δ ≤ X₀ r w

def protect (T δ : ℝ) (σ : Ω → ℝ) (X : Track Ω) (w : Ω) := min (σ w) (guardCut T δ X w)

lemma protect_shield [ℱ.IsRightContinuous] (hc : Cutoff ℱ T σ) (hd : 0 < δ)
    (h0 : ∀ᵐ w ∂Q, δ ≤ X 0 w) (h : Trace Q ℱ T X X₀) :
    Shield Q ℱ T (protect T δ σ X) X X₀ δ := by
  have hg := guard_stop hc.time δ h.read
  have hb : ∀ᵐ w ∂Q, ∀ r ∈ Ico (0:ℝ) (protect T δ σ X w), δ ≤ X r w := by
    filter_upwards [h.right] with w hw r hr
    have hl := (lt_min_iff.mp hr.2).2
    have ht := hl.trans_le (hg.range w).2
    exact guard_lower hr.1 hl (hw r ⟨hr.1,ht.le⟩) ht
  refine ⟨hc.take hg,hd,h0,hb,?_⟩
  filter_upwards [hb,h.left] with w hw hl r hr
  have ht := hr.2.trans ((hc.take hg).range w).2
  apply ge_of_tendsto (hl r ⟨hr.1,ht⟩)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hr.1),self_mem_nhdsWithin] with v hv hv'
  exact hw v ⟨le_of_lt hv,lt_of_lt_of_le hv' hr.2⟩

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.guard_lower
#print axioms StableHeat.Growth.Sampling.Quadratic.protect_shield

