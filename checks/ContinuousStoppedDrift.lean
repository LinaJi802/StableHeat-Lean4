import checks.ProbabilityOfMaximum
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

def martPart (a : ℝ) (X : Track Ω) (D : Fee Ω) (t : ℝ) (w : Ω) :=
  X t w - built (pace a D) t w

lemma martPart_read (hm : Measurable[ℱ t] (X t)) (hd : MarkReal ℱ D) (a) :
    Measurable[ℱ t] (martPart a X D t) :=
  hm.sub ((earlier_built (earlier_pace hd a)).read t)

lemma continuous_drift [SFinite Q] (hσ : Cutoff ℱ T σ)
    (ζ : ℕ → Ω → ℝ) (he : ∀ᵐ w ∂Q, ∀ᶠ n in atTop, ζ n w = σ w)
    (hi : ∀ n, Integrable (paidUntil (ζ n) D) (roll Q a 0 T)) :
    ∀ᵐ w ∂Q, ContinuousOn (fun t => built (pace a D) t w) (Icc 0 (σ w)) := by
  have h n := built_continuous hσ.time (pace_fubini (hi n)).2.1
  filter_upwards [he,ae_all_iff.mpr h] with w hw hx
  obtain ⟨n,hn⟩ := hw.exists
  refine ((hx n).mono (Icc_subset_Icc_right (hσ.range w).2)).congr ?_
  intro t ht
  unfold built
  refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
  rw [pace_cut,hn,ite_eq_left (hr.2.trans ht.2)]

lemma right_before (hσ : Cutoff ℱ T σ) (ht : t ∈ Ico (0:ℝ) (σ w₀)) :
    𝓝[≥] t ≤ 𝓝[Icc t T] t :=
  nhdsWithin_le_of_mem (Icc_mem_nhdsGE (ht.2.trans_le (hσ.range _).2))

omit m in
lemma right_adjusted (hx : rightUpTo X σ w₀)
    (hd : ContinuousOn (fun t => built (pace a D) t w₀) (Icc 0 (σ w₀))) :
    rightUpTo (martPart a X D) σ w₀ := by
  intro t ht
  have hh : 𝓝[≥] t ≤ 𝓝[Icc 0 (σ w₀)] t :=
    (nhdsWithin_le_of_mem (Icc_mem_nhdsGE ht.2)).trans
      (nhdsWithin_mono _ (Icc_subset_Icc_left ht.1))
  exact (hx _ ht).sub ((hd t (Ico_subset_Icc_self ht)).tendsto.mono_left hh)

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.martPart_read
#print axioms StableHeat.Growth.Sampling.Quadratic.continuous_drift
#print axioms StableHeat.Growth.Sampling.Quadratic.right_before
#print axioms StableHeat.Growth.Sampling.Quadratic.right_adjusted

