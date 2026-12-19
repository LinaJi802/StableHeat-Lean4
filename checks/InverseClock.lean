import checks.PastProjection

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

lemma read_inverse (hh : 0 < h) (hr : r ∈ Icc (0:ℝ) t) :
    age h t (readTime h t r) = r := by
  have hu : 0 < t+h-r := by linarith [hr.2]
  have hv : 0 < t+h := by linarith [hr.1,hr.2]
  rw [age,readTime,exp_neg,Real.exp_log (div_pos hv hu),inv_div,mul_div_cancel₀ _ hv.ne',
    sub_sub_cancel]

lemma read_range (hh : 0 < h) (hr : r ∈ Icc (0:ℝ) t) :
    readTime h t r ∈ Icc 0 (spanTime h t) := by
  have ht := hr.1.trans hr.2
  have hm := age_monotone hh ht
  obtain ⟨_,h₁,h₂⟩ := span_endpoints hh ht
  constructor
  · apply hm.le_iff_le.mp
    rw [read_inverse hh hr,h₁]
    exact hr.1
  · apply hm.le_iff_le.mp
    rw [read_inverse hh hr,h₂]
    exact hr.2

lemma age_lt (hh : 0 < h) (hr : r ∈ Icc (0:ℝ) t) (v : ℝ) :
    age h t v < r ↔ v < readTime h t r := by
  rw [← (age_monotone hh (hr.1.trans hr.2)).lt_iff_lt (a := v) (b := readTime h t r),
    read_inverse hh hr]

lemma mass_lt {M : ℝ → ℝ} (hh : 0 < h) (hr : r ∈ Icc (0:ℝ) t) :
    massClock h t c M < readTime h t r ↔ ∃ y ∈ Ico (0:ℝ) r, c < M y := by
  have ht := hr.1.trans hr.2
  have hv : firstMass t c M ∈ Icc (0:ℝ) t := ⟨mass_nonneg ht,mass_le_hit ht (Or.inl rfl)⟩
  rw [← age_lt hh hr,massClock,read_inverse hh hv,exit_iff]
  constructor
  · rintro ⟨y,hy,he⟩
    obtain ⟨hn,h⟩ := he.resolve_left (hy.trans_le hr.2).ne
    exact ⟨y,⟨hn,hy⟩,h⟩
  rintro ⟨y,hy,h⟩
  exact ⟨y,hy.2,Or.inr ⟨hy.1,h⟩⟩

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.read_inverse
#print axioms StableHeat.Growth.Sampling.read_range
#print axioms StableHeat.Growth.Sampling.age_lt
#print axioms StableHeat.Growth.Sampling.mass_lt

