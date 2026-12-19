import checks.WindowStrictPair

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open StableHeat.SPDE StableHeat.Poisson StableHeat.Counting StableHeat.Joint
open StableHeat.SPDE.Dynkin StableHeat.Levy
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d T s t v r h δ ε k c b x y z L : ℝ} {μ : SPDE.State} {u : SPDE.Density Ω}
  {R : Rain a P ℱ} {N : Noise a P ℱ} {F : Poisson.Field Ω} {E B : Set Ω} {w : Ω}
  {τ : Ω → ℝ} {X Y U V : Ω → ℝ} {I J K M : ℝ → Ω → ℝ} {φ : ℝ → ℝ}
variable [IsProbabilityMeasure P]

omit m [IsProbabilityMeasure P] in
lemma pair_peak_le (hi : IsCadlag (fun t => I (max t 0) w)) (hs : s ∈ Icc 0 T) :
    max (I s w ^ 2) (I T w ^ 2) ≤ peak I T w ^ 2 := by
  have hh (t) (ht : t ∈ Icc 0 T) : I t w ^ 2 ≤ peak I T w ^ 2 := by
    rw [← sq_abs (I t w)]
    exact pow_le_pow_left₀ (abs_nonneg _) (peak_at hi ht) 2
  exact max_le (hh _ hs) (hh _ ⟨hs.1.trans hs.2,le_rfl⟩)

theorem window_lower (R : Rain a P ℱ) (H : ShortWindow a μ T) (hd : 0 < d)
    (hsmall : 240 * d ≤ sigma a d T μ) {n : ℕ} (hn : CoversBoth n T μ)
    (hj : IntegralOn R.toNoise (missing a d (winTest n) (R.field d μ)) T J)
    (hp : Integrable (fun w => peak J T w ^ 2) P) :
    (1001/1000)*sigma a d T μ ^ 2 < ∫ w, peak J T w ^ 2 ∂P := by
  obtain ⟨I,hi⟩ := bare_process R H.range hd μ (show (0:ℝ) ≤ 3 by norm_num)
  have he := early_mem H
  have ht₃ := H.time.2.trans (by norm_num : (1:ℝ) ≤ 3)
  have hs : earlyTime T ∈ Icc (0:ℝ) T := ⟨he.1.le,he.2.le⟩
  have ht : T ∈ Icc (0:ℝ) T := ⟨H.time.1.le,le_rfl⟩
  have hx := window_lp H.range hd hi hj hs ht₃
  have hy := window_lp H.range hd hi hj ht ht₃
  exact (compact_pair_gap H hd hi hsmall hn hj).trans_le
    (integral_mono_ae (hx.integrable_sq.sup hy.integrable_sq) hp
      (hj.cadlag.mono fun _ hw => pair_peak_le hw hs))

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.pair_peak_le
#print axioms Manuscript.Mesh.window_lower

