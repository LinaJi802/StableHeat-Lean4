import checks.MeasurableFactor

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Function
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D δ : ℝ} {f g : ℝ → ℝ} {u v F G V : SpaceTime}
  {A b : ℝ → ℝ} {i j n : ℕ}

variable {c h ε η R m : ℝ} {Q W : SpaceTime} {S : Set ℝ}

def accumulated (s : ℝ) (b : ℝ → ℝ) (t : ℝ) := exp (∫ r in s..t, b r)

lemma accumulated_ac (hi : IntervalIntegrable b volume s T) :
    AbsolutelyContinuousOnInterval (accumulated s b) s T ∧
    ∀ᵐ r ∂volume.restrict (Ioo s T),
      HasDerivAt (accumulated s b) (accumulated s b r * b r) r := by
  refine ⟨absolute_exp (hi.absolutelyContinuousOnInterval_intervalIntegral (c := s) (by simp)),?_⟩
  filter_upwards [ae_restrict_of_ae hi.ae_hasDerivAt_integral,
    ae_restrict_mem measurableSet_Ioo] with r hr he
  exact (hr (mem_uIcc_of_le he.1.le he.2.le) s (by simp)).exp

/-- The majorant need only be integrable. In particular it can be
    restricted to any measurable set, without continuity at the cuts. -/
theorem Killed.integrated_comparison (hu : Killed s T V u) (hv : Killed s T W v)
    (hst : s ≤ T) (hw : RateOn s T V) (hn : ∀ r ∈ Icc s T, ∀ x, 0 ≤ v r x)
    (h₀ : ∀ x, u s x ≤ v s x) (hi : IntervalIntegrable b volume s T)
    (hd : ∀ r ∈ Icc s T, ∀ x, W r x - V r x ≤ b r) (x) :
    u T x ≤ exp (∫ r in s..T, b r) * v T x := by
  obtain ⟨ha,hg⟩ := accumulated_ac hi
  have hh := hv.seg.ac_scale hst ha hg
  refine hu.seg.compare hh hst hw (fun y => ?_) (fun _ _ _ => le_rfl) (fun r hr y => ?_) x
  · simpa [accumulated] using h₀ y
  have he := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (hd r hr y) (hn _ hr y))
    (show 0 ≤ accumulated s b r from (exp_pos _).le)
  linarith only [he]

lemma Killed.bound_from_order (hu : Killed s T V u) (hv : Killed s T W v)
    (hst : s ≤ T) (hw : RateOn s T V) (hn : ∀ r ∈ Icc s T, ∀ x, 0 ≤ v r x)
    (h₀ : ∀ x, u s x ≤ v s x)
    (hd : ∀ r ∈ Icc s T, ∀ x, W r x ≤ V r x) (x) :
    u T x ≤ v T x := by
  simpa using hu.integrated_comparison hv hst hw hn h₀
    (intervalIntegrable_const (c := (0:ℝ))) (fun r hr x => sub_nonpos.mpr (hd _ hr x)) x

end StableHeat.Mix

#print axioms StableHeat.Mix.accumulated_ac
#print axioms StableHeat.Mix.Killed.integrated_comparison
#print axioms StableHeat.Mix.Killed.bound_from_order

