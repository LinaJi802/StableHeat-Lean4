import checks.SampledSteps

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson ProbabilityTheory Function Space
variable {a d s t r T h ξ z : ℝ} {μ η : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}
open Growth
open Mix (grid grid_pos)
variable {J i j k : ℕ} {δ C c β : ℝ} {M U : ℕ → ℝ}

/-- The crossing may use the lower gain -1 once, at cost five. Before
that step, every small starting mass gives the gain four. -/
theorem last_crossing (hd : 0 < d) (hc : 0 < c)
    (hm : ∀ i ≤ J, 0 < M i) (hi : c*grid J^p a ≤ M J)
    (hs : ∀ i < J, ValidStep a d M U i) (h : i ≤ J) :
    ∃ k ≤ J, i ≤ k ∧
      min (log c) (log d-5) + (4-p a*log 2)*((k:ℝ)-i) ≤
        height a (M i) i + (U k-U i) := by
  induction h using Nat.decreasingInduction with
  | self =>
    refine ⟨J,le_rfl,le_rfl,?_⟩
    simpa only [sub_self,mul_zero,add_zero] using
      (min_le_left (log c) (log d-5)).trans (height_big hc hi)
  | of_succ i hh ih =>
    rw [height_inc (hm _ hh) (hm _ hh.le) i a]
    rcases le_total (M (i+1)) (d*grid (i+1)^p a) with he|he
    · obtain ⟨k,hk,hu,hv⟩ := ih
      refine ⟨k,hk,(Nat.le_succ _).trans hu,?_⟩
      push_cast at hv
      linarith only [hv,(hs i hh).2 he]
    refine ⟨i+1,hh,Nat.le_succ _,?_⟩
    push_cast
    linarith only [height_big hd he,(hs i hh).1,min_le_right (log c) (log d-5)]

theorem six_delta (hd : 0 < d) (hc : 0 < c) (hδ : 6*δ ≤ 4-p a*log 2)
    (hm : ∀ i ≤ J, 0 < M i) (hi : c*grid J^p a ≤ M J)
    (hs : ∀ i < J, ValidStep a d M U i)
    (hu : ∀ k ≤ J, ∀ i ≤ k, U k-U i ≤ 6*δ*k+C) (h : i ≤ J) :
    min (log c) (log d-5) - C - 6*δ*i ≤ height a (M i) i := by
  obtain ⟨k,hk,he,hv⟩ := last_crossing hd hc hm hi hs h
  have hp := mul_le_mul_of_nonneg_right hδ
    (sub_nonneg.mpr (Nat.cast_le.mpr he : (i:ℝ) ≤ k))
  linarith only [hp,hv,hu _ hk i he]

theorem grid_height (hd : 0 < d) (hc : 0 < c) (hδ : 6*δ ≤ 4-p a*log 2)
    (hβ : 6*δ ≤ (β-p a)*log 2)
    (hm : ∀ i ≤ J, 0 < M i) (hi : c*grid J^p a ≤ M J)
    (hs : ∀ i < J, ValidStep a d M U i)
    (hu : ∀ k ≤ J, ∀ i ≤ k, U k-U i ≤ 6*δ*k+C) :
    ∀ i ≤ J, exp (min (log c) (log d-5)-C)*grid i^β ≤ M i := by
  intro i hh
  have h₀ := six_delta hd hc hδ hm hi hs hu hh
  have hn := hm i hh
  have hr := grid_pos i
  rw [← log_le_log_iff (by positivity) hn,log_mul (exp_pos _).ne' (rpow_pos_of_pos hr _).ne',
    log_exp,log_rpow hr,grid_log]
  rw [height,log_div hn.ne' (rpow_pos_of_pos hr _).ne',log_rpow hr,grid_log] at h₀
  linarith only [h₀,mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg i)]

end StableHeat.Restart

#print axioms StableHeat.Restart.last_crossing
#print axioms StableHeat.Restart.six_delta
#print axioms StableHeat.Restart.grid_height

