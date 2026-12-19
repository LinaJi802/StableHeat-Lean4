import StableHeat.Drop.Grid

/-! Backward induction for the logarithmic lower bound, allowing a restart above the small-mass threshold. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


open Mix (grid grid_pos grid_le grid_succ)
variable {J i : ℕ} {β : ℝ} {m u : ℕ → ℝ}

def height (a x : ℝ) (i : ℕ) := log (x/grid i^p a)

lemma grid_log (i) : log (grid i) = -(i:ℝ)*log 2 := by
  rw [Mix.grid,log_pow,one_div,log_inv]; ring

lemma height_inc (hx : 0 < x) (hy : 0 < y) (i : ℕ) (a : ℝ) :
    height a y i = height a x (i+1) + log (y/x) - p a*log 2 := by
  unfold height
  rw [log_div hy.ne' (rpow_pos_of_pos (grid_pos i) _).ne',
    log_div hx.ne' (rpow_pos_of_pos (grid_pos (i+1)) _).ne',
    log_div hy.ne' hx.ne',log_rpow (grid_pos i),log_rpow (grid_pos (i+1)),grid_log,grid_log]
  push_cast
  ring

lemma height_big (hd : 0 < d) (hx : d * grid i^p a ≤ x) :
    log d ≤ height a x i := by
  have hp := rpow_pos_of_pos (grid_pos i) (p a)
  exact log_le_log hd ((le_div_iff₀ hp).mpr hx)

lemma pullback (hd : 0 < d) (hc : 0 < c) (hp : p a < 10/9) (hp' : 1 < p a)
    (hδ : 61*δ ≤ 1)  
    (hm : ∀ i ≤ J, 0 < m i) (hi : c*grid J^p a ≤ m J)
    (hu : ∀ i ≤ J, u i ≤ 61*δ*i+C)
    (hf : ∀ i < J, -1 ≤ log (m i/m (i+1)) + (u (i+1)-u i))
    (hg : ∀ i < J, m (i+1) ≤ d*grid (i+1)^p a →
      4 ≤ log (m i/m (i+1)) + (u (i+1)-u i)) :
    ∀ i ≤ J, min (log c) (log d-4) - C - 61*δ*i ≤ height a (m i) i - u i := by
  have hL : p a*log 2 ≤ 2 := by nlinarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  intro i h
  induction h using Nat.decreasingInduction with
  | self => linarith only [min_le_left (log c) (log d-4),hu J le_rfl,height_big hc hi]
  | of_succ i hh ih =>
    rw [height_inc (hm _ hh) (hm i hh.le) i a]
    rcases le_total (m (i+1)) (d*grid (i+1)^p a) with he|he
    · push_cast at ih
      linarith only [hg i hh he,hδ,ih,hL]
    · have he' := hu _ hh
      push_cast at he'
      linarith only [height_big hd he,he',hδ,hf i hh,hL,min_le_right (log c) (log d-4)]

lemma height_bound (hd : 0 < d) (hc : 0 < c) (hp : p a < 10/9) (hp' : 1 < p a)
    (hδ : 61*δ ≤ 1) (hβ : 62*δ ≤ (β-p a)*log 2)  
    (hm : ∀ i ≤ J, 0 < m i) (hi : c*grid J^p a ≤ m J)
    (hu : ∀ i ≤ J, u i ≤ 61*δ*i+C)
    (hl : ∀ i ≤ J, -δ*i-C ≤ u i)
    (hf : ∀ i < J, -1 ≤ log (m i/m (i+1)) + (u (i+1)-u i))
    (hg : ∀ i < J, m (i+1) ≤ d*grid (i+1)^p a →
      4 ≤ log (m i/m (i+1)) + (u (i+1)-u i)) :
    ∀ i ≤ J, exp (min (log c) (log d-4)-2*C)*grid i^β ≤ m i := by
  have h := pullback hd hc hp hp' hδ hm hi hu hf hg
  intro i hh
  have hi' := h i hh
  have hn := hm i hh
  have hr := grid_pos i
  rw [← log_le_log_iff (by positivity) hn,log_mul (exp_pos _).ne' (rpow_pos_of_pos hr _).ne',
    log_exp,log_rpow hr,grid_log]
  rw [height,log_div hn.ne' (rpow_pos_of_pos hr _).ne',log_rpow hr,grid_log] at hi'
  linarith only [hi',hl i hh,mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg i)]

end StableHeat.Growth
