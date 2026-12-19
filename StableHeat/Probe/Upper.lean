import StableHeat.Probe.Income

/-! The four alternatives at a sampling point give a common upper bound. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {n M : ℝ}


def saving (n : ℝ) := exp (-891*tick n)
lemma saving_pos (n) : 0 < saving n := exp_pos _

lemma Regime.alternatives (U : Regime a C n z h) (H : Scene f g)
    (ht : t ∈ Icc (late h n) (2*late h n))
    (hK : 2*target a C z h < total f-total g → 1 ≤ saving n * late h n * k)
    (hj : j = intensityAt a (7/8) (first z n) (infiniteTest a t x) f g) :
    gap (first z n) (spread (infiniteTest a t x) f g) ≤ exp (-n)*cutoff z n ∨
    exp (-(demand a n t*pair g (cloud t x))) ≤ saving n ∨
    1 ≤ saving n*late h n*k ∨ 1 ≤ saving n*(2*tax a*late h n)*j := by
  by_cases hg : gap (first z n) (spread (infiniteTest a t x) f g) ≤ exp (-n)*cutoff z n
  · exact .inl hg
  right
  rcases le_total (narrow a n t) (pair g (cloud t x)) with hu|hu
  · exact .inl ((U.cloudy (U.last_pos.trans_le ht.1) hu).trans
      (exp_le_exp.mpr (by unfold tick; linarith [U.pos])))
  right
  rcases lt_or_ge (2*target a C z h) (total f-total g) with hm|hm
  · exact .inl (hK hm)
  right
  rw [hj]
  have hp := U.last_pos.trans_le ht.1
  have he := H.intensity_nn (infinite_data U.ha hp x) mode7 (first_pos U.hz n) U.ha
  refine (U.force H ht.1 hm (le_of_not_ge hg) hu).trans (mul_le_mul_of_nonneg_right ?_ he)
  unfold saving
  linarith only [mul_le_mul_of_nonneg_left ht.2
    (mul_nonneg (tax_pos U.ha).le (exp_pos (-891*tick n)).le)]

lemma inspect_le {j i A q : ℝ} (ha : a ∈ Ioo (1:ℝ) 2)
    (hx : 0 < x) (hy : 0 < y) (hn : 0 ≤ n) (hA : 0 ≤ A)
    (ht : 0 ≤ t) (hq : 0 ≤ q) (hk : 0 ≤ k) (hj : 0 ≤ j) (hi : i ≤ 1)
    (hu : y ≤ exp (-n)*r ∨ i ≤ saving n ∨ 1 ≤ saving n*t*k ∨ 1 ≤ saving n*(2*tax a*t)*j) :
    q*chip (7/8) 1 r x y (level n) A*i ≤ saving n * (
      2*(q*chip (1/2) 2 r x y (level n) A) + q*chip (7/8) 1 r x y (level n) A +
      t*(q*chip (7/8) 1 r x y (level n) A*k) +
      2*tax a*t*(q*chip (7/8) 1 r x y (level n) A*j)) := by
  let m := q*chip (7/8) 1 r x y (level n) A
  let v := q*chip (1/2) 2 r x y (level n) A
  have hm : 0 ≤ m := mul_nonneg hq (chip_nn _ _ _ hx.le hy.le _ _)
  have hv : 0 ≤ v := mul_nonneg hq (chip_nn _ _ _ hx.le hy.le _ _)
  have he := saving_pos n
  have hh := tax_pos ha
  have h₁ : 0 ≤ saving n*v := by positivity
  have h₂ : 0 ≤ saving n*m := by positivity
  have h₃ : 0 ≤ saving n*t*(m*k) := by positivity
  have h₄ : 0 ≤ saving n*tax a*t*(m*j) := by positivity
  have hi' := mul_le_of_le_one_right hm hi
  change m*i ≤ saving n*(2*v+m+t*(m*k)+2*tax a*t*(m*j))
  rcases hu with h|h|h|h
  · have hd : m ≤ 2*saving n*v := by
      have hr := mul_le_mul_of_nonneg_left (chip_drop hx hy hn hA h) hq
      have ho : exp (-n/3) ≤ saving n := exp_le_exp.mpr (by unfold tick; linarith)
      apply hr.trans
      rw [mul_left_comm q]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ho (by norm_num)) hv
    linarith only [hi',hd,h₂,h₃,h₄]
  · linarith only [h₁,h₃,h₄,mul_le_mul_of_nonneg_left h hm]
  · linarith only [h₁,h₂,h₄,hi',mul_le_mul_of_nonneg_left h hm]
  · linarith only [h₁,h₂,h₃,hi',mul_le_mul_of_nonneg_left h hm]

end StableHeat.Growth
