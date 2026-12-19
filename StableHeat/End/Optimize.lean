import StableHeat.End.Initial

/-! Optimization of the absolute-value regularization at the initial end.
This proves the required power without an auxiliary weak-Lp inequality. -/
noncomputable section
namespace StableHeat.Physical
open Real Set Filter Topology MeasureTheory SPDE Heat Bands Jump
variable {a h T τ δ : ℝ} {μ : State}

def rate₀ (a T : ℝ) := 320*Both.cap a*(2:ℝ)^(a-1)*(size T+2)/drain a
def price₀ (a T : ℝ) := 2+size T+rate₀ a T
def unit₀ (a τ : ℝ) (μ : State) := (mass μ*τ^drain a)^(1/a)

lemma rate₀_nn (ha : a ∈ Ioo (1:ℝ) 2) (T) : 0 ≤ rate₀ a T := by
  unfold rate₀
  have := drain_pos ha
  have := Both.cap_pos a
  have := size_nn T
  positivity

lemma unit₀_eq (a) (hτ : 0 < τ) (μ) :
    unit₀ a τ μ = mass μ^(1/a)*τ^((3-a)/(2*a)) := by
  rw [unit₀,mul_rpow (mass_nn μ) (by positivity),← rpow_mul hτ.le]
  congr 2; unfold drain; ring

lemma bill_bound (hδ : 0 < δ) (hd : δ ≤ mass μ) (a T) :
    bill ⟨δ,1,hδ,le_rfl⟩ a T μ ≤ (2:ℝ)^(a-1)*(size T+2)*δ^(1-a)*mass μ := by
  have he : (δ/2)^(1-a) = δ^(1-a)*(2:ℝ)^(a-1) := by
    rw [div_rpow hδ.le (by norm_num),div_eq_mul_inv,← rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    ring_nf
  have hu : δ^(2-a) = δ^(1-a)*δ := by
    rw [show 2-a = 1-a+1 by ring,rpow_add hδ,rpow_one]
  simp only [bill,cutoffCost,Tune.B,mul_one,one_mul,he,hu]
  have hx := mul_le_mul_of_nonneg_left hd
    (mul_nonneg (by positivity : 0 ≤ (2:ℝ)^(a-1)*δ^(1-a)) (size_nn T))
  linarith only [hx]

lemma cost_bound (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) (T)
    (hδ : 0 < unit₀ a τ μ) (hd : unit₀ a τ μ ≤ mass μ) :
    earlyCost ⟨unit₀ a τ μ,1,hδ,le_rfl⟩ a T μ * (τ^drain a / drain a) ≤
      rate₀ a T * unit₀ a τ μ := by
  have ha' := zero_lt_one.trans ha.1
  have hh : unit₀ a τ μ ^ a = mass μ*τ^drain a := by
    rw [unit₀,← rpow_mul (mul_nonneg (mass_nn _) (by positivity)),one_div,
      inv_mul_cancel₀ ha'.ne',rpow_one]
  have he : unit₀ a τ μ ^ (1-a) * mass μ * τ^drain a = unit₀ a τ μ := by
    rw [mul_assoc,← hh,← rpow_add hδ,sub_add_cancel,rpow_one]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (bill_bound hδ hd a T)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 320) (Both.cap_pos a).le))
      (div_nonneg (by positivity : 0 ≤ τ^drain a) (drain_pos ha).le)).trans_eq ?_
  conv_rhs => rw [← he]
  unfold rate₀; ring

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N₀ : Poisson.Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}

theorem early (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) (hh : 0 < h) (ht : τ+h ≤ T+1) :
    distance T P X Y τ h ≤ price₀ a T * unit₀ a τ μ := by
  have hn : 0 ≤ unit₀ a τ μ := rpow_nonneg (mul_nonneg (mass_nn _) (by positivity)) _
  rcases le_or_gt (mass μ) (unit₀ a τ μ) with hd|hd
  · refine (distance_budget T hx hy hτ.le hh).le.trans (mul_le_mul
      (show 2 ≤ price₀ a T by unfold price₀; linarith [size_nn T,rate₀_nn ha T]) hd
      (mass_nn _) ?_)
    unfold price₀
    linarith [size_nn T,rate₀_nn ha T]
  have hp : 0 < unit₀ a τ μ :=
    rpow_pos_of_pos (mul_pos (hn.trans_lt hd) (by positivity)) _
  let q : Tune := ⟨unit₀ a τ μ,1,hp,le_rfl⟩
  refine (compare q hx hy hτ.le hh ht).2.trans ?_
  have hc := (early_score q hx hy ha hτ hh ht).trans (cost_bound ha hτ T hp hd.le)
  rw [price₀,show q.δ = unit₀ a τ μ from rfl]
  linarith only [hc,hp]

end StableHeat.Physical
