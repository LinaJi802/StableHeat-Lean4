import checks.LateSuccessLevel

noncomputable section
namespace StableHeat.Cut.Ranked
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat ProbabilityTheory
open Growth hiding base sample
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
open Selection Selection.Randomized Concentration
open Function (uncurry)
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w ω : World}
  {u v : States} {i j k l n : ℕ} {H : Target} {U : Rule} {c : Coins}
  {p q : Mark} {S : Finset Mark} {o : Outcome} {A E : Set Outcome}
  {Λ : Type*} [MeasurableSpace Λ] {W : Λ → World} {g : Λ → Coins} {P Q : Λ → Mark}

open Poisson (Aug forget augment completion_preserves completion_integral mforget
  augment_event augment_adapted)

variable {I J : Outcome → Mark → Mark → Prop} {F G : Outcome → Mark → Mark → ℝ≥0∞}
  {D : Set (Draw a)}

variable {X Y : Outcome → ℝ} {f g₀ : Outcome → Mark → Mark → ℝ}
  {X' Y' : Draw a → ℝ}


lemma rate_of_charge (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hm : m ≤ major a (relax U.H) * Selection.weight a U.j)
    (h : H.level l * (s * H.floor) ≤ 4*exp 1*(t*m)) :
    s ≤ rate H a U l * t := by
  have hh := H.shell_bound (grid_pos l) (i := l) (by linarith [grid_pos l]) hs h
  refine hh.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm ht)
    (mul_pos H.factor_pos (rpow_pos_of_pos (grid_pos _) _)).le).trans_eq ?_)
  unfold rate pairRate
  ring

lemma late_charge (H : Target) (l : ℕ) (ht : 0 ≤ t) (hm : 0 ≤ m)
    (h : H.level l ≤ t → s ≤ highRate H * m) (h₀ : t < H.level l → s ≤ 0) :
    H.level l * (s * H.floor) ≤ 4*exp 1*(t*m) := by
  have he : 1 ≤ 4*exp 1 := by linarith [Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1)]
  refine le_trans ?_ (le_mul_of_one_le_left (mul_nonneg ht hm) he)
  rcases lt_or_ge t (H.level l) with hl|hl
  · exact (mul_nonpos_of_nonneg_of_nonpos (H.level_pos l).le
      (mul_nonpos_of_nonpos_of_nonneg (h₀ hl) H.floor_pos.le)).trans (mul_nonneg ht hm)
  have hi : highRate H * m * H.z = m := by
    rw [highRate,one_div]
    field_simp [H.hz.ne']
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (h hl) (floor_le H)
    H.floor_pos.le (mul_nonneg (highRate_pos H).le hm)) (H.level_pos l).le).trans ?_
  rw [hi]
  exact mul_le_mul_of_nonneg_right hl hm

lemma early_charge (H : Target) (l : ℕ) (ht : 0 ≤ t) (hm : 0 ≤ m)
    (h : s ≤ pauseFactor H l * exp 1 * (t*m)) :
    H.level l * (s * H.floor) ≤ 4*exp 1*(t*m) := by
  have hp := mul_pos (pauseFactor_pos H l) (exp_pos 1)
  have hq := mul_nonneg ht hm
  have he : H.level l * pauseFactor H l * H.z = 8/3 := by
    have hx := H.hz
    have hy := rpow_pos_of_pos (H.duration l).1 H.β
    rw [Target.level,pauseFactor,rpow_neg (H.duration l).1.le]
    field_simp
  refine (mul_le_mul_of_nonneg_left (mul_le_mul h (floor_le H)
    H.floor_pos.le (mul_nonneg hp.le hq)) (H.level_pos l).le).trans ?_
  calc
    _ = (H.level l * pauseFactor H l * H.z) * exp 1 * (t*m) := by ring
    _ ≤ _ := by
      rw [he]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (exp_pos _).le) hq

end StableHeat.Cut.Ranked

#print axioms StableHeat.Cut.Ranked.rate_of_charge
#print axioms StableHeat.Cut.Ranked.late_charge
#print axioms StableHeat.Cut.Ranked.early_charge

