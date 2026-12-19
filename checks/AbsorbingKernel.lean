import checks.InitialPrice

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Function
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D δ : ℝ} {f g : ℝ → ℝ} {u v F G V : SpaceTime}
  {A b : ℝ → ℝ} {i j n : ℕ}

variable {c h ε η R m : ℝ} {Q W : SpaceTime} {S : Set ℝ}

def nonlinearRate (a : ℝ) (u : SpaceTime) (t x : ℝ) := u t x ^ (a-1)

lemma mild_as_killed (ha : a ∈ Ioo (1:ℝ) 2) (hQ : Free Q) (hu : Mild a Q u) :
    FromZero Q (nonlinearRate a u) u := by
  obtain ⟨c,hc⟩ := exists_cap ha hQ
  have h₁ t ht x := rpow_nonneg (hu.nn t ht x) (a-1)
  refine ⟨hQ,hu.within,⟨c,hQ,hc.pos,hu.meas.pow_const (a-1),h₁,?_⟩,?_⟩
  · intro t ht x
    exact ((le_mul_of_one_le_left (h₁ t ht x) ha.1.le).trans
      (mul_le_mul_of_nonneg_left (rpow_le_rpow (hu.nn t ht x) (hu.within.le t ht x)
        (sub_nonneg.mpr ha.1.le)) (zero_lt_one.trans ha.1).le)).trans (hc.cap t ht x)
  intro t ht x
  rw [hu.eqn t ht x]
  apply congrArg (Q t x + ·)
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have he : reaction a u s = insertPotential (nonlinearRate a u) u s := by
    funext y
    rw [reaction,insertPotential,nonlinearRate]
    rcases (hu.nn s hs.1 y).eq_or_lt with hz|hz
    · rw [← hz,zero_rpow (zero_lt_one.trans ha.1).ne',mul_zero]
    rw [← rpow_add_one hz.ne',sub_add_cancel]
  rw [back,back,he]

lemma unit_source_killed (ha : a ∈ Ioo (1:ℝ) 2) :
    FromZero K (nonlinearRate a (pointV a 1)) (pointV a 1) := by
  apply mild_as_killed ha Free.kernel
  have he : point 1 = K := by funext t x; simp [point]
  exact he ▸ (point_mild ha zero_le_one)

end StableHeat.Mix

#print axioms StableHeat.Mix.mild_as_killed
#print axioms StableHeat.Mix.unit_source_killed

