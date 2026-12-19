import checks.BothLogTails
import checks.OmittingLocalTests
import checks.RankOne
import checks.ObservedChanges

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Function
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D δ : ℝ} {f g : ℝ → ℝ} {u v F G V : SpaceTime}
  {A b : ℝ → ℝ} {i j n : ℕ}

variable {c h ε η R m : ℝ} {Q W : SpaceTime} {S : Set ℝ}
variable {β : ℝ}


open SPDE

def modifiedTerminal (μ : SPDE.State) (a ε T x : ℝ) (v : SpaceTime) :=
  termFactor a ε T * obs μ x (v T)

lemma modified_bounds (ha : a ∈ Ioo (1:ℝ) 2) (he : 0 < ε) (ht : 0 < T)
    (hg : Data g) (hv : FromZero K V v)
    (hb : ∀ y, v T y ∈ Icc (B a (pulse a ε) g T y)
      (exp D * B a (pulse a ε) g T y)) (μ x) :
    modifiedTerminal μ a ε T x v ∈ Icc (terminal μ a ε T x g)
      (exp D * terminal μ a ε T x g) := by
  have hp := (termFactor_pos (a := a) he ht).le
  have hf := terminal_data ha he ht hg
  have hi : Data (v T) := ⟨hv.inside.bb hv.free ht,hv.inside.nn _ ht⟩
  rw [modifiedTerminal,terminal_eq ht,mul_left_comm (exp D),← obs_scale μ x (exp D)]
  exact ⟨mul_le_mul_of_nonneg_left (ordered_obs μ x hf hi (fun x => (hb x).1)) hp,
    mul_le_mul_of_nonneg_left (ordered_obs μ x hi (hf.scale (exp_pos _).le)
      (fun x => (hb x).2)) hp⟩

lemma modified_error {u v : ℝ} (hu : u ∈ Icc (0:ℝ) D)
    (hv : v ∈ Icc u (exp s * u)) (hc : 0 ≤ C) (hs : s ∈ Icc 0 (C * t))
    (ht : t ∈ Icc (0:ℝ) 1) : v - u ∈ Icc 0 (C * exp C * D * t) := by
  have hD := hu.1.trans hu.2
  have hp := hs.2.trans (mul_le_of_le_one_right hc ht.2)
  have hh : exp s - 1 ≤ C * t * exp C :=
    (Gap.exponential_error s).trans (mul_le_mul hs.2 (exp_le_exp.mpr hp)
      (exp_pos _).le (mul_nonneg hc ht.1))
  refine ⟨sub_nonneg.mpr hv.1,?_⟩
  calc
    _ ≤ exp s * u - u := sub_le_sub hv.2 le_rfl
    _ = (exp s - 1) * u := by ring
    _ ≤ C * t * exp C * D :=
      mul_le_mul hh hu.2 hu.1 (mul_nonneg (mul_nonneg hc ht.1) (exp_pos _).le)
    _ = _ := by ring

end StableHeat.Mix

#print axioms StableHeat.Mix.modified_bounds
#print axioms StableHeat.Mix.modified_error

