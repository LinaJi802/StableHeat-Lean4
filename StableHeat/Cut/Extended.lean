import StableHeat.Cut.Branch
import StableHeat.Cloud.Past
import StableHeat.End.Contraction

/-! Nonnegative extended coefficients for the monotone construction.
They will be proved finite at the marks and at all positive times. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE SPDE.Dynkin Levy Cloud
open scoped ENNReal
variable {a d z : ℝ} {u v : ℝ≥0∞}

def jump (a d z : ℝ) (u : ℝ≥0∞) := u^(1/a)*ENNReal.ofReal z - ENNReal.ofReal d
lemma jump_mono (ha : 0 < a) (d z) (hu : u ≤ v) : jump a d z u ≤ jump a d z v :=
  tsub_le_tsub_right (mul_le_mul_left (ENNReal.rpow_le_rpow hu (one_div_pos.mpr ha).le) _) _

lemma jump_sup (ha : 0 < a) (d z) (f : ℕ → ℝ≥0∞) :
    jump a d z (⨆ n, f n) = ⨆ n, jump a d z (f n) := by
  refine le_antisymm ?_ (iSup_le fun n => jump_mono ha d z (le_iSup f n))
  rw [jump,ENNReal.iSup_rpow_of_pos (one_div_pos.mpr ha),ENNReal.iSup_mul,tsub_le_iff_right]
  exact iSup_le fun n => tsub_le_iff_right.mp (le_iSup (fun n => jump a d z (f n)) n)

lemma jump_real (ha : 0 < a) (hd : 0 ≤ d) (_hz : 0 ≤ z) (hu : u ≠ ∞) :
    jump a d z u = ENNReal.ofReal (J a d u.toReal z) := by
  rw [jump,J,root,ENNReal.ofReal_max,ENNReal.ofReal_zero,max_eq_left (show (0:ℝ≥0∞) ≤ _ from bot_le),
    ENNReal.ofReal_sub _ hd,ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (one_div_pos.mpr ha).le,
    ENNReal.ofReal_toReal hu]

lemma jump_mean (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hu : u ≠ ∞) :
    (∫⁻ z, jump a d z u ∂nu a) = ENNReal.ofReal (kill a d)*u := by
  refine (lintegral_congr_ae ((ae_pos a).mono fun _ hz =>
    jump_real (zero_lt_one.trans ha.1) hd.le hz.le hu)).trans ?_
  rw [mean ha hd ENNReal.toReal_nonneg,ENNReal.ofReal_mul (kill_pos ha hd).le,
    ENNReal.ofReal_toReal hu]

lemma jump_count (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hu : u ≠ ∞) :
    nu a {z | 0 < jump a d z u} = ENNReal.ofReal (count a d)*u := by
  refine (measure_congr ?_).trans ((effective ha hd (x := u.toReal) ENNReal.toReal_nonneg).trans ?_)
  · filter_upwards [ae_pos a] with z hz
    simp only [jump_real (zero_lt_one.trans ha.1) hd.le hz.le hu,
      ENNReal.ofReal_pos]
  rw [ENNReal.ofReal_mul (count_pos ha hd).le,ENNReal.ofReal_toReal hu]

lemma mjump {S : Type*} [MeasurableSpace S] {u : S → ℝ≥0∞} {z : S → ℝ}
    (a d) (hz : Measurable z) (hu : Measurable u) :
    Measurable (fun s => jump a d (z s) (u s)) := by
  unfold jump
  fun_prop

end StableHeat.Cut
