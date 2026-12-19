import checks.IntegratedRate
import Mathlib.Analysis.Normed.Group.Tannery

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Function
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D δ : ℝ} {f g : ℝ → ℝ} {u v F G V : SpaceTime}
  {A b : ℝ → ℝ} {i j n : ℕ}

/-- One insertion of a potential in the heat equation. -/
def insertPotential (V u : SpaceTime) (t x : ℝ) := -(V t x * u t x)

def insertion (V u : SpaceTime) : ℕ → SpaceTime :=
  Nat.rec (motive := fun _ => SpaceTime) u (fun _ f => Heat.J (insertPotential V f))

structure Majorized (V : SpaceTime) (b : ℝ → ℝ) : Prop where
  meas : Measurable (uncurry V)
  bound : ∀ s > 0, ∀ x, |V s x| ≤ b s

lemma Majorized.insert_bound (hv : Majorized V b)
    (hu : Control u K A) : Control (insertPotential V u) K (fun s => A s * b s) := by
  refine ⟨(hv.meas.mul hu.meas).neg,fun s hs x => ?_⟩
  rw [insertPotential,abs_neg,abs_mul,mul_comm (A s),mul_assoc]
  exact mul_le_mul (hv.bound _ hs x) (hu.bound _ hs x)
    (abs_nonneg _) ((abs_nonneg _).trans (hv.bound _ hs x))

lemma within_control (hu : Within K u) (A : ℝ → ℝ) : Control u K (portion A 0) := by
  refine ⟨hu.meas,fun s hs x => ?_⟩
  simpa [portion,abs_of_nonneg (hu.nn s hs x)] using hu.le s hs x

lemma Majorized.each (hv : Majorized V b) (h : Budget A b) (hu : Within K u)
    (n : ℕ) : Control (insertion V u n) K (portion A n) := by
  induction n with
  | zero => exact within_control hu A
  | succ n ih =>
    have he := hv.insert_bound ih
    refine ⟨J_meas he.meas,fun s hs x => ?_⟩
    simpa only [insertion,h.portion_integral n hs] using he.J_bound Free.kernel (h.rate_n n) hs x

lemma portion_sum (A : ℝ → ℝ) (t x : ℝ) :
    HasSum (fun n => portion A n t * K t x) (exp (A t) * K t x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp (A t)).mul_right (K t x)

theorem Majorized.absolute (hv : Majorized V b) (h : Budget A b) (hu : Within K u)
    (ht : 0 < t) (x) :
    Summable (fun n => ‖insertion V u n t x‖) ∧
    (∑' n, |insertion V u n t x|) ≤ exp (∫ s in 0..t, b s) * K t x := by
  have hp := portion_sum A t x
  have hb (n : ℕ) : |insertion V u n t x| ≤ portion A n t * K t x :=
    (hv.each h hu n).bound t ht x
  have hs := Summable.of_nonneg_of_le (fun n => abs_nonneg _) hb hp.summable
  simp only [Real.norm_eq_abs,h.total _ ht]
  exact ⟨hs,hp.tsum_eq ▸ hs.tsum_le_tsum hb hp.summable⟩

end StableHeat.Mix

#print axioms StableHeat.Mix.Majorized.insert_bound
#print axioms StableHeat.Mix.within_control
#print axioms StableHeat.Mix.Majorized.each
#print axioms StableHeat.Mix.portion_sum
#print axioms StableHeat.Mix.Majorized.absolute

