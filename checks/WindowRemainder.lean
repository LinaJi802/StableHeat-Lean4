import checks.WindowInMeasure
import checks.TailProjection

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open StableHeat.SPDE StableHeat.Poisson StableHeat.Counting StableHeat.Joint
open StableHeat.SPDE.Dynkin StableHeat.Levy
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d T s t v r h δ ε k c b x y z L : ℝ} {μ : SPDE.State} {u : SPDE.Density Ω}
  {R : Rain a P ℱ} {N : Noise a P ℱ} {F : Poisson.Field Ω} {E B : Set Ω} {w : Ω}
  {τ : Ω → ℝ} {X Y U V : Ω → ℝ} {I J K M : ℝ → Ω → ℝ} {φ : ℝ → ℝ}
variable [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
lemma window_complement (R : Rain a P ℱ) (d μ n) :
    remainderField R d μ n = missing a d (fun x => 1 - winTest n x) (R.field d μ) := by
  funext w p
  simp only [remainderField,bare,Pi.sub_apply,unweight_missing,sub_mul]

lemma window_inside (n) (z : ℝ × ℝ) (hz : z ∈ box n) : winTest n z.2 = 1 :=
  SPDE.cutoff_one (by positivity) ((abs_le.mpr ⟨hz.2.1.le,hz.2.2⟩).trans
    (le_add_of_nonneg_right zero_le_one))

lemma window_outside (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (μ : SPDE.State) (T n) (w : Ω) (z : ℝ × ℝ) (hz : z ∈ band T) :
    markSquare a (remainderField R d μ n) w z ≤
      ENNReal.ofReal (Cut.err a d) * (box n)ᶜ.indicator
        (fun q => ENNReal.ofReal |padded T (R.field d μ) w q|) z := by
  have hp : 0 ≤ Joint.panel (R.field d μ) w z := (R.regular ha hd μ).nonneg _ _ _
  have hk := Cut.err_pos ha hd
  rw [window_complement,missing_exact ha hd _ w hp]
  by_cases hb : z ∈ box n
  · simp [window_inside n z hb]
  rw [indicator_of_mem (mem_compl hb),padded,indicator_of_mem hz,abs_of_nonneg hp,
    ← ENNReal.ofReal_mul hk.le,mul_comm (Cut.err a d)]
  have hx := win_bounds n z.2
  exact ENNReal.ofReal_le_ofReal
    (mul_le_of_le_one_left (mul_nonneg hp hk.le) (by nlinarith [hx.1,hx.2]))

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.window_complement
#print axioms Manuscript.Mesh.window_inside
#print axioms Manuscript.Mesh.window_outside

