import checks.PaymentJoint

noncomputable section
namespace StableHeat.Physical
open Set Real Filter Topology MeasureTheory SPDE Heat Bands Jump
open scoped ENNReal NNReal
variable (q : Tune) {a τ T s t h ε : ℝ} {f g : ℝ → ℝ}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N₀ : Poisson.Noise a P ℱ} {X Y : Path Ω}
  {u v : Density Ω} {μ : State}

open Manuscript.Details
variable {b d x : ℝ}

def shiftScore (ε T : ℝ) (P : Measure Ω) (X Y : Path Ω) (s h) :=
  ∫ x, weightedPay q ε T P X Y s h x ∂spatialWeight

def shiftPrice (ε T : ℝ) (P : Measure Ω) (a : ℝ) (u v : Density Ω) (s h) :=
  ∫ x, weightedIncome q ε T P a u v s h x ∂spatialWeight

lemma shiftScore_zero (P : Measure Ω) (X Y : Path Ω) (s : ℝ) :
    shiftScore q 0 T P X Y s = score q T P X Y s := by
  ext h; simp only [shiftScore,score,weightedPay,pay_zero]

lemma shiftPrice_zero (P : Measure Ω) (u v : Density Ω) (s h : ℝ) :
    shiftPrice q 0 T P a u v s h = priced q T P a u v s h := by
  simp only [shiftPrice,priced,weightedIncome,income_zero]

lemma pay_int (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (hs : s ∈ Icc (0:ℝ) T) (hh : h ∈ Ioc (0:ℝ) 1) (he : 0 ≤ ε) :
    Integrable (weightedPay q ε T P X Y s h) spatialWeight := by
  have hm : Measurable (weightedPay q ε T P X Y s h) :=
    (mratio T measurable_const measurable_id').mul
      (mpay q hx hy hs.1 ε measurable_const measurable_id')
  refine (integrable_const (unitCap T*(Form.Z/√h*(2*mass μ)))).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [weightedPay,Real.norm_eq_abs,abs_mul,abs_of_pos (ratio_pos _ _ _)]
  exact mul_le_mul (ratio_bound ⟨add_nonneg hs.1 hh.1.le,add_le_add hs.2 hh.2⟩ x)
    (pay_abs q hx hy hs.1 hh.1 le_rfl he x) (abs_nonneg _) (unitCap_pos T).le

lemma shiftScore_deriv (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (hs : s ∈ Icc (0:ℝ) T) (hh : h ∈ Ioo (0:ℝ) 1) (he : 0 ≤ ε) :
    HasDerivAt (shiftScore q ε T P X Y s)
      (∫ x, deriv (fun r => weightedPay q ε T P X Y s r x) h ∂spatialWeight) h := by
  let F := weightedPay q ε T P X Y s
  have hm (r) : Measurable (F r) :=
    (mratio T measurable_const measurable_id').mul
      (mpay q hx hy hs.1 ε measurable_const measurable_id')
  exact (integrate_derivative (F := F) (Ioo_mem_nhds (half_lt_self hh.1) hh.2)
    (fun z _ => (hm z).aestronglyMeasurable) (pay_int q hx hy hs ⟨hh.1,hh.2.le⟩ he)
    (integrable_const (scoreCapAt T h μ)) (ae_of_all _ fun x _ hz =>
      weightedPay_cap q hx hy hs hh hz he x)).2.1

end StableHeat.Physical

#print axioms StableHeat.Physical.shiftScore_zero
#print axioms StableHeat.Physical.shiftPrice_zero
#print axioms StableHeat.Physical.pay_int
#print axioms StableHeat.Physical.shiftScore_deriv

