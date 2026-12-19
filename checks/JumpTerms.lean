import checks.JumpDirection

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Remainders
open StableHeat
variable {a s τ T h x y D A b δ L r u v z : ℝ} {μ : State} {f g : ℝ → ℝ}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} {N : Ω → Measure Mark} {X Y : Path Ω} {u₀ v₀ : Density Ω}
variable (q : Jump.Tune)

lemma kernel (h x y) : heat h (x-y) = SPDE.heatTest h x y := Statement.kernel_sub h x y

lemma Slice.internal (hf : Slice f) : SPDE.Slice f := ⟨hf.1,hf.2.1,hf.2.2⟩

lemma mainTerm_eq (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h)
    (hf : SPDE.Slice f) (hg : SPDE.Slice g) (x y : ℝ) :
    mainTerm a q.δ q.L h x f g y = q.scalar a h x f g y := by
  rw [mainTerm,coefficient_eq q (zero_lt_one.trans ha.1) (hf.nn y) (hg.nn y),
    kernel,diff_eq,total_eq,Jump.Tune.scalar,Jump.minus,abs_mul,abs_of_pos (Jump.heat_pos hh x y),
    mul_rpow (Jump.heat_pos hh x y).le (abs_nonneg _),mul_assoc]
  rfl

lemma scalar_eq (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h)
    (hf : SPDE.Slice f) (hg : SPDE.Slice g) (x : ℝ) :
    scalar a q.δ q.L h x f g = q.S a h x f g := by
  rw [scalar,total_eq]
  split_ifs with hz
  · exact (q.S_zero ha.1 hh hf hg hz).symm
  exact integral_congr_ae (ae_of_all _ (mainTerm_eq q ha hh hf hg x))

lemma markTerm_eq (a h x : ℝ) (f g : ℝ → ℝ) :
    markTerm a q.δ q.L h x f g = q.charge a h x f g := by
  funext p
  simp only [markTerm,kernel,diff_eq,total_eq]
  rfl

lemma compensator_eq (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h)
    (hf : SPDE.Slice f) (hg : SPDE.Slice g) (x : ℝ) :
    compensator a q.δ q.L h x f g = q.J a h x f g := by
  rw [compensator,total_eq,markTerm_eq,Jump.Tune.J]
  split_ifs with hz
  · rw [integral_congr_ae (q.charge_zero ha.1 hh hf hg hz)]
    simp
  rfl

end Remainders

end Manuscript

#print axioms Manuscript.Remainders.mainTerm_eq
#print axioms Manuscript.Remainders.scalar_eq
#print axioms Manuscript.Remainders.markTerm_eq
#print axioms Manuscript.Remainders.compensator_eq

