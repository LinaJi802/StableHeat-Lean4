import checks.RiseEndpoint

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
open Growth.SourceStop

lemma balance_integral (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hi : IntegralOn R.toNoise (bare R d μ) 3 I)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) (hv : 0 ≤ v) (E : Set Ω) :
    (∫ w in E, balance R d μ I s t v w ∂P) =
      (∫ w in E, (I (min v t) w - I (min v s) w)^2 ∂P) -
        Cut.err a d * (min v t - min v s) * ∫ w in E, wealth R d μ (min v t) w ∂P := by
  unfold balance
  rw [integral_sub (rise_lp ha hd hi hs hst ht hv).integrable_sq.integrableOn
    ((wealth_int R ha hd μ (le_min hv (hs.trans hst))).const_mul _).integrableOn,integral_const_mul]
  rfl

lemma balance_at_one (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hi : IntegralOn R.toNoise (bare R d μ) 3 I)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) (he : MeasurableSet[ℱ s] E) :
    (∫ w in E, balance R d μ I s t 1 w ∂P) = 0 := by
  rw [balance_integral ha hd hi hs hst ht zero_le_one,min_eq_right ht,
    min_eq_right (hst.trans ht),bare_second ha hd hi hs hst (ht.trans (by norm_num)) he,
    wealth_project R ha hd μ hs hst he,sub_self]

lemma balance_project (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hi : IntegralOn R.toNoise (bare R d μ) 3 I)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) (hv : 0 ≤ v) (he : MeasurableSet[ℱ v] E) :
    (∫ w in E, balance R d μ I s t v w ∂P) =
      ∫ w in E, balance R d μ I s t 1 w ∂P := by
  rcases le_total v s with h|h
  · rw [balance_at_one ha hd hi hs hst ht (ℱ.mono h _ he)]
    simp [balance,rise,min_eq_left (h.trans hst),min_eq_left h]
  rw [balance_integral ha hd hi hs hst ht hv,
    balance_integral ha hd hi hs hst ht zero_le_one,
    min_eq_right ht,min_eq_right (hst.trans ht),min_eq_right h]
  rcases le_total v t with h'|h'
  · rw [min_eq_left h',expansion ha hd hi hs h h' ht he,
      wealth_project R ha hd μ hv h' he]
    ring
  rw [min_eq_right h']

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.balance_integral
#print axioms Manuscript.Mesh.balance_at_one
#print axioms Manuscript.Mesh.balance_project

