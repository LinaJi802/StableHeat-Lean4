import checks.NormalizedSmoothing

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace LinearEstimate
open StableHeat StableHeat.Heat StableHeat.Form StableHeat.Smoothing
open scoped ContDiff
variable {a b l r s t x y d c h T H L B C D R η ε : ℝ} {f g w φ ψ : ℝ → ℝ} {u v k : SpaceTime}
open StableHeat.Gap (renorm toll)
open StableHeat.Mix (resetTime SpatialDerivative SmoothStart linearSource)

lemma Perturbed.initial (V : Perturbed a L v) (hw : Width d D v) : Initial (v 1) := by
  have hc : Continuous (v 1) :=
    V.heat.cont.comp_continuous (f := fun x => (1,x)) (by fun_prop)
      (fun x => by simp)
  obtain ⟨B,hB⟩ := V.bounded 1 le_rfl
  exact ⟨⟨BB.of_nonneg hc.measurable (V.nn 1 le_rfl) (hB _ ⟨le_rfl,le_rfl⟩),V.nn 1 le_rfl⟩,
    hc,d,hw.range,D,hw.nonneg,hw.initial⟩

/-- The actual equality solution has the same initial datum as v. -/
structure Comparison (a L d D B r : ℝ) (v u : SpaceTime) : Prop where
  evolve : Evolution a L (v 1) u
  start : flow u 1 = v 1
  above : ∀ t ≥ 1, ∀ x, v t x ≤ flow u t x
  width : Width d D (flow u)
  dt : ∀ l > 0, ∀ x, HasDerivAt (fun z => conjugated a u z x)
      ((1/(a-1)-1/2)*conjugated a u l x - Details.killed a (conjugated a u l) x +
        correction a L l x * conjugated a u l x) l
  error : IntegrableOn (maximum a L) (Ioi 0)
  decay : ∀ l ≥ 0, MemLp (conjugated a u l) 2 m ∧
      √(normSq (conjugated a u l)) ≤
        tailFactor d * (exp (B/r)*D) * exp (-ρ a (Lambda a)*l)

theorem Perturbed.comparison (V : Perturbed a L v) (S : Setup a L)
    (hw : Width d D v) (e : ErrorControl a L B r) : ∃ u, Comparison a L d D B r v u := by
  have hi := V.initial hw
  obtain ⟨u,U⟩ := S.evolve hi.data
  have hf : flow u 1 = v 1 := by rw [flow,sub_self,U.initial]
  have hv : Width d D (flow u) := ⟨hw.range,hw.nonneg,fun x => by rw [hf];exact hw.initial x⟩
  exact ⟨u,U,hf,fun _ ht => U.compare S hi V (fun _ => le_rfl) ht,hv,
    fun _ hl => U.generator S hi hl,S.integrable,
    fun _ hl => (U.subsolution S hi).gaussian_decay e S.ha hv hl⟩

theorem Comparison.bound (M : Comparison a L d D B r v u) (V : Perturbed a L v)
    (S : Setup a L) (hw : Width d D v) (e : ErrorControl a L B r)
    (ht : 1 ≤ t) (x) :
    v t x ≤ (unitFactor a d * exp (B/r)) * D * t^(-(Lambda a+1/2)) := by
  let U := (M.evolve.subsolution S (V.initial hw)).free S
  have h := M.width.enlarge (le_mul_of_one_le_left hw.nonneg
    (one_le_exp_iff.mpr (div_nonneg e.coefficient.le e.rate.le)))
  refine (M.above _ ht x).trans ?_
  have hp := zero_lt_one.trans_le ht
  rw [mul_assoc (unitFactor _ _) _ D,rpow_neg hp.le,← div_eq_mul_inv,
    le_div_iff₀ (rpow_pos_of_pos hp _)]
  rcases le_total t (exp 1) with h'|h'
  · exact U.early S.ha h ht h' x
  exact U.close_late h (fun l hl => (M.decay l hl).2) h' x

end LinearEstimate

end Manuscript

#print axioms Manuscript.LinearEstimate.Perturbed.initial
#print axioms Manuscript.LinearEstimate.Comparison
#print axioms Manuscript.LinearEstimate.Perturbed.comparison
#print axioms Manuscript.LinearEstimate.Comparison.bound

