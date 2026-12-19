import checks.CappedExit

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson Growth.Sampling.Quadratic
variable {Ω : Type*} {X Y : SPDE.Path Ω} {r s T : ℝ} {n : ℕ} {w : Ω}

lemma mass_below (hx : Cad (fun t => X t w)) (hy : Cad (fun t => Y t w))
    (hs : s ∈ Ico 0 (capTime X Y T n w)) : jointMass X Y s w ≤ (n:ℝ) := by
  by_contra! he
  have h : (s : WithTop ℝ) < min (T : WithTop ℝ) (massExit X Y n w) := by
    rw [← exit_exact hx hy, ← cap_coe]
    exact WithTop.coe_lt_coe.mpr hs.2
  exact (lt_min_iff.mp h).2.not_ge (csInf_le (exceed_lower _ _ _ _) ⟨s,rfl,hs.1,he⟩)

theorem prior_bound (hx : Cad (fun t => X t w)) (hy : Cad (fun t => Y t w))
    (hs : s ∈ Ioc 0 (capTime X Y T n w)) :
    mass (Paper.prior X w s) + mass (Paper.prior Y w s) ≤ (n:ℝ) := by
  apply le_of_tendsto (((mass_cont.tendsto _).comp (hx.tendsto_nhdsLT_leftLim s)).add
    ((mass_cont.tendsto _).comp (hy.tendsto_nhdsLT_leftLim s)))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (le_mem_nhds hs.1)] with r hr h0
  simp only [comp_apply,max_eq_left (show 0 ≤ r from h0)]
  exact mass_below hx hy (n := n) (T := T) ⟨h0,(show r < s from hr).trans_le hs.2⟩

theorem either_prior (hx : Cad (fun t => X t w)) (hy : Cad (fun t => Y t w))
    (hs : s ∈ Ioc 0 (capTime X Y T n w)) {Q : SPDE.Path Ω} (hq : Q = X ∨ Q = Y) :
    mass (Paper.prior Q w s) ≤ (n:ℝ) := by
  have hi := prior_bound hx hy hs
  rcases hq with rfl|rfl
  · exact (le_add_of_nonneg_right (mass_nn _)).trans hi
  exact (le_add_of_nonneg_left (mass_nn _)).trans hi

def massCost (Q : SPDE.Path Ω) (σ : Ω → ℝ) (w : Ω) := ∫ r in Ioc 0 (σ w), mass (Q r w)

theorem cost_cap (hx : Cad (fun t => X t w)) (hy : Cad (fun t => Y t w))
    (hT : 0 ≤ T) (n : ℕ) {Q : SPDE.Path Ω} (hq : Q = X ∨ Q = Y) :
    massCost Q (capTime X Y T n) w ≤ (n:ℝ)*capTime X Y T n w := by
  have hc : Cad (fun t => Q t w) := hq.elim (by rintro rfl; exact hx) (by rintro rfl; exact hy)
  let σ := capTime X Y T n w
  have hh (r) (hr : r ∈ Ioo (0:ℝ) σ) : mass (Q r w) ≤ (n:ℝ) := by
    have hi := mass_below hx hy (T := T) (n := n) (s := r) ⟨hr.1.le,hr.2⟩
    rcases hq with rfl|rfl
    · exact (le_add_of_nonneg_right (mass_nn _)).trans hi
    exact (le_add_of_nonneg_left (mass_nn _)).trans hi
  unfold massCost
  rw [integral_Ioc_eq_integral_Ioo]
  apply (setIntegral_mono_on ((hc.integrable mass_cont (s := 0) le_rfl σ).mono_set
    Ioo_subset_Ioc_self) (integrableOn_const (by finiteness)) measurableSet_Ioo hh).trans_eq
  have hp := (cap_range hT X Y n w).1
  simp only [setIntegral_const,Real.volume_real_Ioo,sub_zero,smul_eq_mul]
  simp [σ,max_eq_left hp,mul_comm]

end Details

end Manuscript

#print axioms Manuscript.Details.mass_below
#print axioms Manuscript.Details.prior_bound
#print axioms Manuscript.Details.either_prior
#print axioms Manuscript.Details.cost_cap

