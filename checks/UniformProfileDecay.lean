import checks.PowerComparison

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat
variable {a t T x y c B s h δ : ℝ} {f g : ℝ → ℝ} {n : ℕ}
open Mix
variable {L η d ε R : ℝ}
variable {C M : ℝ} {U V F₀ G₀ : SpaceTime}
open Shooting
variable {b l r : ℝ}

theorem locally_uniform_gaussian (ha : a ∈ Ioo (1:ℝ) 2)
    (hd : d ∈ Ioo (0:ℝ) (1/2)) :
    ∃ C > 0, ∀ᶠ b in 𝓝 a, b ∈ Ioo (1:ℝ) 2 ∧
      ∀ x, StableHeat.F b x ≤ C * exp (-d*x^2) := by
  obtain ⟨l,hl,r,hr,h⟩ := local_order_window ha hd
  have hl' : l ∈ Ioo (1:ℝ) 2 := ⟨hl.1,hl.2.trans ha.2⟩
  obtain ⟨A,hA⟩ := (canonical l hl').log_upper hr.1 hr.2
  refine ⟨exp |A|,exp_pos _,?_⟩
  filter_upwards [h] with b hb
  have hb' : b ∈ Ioo (1:ℝ) 2 := ⟨hl.1.trans hb.1.1,hb.1.2⟩
  refine ⟨hb',fun x => ?_⟩
  have hp : 0 < StableHeat.F b x := by rw [F_eq hb']; exact (canonical b hb').pos _
  rw [← exp_add,← log_le_iff_le_exp hp]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hb'.1)
  refine (compare_log hl' hb' hb.1.1 x).trans ?_
  rw [F_eq hl']
  have h₁ := mul_le_mul_of_nonneg_left (hA x) (sub_nonneg.mpr hl.1.le)
  have h₂ := mul_le_mul_of_nonneg_right hb.2 (sq_nonneg x)
  have h₃ := mul_le_mul_of_nonneg_right (sub_le_sub_right hb.1.1.le (1:ℝ)) (abs_nonneg A)
  have h₄ := mul_le_mul_of_nonneg_left (le_abs_self A) (sub_nonneg.mpr hl.1.le)
  linarith only [h₁,h₂,h₃,h₄]

lemma point_profile_slopes (P : StableHeat.Profile a) (he : Function.Even P.F)
    (x : ℝ) : |deriv P.F x| ≤ |x| * P.F x ∧
      |deriv (deriv P.F) x| ≤ (2*p a+x^2)*P.F x := by
  have hd : deriv P.F = P.D := funext fun t => (P.dF t).deriv
  rw [hd,(P.ode x).deriv,P.pow_eq]
  have hw : P.w x ≤ p a := (le_abs_self _).trans ((P.w_bounded he).bound x |>.trans P.w0_le)
  have h₁ := mul_le_mul_of_nonneg_right hw (P.pos x).le
  have h₂ := mul_pos (P.w_pos x) (P.pos x)
  have h₃ := mul_le_mul_of_nonneg_left (P.D_bound he x) (abs_nonneg x)
  rw [← abs_mul,← mul_assoc,← sq,sq_abs] at h₃
  have h₄ := mul_pos (zero_lt_one.trans (one_lt_p P.range_a)) (P.pos x)
  refine ⟨P.D_bound he x,abs_le.mpr ?_⟩
  constructor <;> linarith only [h₁,h₂,h₄,(abs_le.mp h₃).1,(abs_le.mp h₃).2]

end Details

end Manuscript

#print axioms Manuscript.Details.locally_uniform_gaussian
#print axioms Manuscript.Details.point_profile_slopes

