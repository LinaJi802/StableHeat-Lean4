import checks.TrueGradient
import Mathlib.Analysis.Convex.Function

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Jump
variable {a b c d e h k s t r x y z A D w u v ι : ℝ} (q : Tune)

lemma N_scale (hs : 0 ≤ s) (x b) : N (s*x) (s*b) = s*N x b := by
  rw [N,mul_pow,mul_pow,← mul_add,sqrt_mul (sq_nonneg _),sqrt_sq hs]
  rfl

theorem smooth_convex : ConvexOn ℝ univ (fun p : ℝ × ℝ => smoothAbs p.2 p.1) := by
  refine ⟨convex_univ,?_⟩
  rintro ⟨x,b⟩ _ ⟨y,c⟩ _ s t hs ht _
  change smoothAbs (s*b+t*c) (s*x+t*y) ≤ s*smoothAbs b x + t*smoothAbs c y
  have hu := N_add (s*x) (s*b) (t*y) (t*c)
  rw [N_scale hs,N_scale ht] at hu
  unfold smoothAbs
  linarith only [hu]

lemma width_order (x) (hb : 0 ≤ b) (hbc : b ≤ c) :
    smoothAbs c x ≤ smoothAbs b x ∧ smoothAbs b x - smoothAbs c x ≤ c-b := by
  have hm : N x b ≤ N x c :=
    sqrt_le_sqrt (add_le_add le_rfl (pow_le_pow_left₀ hb hbc 2))
  have hu := N_sub x c x b
  rw [abs_of_nonneg (sub_nonneg.mpr hm),sub_self,
    show N 0 (c-b) = c-b by simp [N,sqrt_sq_eq_abs,abs_of_nonneg (sub_nonneg.mpr hbc)]] at hu
  unfold smoothAbs
  constructor <;> linarith only [hu,hm]

theorem width_monotone (x) : AntitoneOn (fun b => smoothAbs b x) (Ici (0:ℝ)) :=
  fun _ hb _ _ hbc => (width_order x hb hbc).1

theorem width_lipschitz (x) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    |smoothAbs b x-smoothAbs c x| ≤ |b-c| := by
  rcases le_total b c with he|he
  · obtain ⟨h₁,h₂⟩ := width_order x hb he
    rw [abs_of_nonneg (sub_nonneg.mpr h₁),abs_of_nonpos (sub_nonpos.mpr he)]
    linarith
  obtain ⟨h₁,h₂⟩ := width_order x hc he
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h₁),abs_of_nonneg (sub_nonneg.mpr he)]
  exact h₂

end Details

end Manuscript

#print axioms Manuscript.Details.smooth_convex
#print axioms Manuscript.Details.width_monotone
#print axioms Manuscript.Details.width_lipschitz

