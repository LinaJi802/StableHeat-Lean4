import checks.SlopeComparisonLemma
import checks.TruncatedQuotient
import checks.PositiveGroundPairing

noncomputable section
namespace Manuscript.Enclosure
open Real Set Filter Topology MeasureTheory Function StableHeat StableHeat.Form
open scoped ENNReal NNReal
variable {a b c x t l : ℝ} {f g u v V W : ℝ → ℝ}

open Manuscript.Details
variable (S : Shot a b) (P : StableHeat.Profile a)

lemma trial_lower (hb : 0 < b) (h : S.GoodLower) :
    ∀ x ∈ Icc (0:ℝ) 10, a*S.w x < P.W x :=
  read_slope P.range_a.1 (true_pair P 10) (shot_pair S)
    (P.w_pos 0) (S.init_w.symm ▸ hb) (by norm_num)
    (h.1.trans_le (strip_by_sign P (by norm_num : (0:ℝ) ≤ 10)).1)

lemma trial_upper (ha : 19/10 < a) (hb : 0 < b) (h : S.GoodUpper) :
    ∀ x ∈ Icc (0:ℝ) 10, P.W x < a*S.w x :=
  read_slope P.range_a.1 (shot_pair S) (true_pair P 10)
    (S.init_w.symm ▸ hb) (P.w_pos 0) (by norm_num)
    ((ten_by_decay P ha).trans h.1)

lemma trial_W : ContinuousOn (fun x => a*S.w x) (Icc 0 10) :=
  continuousOn_const.mul (fun x hx => (S.dw x hx).continuousWithinAt)

def continued : Patch where
  b := 10
  hb := by norm_num
  c := S.g 10 / 99
  g := S.g
  v := S.v
  V := fun x => a*S.w x
  eqn := S.ode
  hV := trial_W S
  g₀ := S.init_g
  v₀ := S.init_v
  splice := by norm_num [poly]

def stopped (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 10) (he : S.g x = 0) : Patch where
  b := x
  hb := hx.1
  c := 0
  g := S.g
  v := S.v
  V := fun z => a*S.w z
  eqn := S.ode.mono (Icc_subset_Icc_right hx.2)
  hV := (trial_W S).mono (Icc_subset_Icc_right hx.2)
  g₀ := S.init_g
  v₀ := S.init_v
  splice := by rw [he,zero_mul]

theorem first_zero (h : S.GoodUpper) :
    ∃ z ∈ Ioo (0:ℝ) 10, S.g z = 0 ∧ ∀ t ∈ Ico 0 z, 0 < S.g t := by
  obtain ⟨z,hz,he,hp⟩ := first_cross (by norm_num : (0:ℝ) < 10)
    S.ode.continuous (by rw [S.init_g]; norm_num) h.2.le
  exact ⟨z,⟨hz.1,hz.2.lt_of_ne (by rintro rfl; exact h.2.ne he)⟩,he,hp⟩

end Manuscript.Enclosure

#print axioms Manuscript.Enclosure.trial_lower
#print axioms Manuscript.Enclosure.trial_upper
#print axioms Manuscript.Enclosure.trial_W
#print axioms Manuscript.Enclosure.continued
#print axioms Manuscript.Enclosure.stopped
#print axioms Manuscript.Enclosure.first_zero
