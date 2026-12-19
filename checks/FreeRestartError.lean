import checks.PointSmoothing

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

variable {Q R₀ u : SpaceTime}

lemma dominated_cap (H : Cap a R₀ c) (hQ : Free Q)
    (he : ∀ t > 0, ∀ x, Q t x ≤ R₀ t 0) : Cap a Q c := by
  refine ⟨H.expnt,hQ,H.pos,fun t ht x => le_trans ?_ (H.cap t ht 0)⟩
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow (hQ.nonneg _ ht _) (he _ ht _)
    (sub_nonneg.mpr H.expnt.1.le)) (zero_le_one.trans H.expnt.1.le)

lemma restart_error (H : Cap a Q c) (hu : Mild a Q u)
    (hd : 0 < d) (ht : d < t) (x) :
    dist (functionV a (Q d) (t-d) x) (u t x) ≤ (E c d-1)*Q t x := by
  have hQ : Data (Q d) := ⟨H.free.bb hd,H.free.nonneg _ hd⟩
  have h₁ : Data (u d) := ⟨hu.within.bb H.free hd,hu.nn _ hd⟩
  have hg : 0 ≤ E c d-1 :=
    sub_nonneg.mpr (by rw [← E_zero c]; exact E_mono H.pos hd.le)
  have he (y) : |Q d y - u d y| ≤ (E c d-1)*Q d y := by
    have hl := hu.within.le d hd y
    rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hl hg)
    linarith only [H.lower hu hd y]
  have h := (hQ.distance h₁ H.expnt (t-d) x).trans
    (P_mono (hQ.toBB.sub h₁.toBB).norm (hQ.toBB.scale _) he (t-d) x)
  rw [flow H.expnt H.free hu hd (h₁.mild H.expnt) (sub_pos.mpr ht),
    sub_add_cancel,P_scale,H.free.advance hd ht.le] at h
  rw [Real.dist_eq]
  exact h

lemma common_envelope (I : Input a L f) :
    ∃ B : ℝ, 0 ≤ B ∧ Free (fun t x => point L t x + B) ∧
      (∀ t > 0, ∀ x, input L f t x ≤ point L t 0 + B) ∧
      ∀ η > 0, ∀ t > 0, ∀ x, datum (smoothed L η f) t x ≤ point L t 0 + B := by
  obtain ⟨B,hB⟩ := I.hf.bound
  have hb := (abs_nonneg _).trans (hB 0)
  refine ⟨B,hb,(Free.of_point I.hL).add (Free.constant hb),?_,?_⟩
  · intro t ht x
    refine add_le_add (le_trans (point_est I.hL ht le_rfl x) ?_)
      ((le_abs_self _).trans (P_bound hB _ _))
    simp [point,K]
  intro η hη t ht x
  rw [smoothed_free I.hL hη I.hf ht.le x]
  refine add_le_add (le_trans (point_est I.hL ht (le_add_of_nonneg_right hη.le) x) ?_)
    ((le_abs_self _).trans (P_bound hB _ _))
  simp [point,K]

end Details

end Manuscript

#print axioms Manuscript.Details.dominated_cap
#print axioms Manuscript.Details.restart_error
#print axioms Manuscript.Details.common_envelope

