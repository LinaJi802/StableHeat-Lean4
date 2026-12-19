import StableHeat.Shooting.Energy

/-! Uniqueness of the even positive Gaussian profile. -/
noncomputable section
namespace StableHeat.Profile
open Set Real Filter Topology

variable {a : ℝ} (P Q : Profile a)
lemma continuous_w : Continuous P.w :=
  continuous_iff_continuousAt.mpr fun x => (P.dw x).continuousAt

lemma continuous_W : Continuous P.W := continuous_const.mul P.continuous_w

lemma continuous_U : Continuous P.U :=
  continuous_iff_continuousAt.mpr fun x => (P.dU x).continuousAt

lemma compare (h : Q.w 0 ≤ P.w 0) {t : ℝ} (ht : 0 ≤ t) :
    Q.w t ≤ P.w t ∧ Q.U t ≤ P.U t ∧ (Q.w 0 < P.w 0 → Q.w t < P.w t) := by
  have all := cooperative (f := fun x => P.w x-Q.w x)
    (g := fun x => P.U x-Q.U x)
    (A := fun x => (a-1)*(P.U x-x)) (B := fun x => (a-1)*Q.w x)
    (C := fun _ => 2) (D := fun x => x-P.U x-Q.U x) ht
    (fun x _ => ((P.dw x).sub (Q.dw x)).hasDerivWithinAt.congr_deriv (by ring))
    (fun x _ => ((P.dU x).sub (Q.dU x)).hasDerivWithinAt.congr_deriv (by ring))
    (sub_nonneg.mpr h) (by simp)
    (fun x _ => mul_nonneg (sub_pos.mpr P.range_a.1).le (Q.w_pos x).le)
    (fun _ _ => by norm_num)
    ((continuous_const.mul (P.continuous_U.sub continuous_id)).continuousOn)
    ((continuous_const.mul Q.continuous_w).continuousOn) continuousOn_const
    (((continuous_id.sub P.continuous_U).sub Q.continuous_U).continuousOn)
    t (right_mem_Icc.mpr ht)
  simpa [sub_nonneg,sub_pos] using all

lemma w0_le_other : P.w 0 ≤ Q.w 0 := by
  by_contra! h
  have bad := P.baseMode.lt Q.baseMode (fun x hx => (P.compare Q h.le hx).2.2 h)
  exact lt_irrefl _ bad

theorem unique_w {t : ℝ} (ht : 0 ≤ t) : P.w t = Q.w t :=
  (Q.compare P (P.w0_le_other Q) ht).1.antisymm (P.compare Q (Q.w0_le_other P) ht).1

theorem unique_F {t : ℝ} (ht : 0 ≤ t) : P.F t = Q.F t := by
  exact (rpow_left_inj (P.pos t).le (Q.pos t).le (sub_pos.mpr P.range_a.1).ne').mp
    (P.unique_w Q ht)

theorem unique_even (hp : Function.Even P.F) (hq : Function.Even Q.F) : P.F = Q.F := by
  funext t
  rcases le_total 0 t with h | h
  · exact P.unique_F Q h
  · rw [← hp t, ← hq t]
    exact P.unique_F Q (neg_nonneg.mpr h)

end StableHeat.Profile
