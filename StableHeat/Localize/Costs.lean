import StableHeat.Localize.Response

/-! Integrated perturbations and endpoint costs of deleting a test. -/
noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Shooting
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D : ℝ} {u v F G V W : SpaceTime} {f g : ℝ → ℝ}


variable {R : ℝ}

lemma loss (hd : 0 ≤ D) (hu : 0 ≤ x) (_hv : 0 ≤ y) (he : x ≤ exp D * y + C)
    (hc : 0 ≤ C) : x-y ≤ D*x + C := by
  have h₁ := mul_le_mul_of_nonneg_left he (exp_pos (-D)).le
  rw [mul_add,← mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul] at h₁
  linarith only [h₁,mul_le_mul_of_nonneg_right (add_one_le_exp (-D)) hu,
    mul_le_of_le_one_left hc (exp_le_one_iff.mpr (neg_nonpos.mpr hd))]

lemma loss' (hd : 0 ≤ D) (hu : 0 ≤ x) (hv : 0 ≤ y) (he : x ≤ exp D * y) : x-y ≤ D*x := by
  simpa using loss hd hu hv (C := 0) (by simpa using he) le_rfl

namespace Hit
variable (H : Hit a ε δ)
include H

lemma before (hf : Data f) (J : Local a R L h g) (hs : 0 < s) (_hst : s ≤ t) :
    Cost s t (hazard a ε δ f) (hazard a ε δ (fun y => f y+g y)) (a*L^(a-1)*(t/h)) := by
  have hp := zero_lt_one.trans H.ha.1
  have hh := J.hh
  have hL := J.hL
  refine (Cost.flat (fun _ hr => early H hf J (hs.trans_le hr.1))).mono ?_
  rw [div_mul_eq_mul_div,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (sub_le_self t hs.le) hh.le) (by positivity)

lemma initial (hf : Data f) (J : Local a R L h g) (ht : 0 < t) (x) :
    flow a ε δ f t x ≤ exp (a*L^(a-1)*(t/h)) * flow a ε δ (fun y => f y + g y) t x := by
  have h := (H.inputF hf).compare ((H.inputF hf).plus J.hg) H.pos ht
    (fun _ hs => H.before hf J hs.1 hs.2) x
  rw [flow,flow,mul_left_comm (exp _)]
  exact mul_le_mul_of_nonneg_left h (rpow_nonneg H.small.1.le _)

lemma later (hf : Data f) (hg : Data g) (hs : 0 < s) (hst : s ≤ t)
    (h₀ : ∀ y, flow a ε δ f s y ≤ exp C * flow a ε δ (fun z => f z+g z) s y)
    (h : Cost s t (hazard a ε δ f) (hazard a ε δ (fun z => f z+g z)) D) (x) :
    flow a ε δ f t x ≤ exp (C+D)*flow a ε δ (fun z => f z+g z) t x := by
  rw [add_comm,exp_add,mul_assoc]
  exact (H.killed hf hs hst).compare ((H.killed (hf.add hg) hs hst).scale hs (exp C)) hs hst
    (H.rate hf hs _) (fun _ hr y => mul_nonneg (exp_pos _).le
      (H.nn (hf.add hg) (hs.trans_le hr.1) _)) h₀ h x

end Hit

namespace Model
variable (M : Model a)

def lateFee (R) := M.lateC R / θ a

lemma lateFee_pos (hr : 1 ≤ R) : 0 < M.lateFee R :=
  div_pos (M.late_pos hr) (theta_range M.ha).1

lemma after (H : Hit a ε δ) (hf : Data f) (J : Local a R L h g)
    (hh : ε ≤ h) (hs : 0 < s) (hst : s ≤ t) :
    Cost s t (hazard a ε δ f) (hazard a ε δ (fun y => f y+g y))
      (M.lateFee R * L^(a-1)*(h/s)^θ a) := by
  have hL := J.hL
  have hc := M.late_pos J.hR
  rw [lateFee,div_mul_eq_mul_div]
  exact tail_cost hs hst (by positivity) (theta_range M.ha).1 J.hh
    (fun r hr => M.late H hh hf J (hs.trans_le hr.1))

lemma whole (H : Hit a ε δ) (hf : Data f) (J : Local a R L h g)
    (hh : ε ≤ h) (ht : h ≤ t) (x) :
    flow a ε δ f t x ≤ exp ((a+M.lateFee R)*L^(a-1)) *
      flow a ε δ (fun y => f y + g y) t x := by
  have he := H.later hf J.hg J.hh ht (H.initial hf J J.hh) (M.after H hf J hh J.hh ht) x
  simpa only [div_self J.hh.ne',one_rpow,mul_one,add_mul] using he

lemma through (H : Hit a ε δ) (hf : Data f) (J : Local a R L h g)
    (hh : ε ≤ h) (ht : h ≤ t) (x) :
    flow a ε δ f t x - flow a ε δ (fun y => f y + g y) t x ≤
    (a+M.lateFee R)*L^(a-1)*flow a ε δ f t x := by
  have hp := zero_lt_one.trans M.ha.1
  have ht' := J.hh.trans_le ht
  have hL := J.hL
  have hc := M.lateFee_pos J.hR
  exact loss' (by positivity) (H.nn hf ht' _) (H.nn (hf.add J.hg) ht' _)
    (M.whole H hf J hh ht _)

/-- A propagated additive error plus the integrated change of rate. -/
lemma transfer (hε : 0 < ε) (hs : ε ≤ s) (hst : s ≤ t) (hw : RateOn s t V)
    (h : ∀ r ∈ Icc s t, ∀ y, base a ε r y ≤ V r y)
    (hu : Killed s t V u) (hv : Killed s t W v)
    (hn : ∀ r ∈ Icc s t, ∀ y, 0 ≤ v r y)
    (hD : 0 ≤ D) (hc : Cost s t V W D) (hC : 0 ≤ C)
    (h₀ : ∀ y, u s y - v s y ≤ C * wide (Lambda a) s y) (x) (hx : 0 ≤ u t x) :
    u t x - v t x ≤ D*u t x + M.pay*C*wide (Lambda a) t x := by
  have hp := hε.trans_le hs
  obtain ⟨f,hf,hf',he⟩ := hu.lower.remove hv.seg hp hn (fun _ _ _ => le_rfl) hc
  have he' := M.propagate hε hs hst hw h he hC (by simpa only [hf,one_mul]) x
  have hn' := hn _ (right_mem_Icc.mpr hst) x
  exact loss hD hx hn' (by linarith only [he',mul_le_mul_of_nonneg_right hf' hn'])
    (mul_nonneg (mul_nonneg M.pay_pos.le hC) (bell_pos _ _ (hp.trans_le hst) _).le)

end Model
end StableHeat.Mix
