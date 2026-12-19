import checks.RankOne
import StableHeat.Factor.Compose

/-! A second proof of (3.13) directly for mild perturbations on real
Gaussian L². The time-dependent operator need only have an integrable
norm majorant. No sign condition on the perturbation is used here. -/
noncomputable section
namespace StableHeat.Gap
open Set Filter Topology Real MeasureTheory Shooting Form Heat Mix
open scoped ENNReal NNReal
variable {a l b c d s t T r ε k D C R I : ℝ} {f g : ℝ → ℝ}
  {Q : Frame a} {u v V : SpaceTime}

open Growth (Gauge Scalar)

lemma negative_exponential : Gauge (fun x => exp (-x)) (fun x => -exp (-x)) := by
  have hu (x : ℝ) (hx : 0 ≤ x) : |exp (-x)| ≤ 1 := by
    rw [abs_of_pos (exp_pos _),exp_le_one_iff]; exact neg_nonpos.mpr hx
  refine ⟨by fun_prop,by fun_prop,fun x _ => ?_,⟨1,zero_le_one,hu⟩,
    ⟨1,zero_le_one,fun x hx => by rw [abs_neg]; exact hu x hx⟩,
    Or.inr fun x _ => neg_nonpos.mpr (exp_pos _).le⟩
  simpa using (hasDerivAt_id' x).neg.exp

lemma integral_gronwall {A : ℝ} (ht : 0 ≤ T) (hi : IntegrableOn g (Ioc 0 T))
    (hn : ∀ t ∈ Ioc 0 T, 0 ≤ g t) (hf : IntegrableOn (fun t => g t * f t) (Ioc 0 T))
    (hb : ∀ t ∈ Ioc 0 T, f t ≤ A + ∫ s in Ioc 0 t, g s * f s) :
    (∫ s in Ioc 0 T, g s * f s) ≤ (exp (∫ s in Ioc 0 T, g s) - 1)*A := by
  let K := fun t => ∫ s in Ioc (0:ℝ) t, g s
  let F := fun t => A + ∫ s in Ioc (0:ℝ) t, g s * f s
  have hK : Scalar 0 T K g := Scalar.primitive hi ht
  have hF : Scalar 0 T F (fun t => g t * f t) := by
    have h := Scalar.primitive hf ht
    refine ⟨(Scalar.const A 0 T).ac.add h.ac,?_⟩
    filter_upwards [h.diff] with r hr
    exact hr.const_add _
  have hk (t) (hh : t ∈ Icc 0 T) : 0 ≤ K t := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact hn r ⟨hr.1,hr.2.trans hh.2⟩
  have he := ((negative_exponential.apply hK ht hk).mul hF).integral ht
  have hu : exp (-K T)*F T - exp (-K 0)*F 0 ≤ 0 := by
    rw [← he]
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    change -exp (-K r)*g r*F r + exp (-K r)*(g r*f r) ≤ 0
    have h₁ : f r ≤ F r := hb _ hr
    linarith only [mul_le_mul_of_nonneg_left h₁ (mul_nonneg (exp_pos (-K r)).le (hn _ hr))]
  have heq : K 0 = 0 := by simp [K]
  have heq' : F 0 = A := by simp [F]
  rw [heq,heq',neg_zero,exp_zero,one_mul,sub_nonpos,exp_neg,inv_mul_le_iff₀ (exp_pos _)] at hu
  unfold F K at hu
  linarith only [hu]

abbrev Operator := GaussianSpace →L[ℝ] GaussianSpace

def stationary (Q : Frame a) (t : ℝ) : Operator :=
  (unperturbed Q (s := 1) zero_lt_one (T := exp (max 0 t))
    (one_le_exp_iff.mpr (le_max_left _ _))).evolution

lemma contracted (Q : Frame a) (t : ℝ) (x : GaussianSpace) : ‖stationary Q t x‖ ≤ ‖x‖ := by
  have he : ‖stationary Q t‖ ≤ 1 := by
    unfold stationary
    exact DominatedFlow.op_norm _ |>.trans_eq exp_zero
  simpa using (stationary Q t).le_of_opNorm_le he x

lemma stationary_projection (Q : Frame a) (ht : 0 ≤ t) :
    ‖stationary Q t - projector Q‖ ≤ exp (-delta a*t) := by
  refine (projection_decay Q zero_lt_one
    (one_le_exp_iff.mpr (le_max_left (0:ℝ) t))).trans_eq ?_
  rw [div_one,log_exp,max_eq_right ht]

/-- The mild equation in log time with arbitrary time-dependent bounded
linear perturbations R. In the multiplication case k(l) can be taken
to be the essential sup norm of the multiplying function. -/
structure Duhamel (Q : Frame a) (T : ℝ) (U R : ℝ → Operator) (k : ℝ → ℝ) : Prop where
  time : 0 ≤ T
  traj : ∀ x, ContinuousOn (fun t => U t x) (Icc 0 T)
  rate : IntegrableOn k (Ioc 0 T)
  bound : ∀ s ∈ Ioc 0 T, ‖R s‖ ≤ k s
  integrable : ∀ t ∈ Icc 0 T, ∀ x,
    IntegrableOn (fun s => stationary Q (t-s) (R s (U s x))) (Ioc 0 t)
  eqn : ∀ t ∈ Icc 0 T, ∀ x, U t x = stationary Q t x -
    ∫ s in Ioc 0 t, stationary Q (t-s) (R s (U s x))

namespace Duhamel
variable {S R : ℝ → Operator} {k : ℝ → ℝ}
variable (H : Duhamel Q T S R k)
include H

lemma nn (s) (hs : s ∈ Ioc 0 T) : 0 ≤ k s :=
  (norm_nonneg _).trans (H.bound s hs)

lemma weighted (x : GaussianSpace) : IntegrableOn (fun t => k t * ‖S t x‖) (Ioc 0 T) := by
  have h := (intervalIntegrable_iff_integrableOn_Ioc_of_le H.time).mpr H.rate
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le H.time).mp
  exact h.mul_continuousOn (by rw [uIcc_of_le H.time]; exact (H.traj x).norm)

lemma distance (ht : t ∈ Icc 0 T) (x) :
    ‖S t x - stationary Q t x‖ ≤ ∫ s in Ioc 0 t, k s * ‖S s x‖ := by
  rw [H.eqn t ht x,sub_right_comm,sub_self,zero_sub,norm_neg]
  apply norm_integral_le_of_norm_le ((H.weighted x).mono_set (Ioc_subset_Ioc_right ht.2))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact (contracted Q (t-s) _).trans
    ((R s).le_of_opNorm_le (H.bound s ⟨hs.1,hs.2.trans ht.2⟩) _)

theorem perturb :
    ‖S T - stationary Q T‖ ≤ exp (∫ s in Ioc 0 T, k s) - 1 := by
  have he : 0 ≤ ∫ s in Ioc (0:ℝ) T, k s := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact H.nn s hs
  refine ContinuousLinearMap.opNorm_le_bound _ (sub_nonneg.mpr (one_le_exp_iff.mpr he)) ?_
  intro x
  refine (H.distance (right_mem_Icc.mpr H.time) x).trans
    (integral_gronwall H.time H.rate H.nn (H.weighted x) ?_)
  intro t ht
  have h := norm_sub_le_norm_sub_add_norm_sub (S t x) (stationary Q t x) 0
  rw [sub_zero,sub_zero] at h
  exact h.trans ((add_le_add (H.distance (Ioc_subset_Icc_self ht) x)
    (contracted Q t x)).trans_eq (add_comm _ _))

theorem rank_one :
    let I := ∫ s in Ioc (0:ℝ) T, k s
    ‖S T - projector Q‖ ≤ exp (-delta a*T) + I * exp I := by
  dsimp only
  rw [add_comm]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (stationary Q T) _).trans
    (add_le_add (H.perturb.trans (exponential_error _)) (stationary_projection Q H.time))

end Duhamel
#print axioms StableHeat.Gap.integral_gronwall
#print axioms StableHeat.Gap.Duhamel.rank_one
end StableHeat.Gap
