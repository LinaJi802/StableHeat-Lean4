import checks.Domination
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Analysis.Normed.Operator.Extend

/-! From a signed heat trajectory to an operator on the Gaussian Hilbert space.
At scale s the initial density corresponding to F is s^(-Λ) p_s F(·/√s).
Bounded continuous tests are dense in the full real Gaussian L² space. -/
noncomputable section
namespace StableHeat.Gap
open Set Filter Topology Real MeasureTheory Shooting Form Heat Mix
open scoped ENNReal NNReal
variable {a l b c d s t T r ε k D C R I : ℝ} {f g : ℝ → ℝ}
  {Q : Frame a} {u v V : SpaceTime}
open scoped BoundedContinuousFunction
variable {F G : ℝ →ᵇ ℝ}

abbrev GaussianSpace := Lp ℝ 2 m
abbrev inclusion : (ℝ →ᵇ ℝ) →ₗ[ℝ] GaussianSpace :=
  (BoundedContinuousFunction.toLp 2 m ℝ).toLinearMap

lemma dense_inclusion : DenseRange inclusion :=
  BoundedContinuousFunction.toLp_denseRange ℝ m ℝ ENNReal.ofNat_ne_top

lemma inclusion_ae (F : ℝ →ᵇ ℝ) : ⇑(inclusion F) =ᵐ[m] F :=
  BoundedContinuousFunction.coeFn_toLp 2 m ℝ F

lemma pairing_ae {U V : GaussianSpace} (h : ⇑U =ᵐ[m] f) (k : ⇑V =ᵐ[m] g) :
    inner ℝ U V = dot f g := by
  rw [L2.inner_def,dot]
  apply integral_congr_ae
  filter_upwards [h,k] with x hx hy
  rw [Real.inner_apply,hx,hy]

lemma norm_ae {U : GaussianSpace} (h : ⇑U =ᵐ[m] f) :
    ‖U‖^2 = normSq f :=
  (real_inner_self_eq_norm_sq _).symm.trans ((pairing_ae h h).trans (dot_self f))

lemma compare_norm {U V : GaussianSpace} (h : ⇑U =ᵐ[m] f) (k : ⇑V =ᵐ[m] g)
    (hc : 0 ≤ C) (he : normSq f ≤ C^2 * normSq g) : ‖U‖ ≤ C * ‖V‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg hc (norm_nonneg _))
  rw [mul_pow,norm_ae h,norm_ae k]
  exact he

def incoming (a s : ℝ) (F : ℝ →ᵇ ℝ) (y : ℝ) :=
  s^(-Lambda a) * K s y * F (y/√s)

lemma incoming_covered (hs : 0 < s) (a) (F : ℝ →ᵇ ℝ) :
    Covered a s (incoming a s F) := by
  have hz := Form.Z_pos
  refine ⟨Form.Z * ‖F‖,by positivity,fun y => ?_⟩
  rw [incoming,abs_mul,abs_of_pos (mul_pos (rpow_pos_of_pos hs _) (K_pos hs _)),K_thin _ hs]
  have hb : |F (y/√s)| ≤ ‖F‖ := by simpa using F.norm_coe_le_norm (y/√s)
  rw [mul_right_comm]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hb hz.le)
    (bell_anti _ hs (by norm_num) _) (bell_pos _ _ hs _).le (by positivity)

lemma incoming_bb (hs : 0 < s) (a) (F : ℝ →ᵇ ℝ) : BB (incoming a s F) := by
  obtain ⟨C,hC,hb⟩ := incoming_covered hs a F
  refine ⟨?_,C * amp (Lambda a) s,fun y =>
    (hb _).trans (mul_le_mul_of_nonneg_left (bell_le _ (by norm_num) hs y) hC)⟩
  have hm := F.continuous.measurable
  unfold incoming K
  fun_prop

lemma gauged_start (hs : 0 < s) (he : u s = incoming a s F) : gauged a u s = F := by
  ext z
  have hp := K_pos hs (√s*z)
  have hn := rpow_pos_of_pos hs (Lambda a)
  rw [gauged,state,renorm,he,incoming,mul_div_cancel_left₀ _ (sqrt_pos_of_pos hs).ne',
    rpow_neg hs.le]
  field_simp

structure DominatedFlow (Q : Frame a) (s T : ℝ) (V : SpaceTime) (D : ℝ) : Prop
    extends Regime s T V where
  cost : Cost s T V (Mix.potential a) D

namespace DominatedFlow
variable (H : DominatedFlow Q s T V D)
include H

lemma exists_path (F : ℝ →ᵇ ℝ) :
    ∃ u, Killed s T V u ∧ u s = incoming a s F :=
  H.solve (incoming_bb H.hs a F)

def path (F : ℝ →ᵇ ℝ) := (H.exists_path F).choose

lemma solution (F : ℝ →ᵇ ℝ) : Killed s T V (H.path F) :=
  (H.exists_path F).choose_spec.1

lemma start (F : ℝ →ᵇ ℝ) : H.path F s = incoming a s F :=
  (H.exists_path F).choose_spec.2

lemma bounds (F : ℝ →ᵇ ℝ) :
    MemLp (gauged a (H.path F) T) 2 m ∧
    normSq (gauged a (H.path F) T) ≤ (exp D)^2 * normSq F := by
  have hb := regime_norm Q H.toRegime (H.solution F) H.cost
    (by rw [H.start]; exact incoming_covered H.hs a F)
  rwa [gauged_start H.hs (H.start F)] at hb

def outcome (F : ℝ →ᵇ ℝ) : GaussianSpace := (H.bounds F).1.toLp _

lemma outcome_ae (F : ℝ →ᵇ ℝ) : ⇑(H.outcome F) =ᵐ[m] gauged a (H.path F) T :=
  (H.bounds F).1.coeFn_toLp

lemma output (h : Killed s T V u) (he : u s = incoming a s F) :
    ⇑(H.outcome F) =ᵐ[m] gauged a u T := by
  have eq := H.unique (H.solution F) h ((H.start F).trans he.symm)
  have h₁ := H.outcome_ae F
  unfold gauged state at h₁ ⊢
  rwa [eq] at h₁

lemma add (F G : ℝ →ᵇ ℝ) : H.outcome (F+G) = H.outcome F + H.outcome G := by
  have he := H.output (F := F+G) ((H.solution F).add (H.solution G) H.hs)
    (by rw [H.start,H.start]; ext; simp [incoming,mul_add])
  apply Lp.ext
  filter_upwards [he,Lp.coeFn_add (H.outcome F) (H.outcome G),H.outcome_ae F,H.outcome_ae G]
    with z hz h₁ h₂ h₃
  rw [hz,h₁,Pi.add_apply,h₂,h₃]
  simp only [gauged,state,renorm,add_div,mul_add]

lemma smul (c : ℝ) (F : ℝ →ᵇ ℝ) : H.outcome (c • F) = c • H.outcome F := by
  have he := H.output (F := c • F) ((H.solution F).scale H.hs c)
    (by rw [H.start]; ext; simp [incoming]; ring)
  apply Lp.ext
  filter_upwards [he,Lp.coeFn_smul c (H.outcome F),H.outcome_ae F] with z hz h₁ h₂
  rw [hz,h₁,Pi.smul_apply,h₂,smul_eq_mul]
  unfold gauged state renorm
  ring

def action : (ℝ →ᵇ ℝ) →ₗ[ℝ] GaussianSpace where
  toFun := H.outcome
  map_add' := H.add
  map_smul' := H.smul

lemma action_bound (F : ℝ →ᵇ ℝ) : ‖H.action F‖ ≤ exp D * ‖inclusion F‖ :=
  compare_norm (H.outcome_ae F) (inclusion_ae F) (exp_pos _).le (H.bounds F).2

def evolution : GaussianSpace →L[ℝ] GaussianSpace := H.action.extendOfNorm inclusion

theorem op_norm : ‖H.evolution‖ ≤ exp D :=
  LinearMap.opNorm_extendOfNorm_le dense_inclusion (exp_pos _).le H.action_bound

theorem on_tests (F : ℝ →ᵇ ℝ) : H.evolution (inclusion F) = H.outcome F :=
  LinearMap.extendOfNorm_eq (f := H.action) dense_inclusion ⟨_,H.action_bound⟩ F

end DominatedFlow

#print axioms StableHeat.Gap.DominatedFlow.op_norm
#print axioms StableHeat.Gap.DominatedFlow.on_tests

end StableHeat.Gap
