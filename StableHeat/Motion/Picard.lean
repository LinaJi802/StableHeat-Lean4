import StableHeat.Motion.Frame

/-! Linear heat evolution with measurable, locally integrable killing by positive iteration. -/
noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Shooting
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D : ℝ} {u v F G V W : SpaceTime} {f g : ℝ → ℝ}


namespace Linear
variable {Q : SpaceTime}

def lifted (W : SpaceTime) (c : ℝ) (u : SpaceTime) (r y : ℝ) :=
  E c r * ((k c r-W r y)*u r y)

structure Clip (W Q : SpaceTime) (c : ℝ) : Prop where
  free : Free Q
  pos : 0 ≤ c
  meas : Measurable (Function.uncurry W)
  nn : ∀ t > 0, ∀ x, 0 ≤ W t x
  cap : ∀ t > 0, ∀ x, W t x ≤ k c t

namespace Clip
variable (H : Clip W Q c)
include H

lemma lifted_nn (hu : Within Q u) (ht : 0 < t) (x) : 0 ≤ lifted W c u t x :=
  mul_nonneg (E_pos _ _).le (mul_nonneg (sub_nonneg.mpr (H.cap _ ht _)) (hu.nn _ ht _))

lemma lifted_le (_hu : Within Q u) (_hv : Within Q v) (ht : 0 < t) (x)
    (h : u t x ≤ v t x) : lifted W c u t x ≤ lifted W c v t x :=
  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (H.cap _ ht x))) (E_pos _ _).le

lemma lifted_bound (hu : Within Q u) : Control (lifted W c u) Q (fun t => E c t * k c t) := by
  refine ⟨((E_cont c).measurable.comp measurable_fst).mul
    ((((k_rate H.pos).meas.comp measurable_fst).sub H.meas).mul hu.meas),?_⟩
  intro r hr y
  rw [abs_of_nonneg (H.lifted_nn hu hr y),lifted,mul_assoc (E c r)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (sub_le_self _ (H.nn _ hr _)) (hu.le _ hr _) (hu.nn _ hr _)
      ((k_rate H.pos).nn _ hr)) (E_pos _ _).le

lemma control (hu : Within Q u) : Control (fun r y => -(W r y*u r y)) Q (k c) := by
  refine ⟨(H.meas.mul hu.meas).neg,fun r hr y => ?_⟩
  rw [abs_neg,abs_of_nonneg (mul_nonneg (H.nn _ hr _) (hu.nn _ hr _))]
  exact mul_le_mul (H.cap _ hr _) (hu.le _ hr _) (hu.nn _ hr _) ((k_rate H.pos).nn _ hr)

lemma untilt (hu : Within Q u) (he : Evolves Q (lifted W c u) (weighted c u)) :
    Evolves Q (fun r y => -(W r y * u r y)) u := by
  intro t ht x
  have h := he.factor H.free (H.lifted_bound hu) (Ek_rate H.pos) (inv_factor H.pos) ht x
  rw [weighted,inv_mul_cancel_left₀ (E_pos _ _).ne',E_zero,inv_one,one_mul] at h
  rw [h,J_eq _ _ ht.le]
  congr 1
  apply interval_congr_pos ht
  intro r hr
  have hb := hu.bb H.free hr.1
  have hd := (H.control hu).bb H.free hr.1
  have h₁ : lifted W c u r = fun y => E c r * (k c r*u r y + -(W r y*u r y)) := by
    ext y; unfold lifted; ring
  rw [back_weighted,back,h₁,P_scale,P_add (hb.scale _) hd,P_scale,back,back]
  field_simp [(E_pos c r).ne']
  ring

end Clip

def step (W : SpaceTime) (c : ℝ) (Q u : SpaceTime) (t x : ℝ) := (Q t x + J (lifted W c u) t x) / E c t
def iter (W : SpaceTime) (c : ℝ) (Q : SpaceTime) : ℕ → SpaceTime
  | 0 => fun _ _ => 0
  | n+1 => step W c Q (iter W c Q n)
def limit (W : SpaceTime) (c : ℝ) (Q : SpaceTime) (t x : ℝ) := ⨆ n, iter W c Q n t x

namespace Clip
variable (H : Clip W Q c)
include H

lemma step_within (hu : Within Q u) : Within Q (step W c Q u) := by
  have hb := H.lifted_bound hu
  refine ⟨(H.free.meas.add (J_meas hb.meas)).div ((E_cont c).measurable.comp measurable_fst),?_,?_⟩
  · intro t ht x
    apply div_nonneg (add_nonneg (H.free.nonneg t ht x) _) (E_pos _ _).le
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact P_nonneg (H.lifted_nn hu hs.1) _ _
  · intro t ht x
    have h := (le_abs_self _).trans (hb.J_bound H.free (Ek_rate H.pos) ht x)
    rw [(E_factor H.pos).integral ht.le,E_zero] at h
    rw [step,div_le_iff₀ (E_pos _ _)]
    linarith

lemma step_le (hu : Within Q u) (hv : Within Q v) (h : ∀ t > 0, ∀ x, u t x ≤ v t x)
    (ht : 0 < t) (x : ℝ) : step W c Q u t x ≤ step W c Q v t x := by
  apply div_le_div_of_nonneg_right _ (E_pos _ _).le
  exact add_le_add le_rfl (J_mono H.free (Ek_rate H.pos) (H.lifted_bound hu) (H.lifted_bound hv)
    ht (fun s hs y => H.lifted_le hu hv hs.1 y (h _ hs.1 y)) _)

lemma iterate (n : ℕ) : Within Q (iter W c Q n) := by
  induction n with
  | zero => exact ⟨measurable_const,fun _ _ _ => le_rfl,H.free.nonneg⟩
  | succ n ih => exact H.step_within ih

lemma mono_iter (ht : 0 < t) (x) : Monotone fun n => iter W c Q n t x := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing t x with
  | zero => exact (H.iterate 1).nn t ht x
  | succ n ih =>
    exact H.step_le (H.iterate n) (H.iterate (n+1)) (fun _ h _ => ih h _) ht x

lemma tendsto (ht : 0 < t) (x) :
    Tendsto (fun n => iter W c Q n t x) atTop (𝓝 (limit W c Q t x)) :=
  tendsto_atTop_ciSup (H.mono_iter ht x)
    ⟨Q t x,forall_mem_range.mpr (fun n => (H.iterate n).le t ht x)⟩

lemma limit_within : Within Q (limit W c Q) :=
  ⟨Measurable.iSup (fun n => (H.iterate n).meas),
   fun _ ht x => ge_of_tendsto (H.tendsto ht x) (.of_forall fun n => (H.iterate n).nn _ ht _),
   fun _ ht x => le_of_tendsto (H.tendsto ht x) (.of_forall fun n => (H.iterate n).le _ ht _)⟩


theorem solution : Evolves Q (fun r y => -(W r y*limit W c Q r y)) (limit W c Q) := by
  apply H.untilt H.limit_within
  intro t ht x
  have hl : ∀ s > 0, ∀ y, Tendsto (fun n => lifted W c (iter W c Q n) s y)
      atTop (𝓝 (lifted W c (limit W c Q) s y)) := fun s hs y =>
    tendsto_const_nhds.mul (tendsto_const_nhds.mul (H.tendsto hs y))
  have hj := J_tendsto H.free (Ek_rate H.pos) (fun n => H.lifted_bound (H.iterate n)) hl ht x
  have he := (tendsto_const_nhds (x := Q t x)).add hj
  have hl' := (H.tendsto ht x).comp (tendsto_add_atTop_nat 1)
  have eq : Tendsto (fun n => Q t x + J (lifted W c (iter W c Q n)) t x) atTop
      (𝓝 (weighted c (limit W c Q) t x)) := by
    apply ((tendsto_const_nhds (x := E c t)).mul hl').congr'
    filter_upwards with n
    change E c t * iter W c Q (n+1) t x = _
    rw [iter,step,mul_div_cancel₀ _ (E_pos _ _).ne']
  exact tendsto_nhds_unique eq he

end Clip
end Linear
end StableHeat.Mix
