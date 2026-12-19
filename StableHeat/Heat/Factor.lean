import StableHeat.Heat.Transport
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Integrating factors for the heat equation

The derivative of the factor can be singular at zero. The product identity
uses absolute continuity of the two scalar primitives.
-/
noncomputable section
namespace StableHeat.Heat
open Real Set MeasureTheory Filter Topology

structure Factor (A B : ℝ → ℝ) : Prop where
  cont : Continuous A
  ds : ∀ t > 0, HasDerivAt A (B t) t
  int : ∀ t > 0, IntervalIntegrable B volume 0 t

variable {A B f v : ℝ → ℝ} {t : ℝ}

lemma Factor.integral (h : Factor A B) (ht : 0 ≤ t) : (∫ s in 0..t, B s) = A t - A 0 := by
  rcases ht.eq_or_lt with e|e
  · simp [← e]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht h.cont.continuousOn
    (fun s hs => h.ds s hs.1) (h.int _ e)

lemma Factor.ac (h : Factor A B) (ht : 0 < t) : AbsolutelyContinuousOnInterval A 0 t := by
  have hp := (h.int _ ht).absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  have hc : AbsolutelyContinuousOnInterval (fun _ => A 0) 0 t :=
    contDiff_const.contDiffOn.absolutelyContinuousOnInterval
  apply (hp.add hc).congr
  intro r hr
  rw [uIcc_of_le ht.le] at hr
  simp [h.integral hr.1]

theorem Factor.product (h : Factor A B) {b : ℝ} (ht : 0 < t)
    (hv : IntervalIntegrable v volume 0 t)
    (hf : ∀ r ∈ Ioc (0:ℝ) t, f r = b + ∫ s in 0..r, v s) :
    A t * f t = A 0 * b + ∫ s in 0..t, A s*v s + B s*f s := by
  let H := fun r => b + ∫ s in (0:ℝ)..r, v s
  have hb : AbsolutelyContinuousOnInterval (fun _ => b) 0 t :=
    contDiff_const.contDiffOn.absolutelyContinuousOnInterval
  have ha : AbsolutelyContinuousOnInterval H 0 t :=
    hb.add (hv.absolutelyContinuousOnInterval_intervalIntegral (by simp))
  have he := ((h.ac ht).fun_mul ha).integral_deriv_eq_sub
  have hder : (∫ s in 0..t, deriv (fun i => A i * H i) s) =
      ∫ s in 0..t, A s * v s + B s * f s := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hv.ae_hasDerivAt_integral] with s hs hm
    have hmem := uIoc_of_le ht.le ▸ hm
    have hH : HasDerivAt H (v s) s :=
      (hs (uIoc_subset_uIcc hm) 0 (by simp)).const_add b
    have d := ((h.ds _ (show s ∈ Ioc (0:ℝ) t from hmem).1).mul hH).deriv
    rw [hf s hmem, add_comm (A s * v s)]
    exact d
  rw [hder] at he
  have h0 : H 0 = b := by simp [H]
  rw [h0,show H t = f t from (hf _ (right_mem_Ioc.mpr ht)).symm] at he
  linarith

lemma Evolves.factor {Q F u : SpaceTime} {h : ℝ → ℝ}
    (hu : Evolves Q F u) (hQ : Free Q) (hF : Control F Q h) (hh : Rate h)
    (hA : Factor A B) (ht : 0 < t) (x : ℝ) :
    A t * u t x = A 0 * Q t x +
      ∫ s in 0..t, A s * back F t x s + B s * back u t x s := by
  have e := hA.product (f := back u t x) (b := Q t x) ht (hF.back_interval hQ hh ht x)
    (fun _ hr => hu.transport hQ hF hh hr.1 hr.2 _)
  simpa only [back,sub_self,P_zero] using e

def k (c t : ℝ) := c * size t
def E (c t : ℝ) := exp (c * (t+2*√t))

lemma k_rate {c : ℝ} (hc : 0 ≤ c) : Rate (k c) := by
  refine ⟨by unfold k size; fun_prop,fun t _ => mul_nonneg hc (size_pos t).le,?_⟩
  intro t ht
  apply IntervalIntegrable.const_mul
  apply IntervalIntegrable.add intervalIntegrable_const
  apply (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t) (r := (-(1/2):ℝ)) (by norm_num)).congr
  intro r hr
  rw [uIoc_of_le ht.le] at hr
  simp only [Real.rpow_neg hr.1.le,sqrt_eq_rpow]

lemma E_pos (c t : ℝ) : 0 < E c t := exp_pos _
@[simp] lemma E_zero (c : ℝ) : E c 0 = 1 := by simp [E]
lemma E_cont (c : ℝ) : Continuous (E c) := by unfold E; fun_prop

lemma E_factor {c : ℝ} (hc : 0 ≤ c) : Factor (E c) (fun s => E c s * k c s) := by
  refine ⟨E_cont _,?_,fun _ ht => ((k_rate hc).int _ ht).continuousOn_mul (E_cont _).continuousOn⟩
  intro t ht
  have hd : HasDerivAt (fun x : ℝ => √x) (1 / (2*√t)) t := by
    simpa using hasDerivAt_sqrt ht.ne'
  apply (((hasDerivAt_id' t).add (hd.const_mul 2)).const_mul c).exp.congr_deriv
  unfold E k size
  simp only [Pi.add_apply]
  ring

lemma inv_factor {c : ℝ} (hc : 0 ≤ c) :
    Factor (fun s => (E c s)⁻¹) (fun s => -((E c s)⁻¹) * k c s) := by
  have hc' : Continuous (fun s => (E c s)⁻¹) := (E_cont c).inv₀ fun s => (E_pos _ _).ne'
  refine ⟨hc',?_,fun _ ht => ((k_rate hc).int _ ht).continuousOn_mul hc'.neg.continuousOn⟩
  intro t ht
  apply (((E_factor hc).ds _ ht).inv (E_pos _ _).ne').congr_deriv
  field_simp [(E_pos c t).ne']

lemma E_mono {c : ℝ} (hc : 0 ≤ c) : Monotone (E c) := by
  intro s t hst
  unfold E
  gcongr

lemma Ek_rate {c : ℝ} (hc : 0 ≤ c) : Rate (fun s => E c s * k c s) :=
  (k_rate hc).weighted (E_cont c) (fun _ => (E_pos _ _).le)

end StableHeat.Heat
