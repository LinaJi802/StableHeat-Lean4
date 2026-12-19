import StableHeat.Form.Gaussian
import StableHeat.Form.Weak

/-!
# Full-line eigenfunction and logarithmic derivative

Extending the positive Neumann solution evenly gives a classical eigenfunction.
Its logarithmic derivative is odd, nonnegative on the positive half-line.
-/
noncomputable section
namespace StableHeat
open Set Real Filter Topology MeasureTheory
namespace Form

structure H1 (f v : ℝ → ℝ) : Prop where
  f_mem : MemLp f 2 m
  v_mem : MemLp v 2 m
  weak : Weak f v

def values (V : ℝ → ℝ) := {r : ℝ | ∃ f v : ℝ → ℝ, H1 f v ∧ normSq f = 1 ∧ cost V f v = r}
def rayleigh (V : ℝ → ℝ) : ℝ := sInf (values V)

lemma ac_C1 {f g : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (g x) x) (hc : Continuous g) :
    LocalAC f := by
  have h : ContDiff ℝ 1 f := contDiff_one_iff_deriv.mpr
    ⟨fun x => (hd x).differentiableAt,by rw [show deriv f = g from funext fun x => (hd x).deriv]; exact hc⟩
  exact fun _ _ => h.contDiffOn.absolutelyContinuousOnInterval

lemma integrate_even {f : ℝ → ℝ} (he : Function.Even f) (hi : IntegrableOn f (Ici 0)) :
    Integrable f := by
  have h := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hi
  have eq : Neg.neg ⁻¹' Ici (0:ℝ) = Iic 0 := by ext; simp
  rw [eq,show f ∘ Neg.neg = f from funext he] at h
  simpa using h.union hi

end Form

namespace Shooting.Ground
open Form
variable {V : ℝ → ℝ} {l : ℝ} (G : Ground V l)

def ψ := mirror G.g
def D := oddMirror G.v
def U := oddMirror G.u

lemma ψ_pos (x) : 0 < G.ψ x := G.g_pos _
@[simp] lemma ψ_zero : G.ψ 0 = 1 := by simp [ψ,mirror]
lemma ψ_even : Function.Even G.ψ := by intro x; simp [ψ,mirror]
lemma U_odd : Function.Odd G.U := by
  intro x
  rcases lt_trichotomy x 0 with hx|hx|hx
  · simp [U,oddMirror,hx.not_ge,neg_nonneg.mpr hx.le]
  · simp [U,oddMirror,hx,G.u0]
  · simp [U,oddMirror,hx.le,not_le.mpr (neg_lt_zero.mpr hx)]
lemma U_nonneg (x) (hx : 0 ≤ x) : 0 ≤ G.U x := by
  simpa [U,oddMirror,hx] using G.bounds.nonneg x hx

lemma D_eq (x) : G.D x = G.U x * G.ψ x := by
  rcases le_or_gt 0 x with hx|hx
  · simp [D,U,ψ,oddMirror,mirror,v,hx,abs_of_nonneg hx]
  · simp [D,U,ψ,oddMirror,mirror,v,hx.not_ge,abs_of_neg hx]

lemma dψ (x) : HasDerivAt G.ψ (G.D x) x := mirror_deriv G.dg G.v_zero x

lemma dU (he : Function.Even V) (x) :
    HasDerivAt G.U (2*(V x-l)+(x-G.U x)*G.U x) x := by
  apply (oddMirror_deriv (d := fun x => 2*(V x-l)+(x-G.u x)*G.u x) G.ode G.u0 x).congr_deriv
  unfold U oddMirror mirror
  rcases le_or_gt 0 x with hx|hx
  · rw [abs_of_nonneg hx,ite_eq_left hx]
  · simp only [abs_of_neg hx,he x,ite_eq_right hx.not_ge]
    ring

lemma dD (he : Function.Even V) (x) :
    HasDerivAt G.D (x*G.D x+2*(V x-l)*G.ψ x) x := by
  have h := (G.dU he x).mul (G.dψ x)
  rw [G.D_eq x] at h ⊢
  exact (h.congr_of_eventuallyEq (.of_forall G.D_eq)).congr_deriv (by ring)

lemma ψ_cont : Continuous G.ψ := continuous_iff_continuousAt.mpr fun x => (G.dψ x).continuousAt
lemma U_cont : Continuous G.U := continuous_iff_continuousAt.mpr fun x =>
  (oddMirror_deriv (d := fun x => 2*(V x-l)+(x-G.u x)*G.u x) G.ode G.u0 x).continuousAt
lemma D_cont : Continuous G.D := by
  rw [show G.D = fun x => G.U x * G.ψ x from funext G.D_eq]
  exact G.U_cont.mul G.ψ_cont

lemma full_energy : Integrable (energy G.ψ G.D) := by
  apply integrate_even
  · intro x
    simp [energy,weight,G.ψ_even x,G.D_eq,G.U_odd x]
  · refine G.finite.congr_fun (fun x hx => ?_) measurableSet_Ici
    have h : 0 ≤ x := hx
    simp [energy,ψ,D,mirror,oddMirror,h,abs_of_nonneg h]

lemma field_mem {f : ℝ → ℝ} (hc : Continuous f)
    (h : ∀ x, f x ^ 2 ≤ G.ψ x ^ 2 + G.D x ^ 2) : MemLp f 2 m := by
  apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
  apply gaussian_integrable.mpr
  have hw : Continuous weight := continuous_iff_continuousAt.mpr fun x => (weight_deriv x).continuousAt
  apply G.full_energy.mono' ((hw.mul (hc.pow 2)).aestronglyMeasurable)
  filter_upwards with x
  rw [Pi.mul_apply,Pi.pow_apply,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (weight_pos x).le (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_left (h x) (weight_pos x).le

lemma sobolev : H1 G.ψ G.D :=
  ⟨G.field_mem G.ψ_cont (fun _ => le_add_of_nonneg_right (sq_nonneg _)),
   G.field_mem G.D_cont (fun _ => le_add_of_nonneg_left (sq_nonneg _)),
   weak_of_ac (ac_C1 G.dψ G.D_cont) (.of_forall G.dψ)⟩

lemma mass_pos : 0 < normSq G.ψ := by
  rw [normSq,gaussian_integral]
  refine mul_pos Z_pos (integral_pos_of_integrable_nonneg_ne_zero (x := 0) ?_ ?_ ?_ ?_)
  · exact (continuous_iff_continuousAt.mpr fun x => (weight_deriv x).continuousAt).mul (G.ψ_cont.pow 2)
  · exact gaussian_integrable.mp (memLp_two_iff_integrable_sq
      G.sobolev.f_mem.aestronglyMeasurable |>.mp G.sobolev.f_mem)
  · exact fun x => mul_nonneg (weight_pos x).le (sq_nonneg _)
  · simpa using (weight_pos 0).ne'

end Shooting.Ground
end StableHeat
