import StableHeat.Heat.Amplitude

/-!
# Heat derivatives for self-similar functions

Only scalar differentiation and the standard Gaussian are needed.
-/
noncomputable section
namespace StableHeat.Heat
open Real Set MeasureTheory Filter Topology
open Form (m)

structure Shape (f : ℝ → ℝ) where
  D : ℝ → ℝ
  L : ℝ → ℝ
  df : ∀ x, HasDerivAt f (D x) x
  dd : ∀ x, HasDerivAt D (L x) x
  cl : Continuous L
  bound : ∃ C ≥ 0, ∀ x, |f x| ≤ C ∧ |D x| ≤ C ∧ |L x| ≤ C ∧ |x*D x| ≤ C

def dilate (f : ℝ → ℝ) (r x : ℝ) := f (x/√r)
def z (t x r y : ℝ) := (x+√(t-r)*y)/√r

lemma cz (t x r : ℝ) : Continuous (z t x r) := by unfold z; fun_prop

lemma dz_time {r t : ℝ} (hr : 0 < r) (hrt : r < t) (x y) :
    HasDerivAt (fun s => z t x s y)
      (-(1/(2*r)) * z t x r y - 1/(2*√r*√(t-r))*y) r := by
  have h₀ : HasDerivAt (fun s : ℝ => √s) (1/(2*√r)) r := by
    simpa using hasDerivAt_sqrt hr.ne'
  have h₁ : HasDerivAt (fun s => √(t-s)) (-1/(2*√(t-r))) r := by
    simpa using ((hasDerivAt_id' r).const_sub t).sqrt (sub_pos.mpr hrt).ne'
  apply (((h₁.mul_const y).const_add x).div h₀ (sqrt_pos_of_pos hr).ne').congr_deriv
  unfold z
  have ht := sub_pos.mpr hrt
  field_simp
  rw [sq_sqrt hr.le]
  ring

lemma dz_space (t x r y) :
    HasDerivAt (z t x r) (√(t-r)/√r) y := by
  simpa only [mul_one] using!
    ((((hasDerivAt_id' y).const_mul (√(t-r))).const_add x).div_const (√r))

namespace Shape
variable {f : ℝ → ℝ} (S : Shape f) {r t : ℝ}

def src (r x : ℝ) := -(1/(2*r)) * ((x/√r)*S.D (x/√r) + S.L (x/√r))

def integrand (t x r y : ℝ) :=
  -(1/(2*r)) * (z t x r y*S.D (z t x r y)) -
    1/(2*√r*√(t-r)) * (y*S.D (z t x r y))

include S in
lemma cf : Continuous f := continuous_iff_continuousAt.mpr fun r => (S.df r).continuousAt

lemma cd : Continuous S.D := continuous_iff_continuousAt.mpr fun r => (S.dd r).continuousAt

lemma bbD (t x r) : BB (fun y => S.D (z t x r y)) := by
  obtain ⟨C,_,hc⟩ := S.bound
  exact ⟨(S.cd.comp (cz _ _ _)).measurable,C,fun y => (hc _).2.1⟩

lemma bbL (t x r) : BB (fun y => S.L (z t x r y)) := by
  obtain ⟨C,_,hc⟩ := S.bound
  exact ⟨(S.cl.comp (cz _ _ _)).measurable,C,fun y => (hc _).2.2.1⟩

lemma bbZD (t x r) : BB (fun y => z t x r y * S.D (z t x r y)) := by
  obtain ⟨C,_,hc⟩ := S.bound
  exact ⟨((cz _ _ _).mul (S.cd.comp (cz _ _ _))).measurable,C,fun y => (hc _).2.2.2⟩

include S in
lemma strip : Strip (dilate f) := by
  obtain ⟨C,hC,hc⟩ := S.bound
  suffices ∀ r x, |dilate f r x| ≤ C from
    ⟨fun r _ => ⟨(S.cf.comp (continuous_id'.div_const (√r))).measurable,C,this r⟩,
      fun _ _ _ _ => ⟨C,hC,fun _ _ => this _⟩⟩
  exact fun r x => (hc _).1

lemma src_strip : Strip S.src := by
  obtain ⟨C,hC,hc⟩ := S.bound
  have h (s r : ℝ) (hs : 0 < s) (hr : s ≤ r) (x) :
      |S.src r x| ≤ 1/(2*s) * (C+C) := by
    have hr' := hs.trans_le hr
    rw [src,abs_mul,abs_neg,abs_of_pos (by positivity : 0 < 1/(2*r))]
    exact mul_le_mul (by gcongr) ((abs_add_le _ _).trans
      (add_le_add (hc _).2.2.2 (hc _).2.2.1)) (abs_nonneg _) (by positivity)
  constructor
  · intro r hr
    refine ⟨?_,_,h r r hr le_rfl⟩
    have hd := S.cd.measurable
    have hl := S.cl.measurable
    unfold src
    fun_prop
  · intro s T hs _
    exact ⟨_,mul_nonneg (by positivity : 0 ≤ 1/(2*s)) (add_nonneg hC hC),
      fun r hr => h s r hs hr.1⟩

lemma time_d (hr : 0 < r) (hrt : r < t) (x y) :
    HasDerivAt (fun s => f (z t x s y)) (S.integrand t x r y) r := by
  apply ((S.df _).comp r (dz_time hr hrt x y)).congr_deriv
  unfold integrand
  ring

lemma stein_shape (t x r : ℝ) :
    (∫ y, y * S.D (z t x r y) ∂m) =
      (√(t-r)/√r) * ∫ y, S.L (z t x r y) ∂m := by
  rw [← integral_const_mul]
  refine stein (S.bbD _ _ _) ((S.bbL _ _ _).scale _) ?_
  intro y
  exact ((S.dd _).comp y (dz_space t x r y)).congr_deriv (mul_comm _ _)

lemma expectation (hr : 0 < r) (hrt : r < t) (x) :
    (∫ y, S.integrand t x r y ∂m) = back S.src t x r := by
  have h₁ : Integrable (fun y => z t x r y * S.D (z t x r y)) m := (S.bbZD _ _ _).integrable
  have h₂ := gaussian_linear (S.bbD t x r)
  have h₃ : Integrable (fun y => S.L (z t x r y)) m := (S.bbL _ _ _).integrable
  change (∫ y, S.integrand t x r y ∂m) =
    ∫ y, -(1/(2*r)) * (z t x r y*S.D (z t x r y) + S.L (z t x r y)) ∂m
  unfold integrand
  rw [integral_sub (h₁.const_mul _) (h₂.const_mul _),integral_const_mul,integral_const_mul,
    S.stein_shape,integral_const_mul,integral_add h₁ h₃]
  have ht := sub_pos.mpr hrt
  have he : 1/(2*√r*√(t-r)) * (√(t-r)/√r) = 1/(2*r) := by
    field_simp
    rw [sq_sqrt hr.le]
  rw [← mul_assoc (1/(2*√r*√(t-r))), he]
  ring

end Shape
end StableHeat.Heat
