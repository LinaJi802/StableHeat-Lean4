import StableHeat.Gap.Polar

/-! Mehler averaging, Gaussian invariance and Bessel's two-term inequality. -/
noncomputable section
namespace StableHeat.Gap
open Set Filter Topology Real MeasureTheory Shooting Form
variable {a l b c d s t x y z h q r ε k B D C R : ℝ} {f v g w V : ℝ → ℝ}


open Heat ProbabilityTheory

def avg (q b : ℝ) (f : ℝ → ℝ) (x : ℝ) := P b f (q*x)

def first (q b : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  ∫ y, y * f (q*x + √b*y) ∂m

lemma linear_mem : MemLp (fun x : ℝ => x) 2 m :=
  memLp_id_gaussianReal' 2 (by norm_num)

lemma linear_mass : normSq (fun x : ℝ => x) = 1 := by
  have h := variance_eq_sub linear_mem
  rw [variance_fun_id_gaussianReal,integral_id_gaussianReal] at h
  simpa [normSq] using h.symm

lemma bessel (hf : MemLp f 2 m) :
    (∫ x, f x ∂m)^2 + (∫ x, x * f x ∂m)^2 ≤ normSq f := by
  let e := fun _ : ℝ => (1:ℝ)
  let g := fun x : ℝ => x
  have he : MemLp e 2 m := memLp_const _
  have hg : MemLp g 2 m := linear_mem
  have ho : dot e g = 0 := by simp [dot,e,g,m,integral_id_gaussianReal]
  have hm : normSq e = 1 := by simp [normSq,e]
  have hv : normSq g = 1 := linear_mass
  let c := dot f e
  have h := residual_nn (minus_mem hf he c) hg hv
  have h₀ : dot (minus f c e) g = dot f g := by
    have eq (x) : minus f c e x * g x = f x * g x - c * (e x * g x) := by
      unfold minus; ring
    unfold dot
    simp_rw [eq]
    rw [integral_sub (prod_int hf hg) ((prod_int he hg).const_mul c),integral_const_mul,
      show (∫ x, e x * g x ∂m) = 0 from ho,mul_zero,sub_zero]
  rw [residual,h₀,minus_norm hf he c,hm] at h
  have hi : dot f e = ∫ x, f x ∂m := by simp [dot,e]
  have hj : dot f g = ∫ x, x*f x ∂m := dot_symm _ _
  unfold c at h
  rw [hi,hj] at h
  linarith

lemma rotation (hb : 0 ≤ b) (he : q^2 + b = 1) :
    MeasurePreserving (fun z : ℝ × ℝ => q*z.1 + √b*z.2) (m.prod m) m := by
  let f (x : ℝ) := q*x
  let g (x : ℝ) := √b*x
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  refine ⟨by fun_prop,?_⟩
  change Measure.map ((fun z : ℝ × ℝ => z.1+z.2) ∘ Prod.map f g) (m.prod m) = m
  rw [← Measure.map_map (by fun_prop) (hf.prodMap hg),← Measure.map_prod_map _ _ hf hg]
  change (m.map (fun x => q*x)).conv (m.map (fun x => √b*x)) = m
  rw [m,gaussianReal_map_const_mul,gaussianReal_map_const_mul,gaussianReal_conv_gaussianReal,
    mul_zero,mul_zero,add_zero,mul_one,mul_one]
  congr 1
  ext
  simp [sq_sqrt hb,he]

lemma average_mass (hb : 0 ≤ b) (he : q^2+b = 1) (hf : Measurable f)
    (hi : MemLp f 2 m) :
    (∀ᵐ x ∂m, avg q b f x ^ 2 + first q b f x ^ 2 ≤ avg q b (fun y => f y^2) x) ∧
    Integrable (avg q b (fun y => f y^2)) m ∧
    (∫ x, avg q b (fun y => f y^2) x ∂m) = normSq f := by
  have hm := rotation hb he
  have hr := hm.integrable_comp_of_integrable (square_int hi)
  refine ⟨?_,hr.integral_prod_left,?_⟩
  · filter_upwards [hr.prod_right_ae] with x hx
    exact bessel (f := fun y => f (q*x + √b*y)) ((memLp_two_iff_integrable_sq
      (hf.comp (by fun_prop)).aestronglyMeasurable).mpr hx)
  · refine (integral_prod _ hr).symm.trans ?_
    exact (integral_map hm.measurable.aemeasurable
      ((hf.pow_const (2:ℕ)).aestronglyMeasurable)).symm.trans (by rw [hm.map_eq]; rfl)

end StableHeat.Gap
