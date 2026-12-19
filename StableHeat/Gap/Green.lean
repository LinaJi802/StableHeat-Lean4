import StableHeat.Heat.Slopes

/-! The Gaussian Green identity on the whole weak form domain. -/
noncomputable section
namespace StableHeat.Gap
open Set Filter Topology Real MeasureTheory Shooting Form
variable {a l b c d s t x y z h q r ε k B D C R : ℝ} {f v g w V : ℝ → ℝ}


def dot (f g : ℝ → ℝ) : ℝ := ∫ x, f x * g x ∂m

def cross (V f v g w : ℝ → ℝ) (x : ℝ) : ℝ :=
  1/2 * (v x * w x) + V x * (f x * g x)

lemma square_int (hf : MemLp f 2 m) : Integrable (fun x => f x ^ 2) m :=
  (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf

lemma prod_int (hf : MemLp f 2 m) (hg : MemLp g 2 m) : Integrable (fun x => f x*g x) m :=
  hf.integrable_mul hg

lemma cross_int (hV : Bounded V) (hf : MemLp f 2 m) (hv : MemLp v 2 m)
    (hg : MemLp g 2 m) (hw : MemLp w 2 m) : Integrable (cross V f v g w) m := by
  refine ((prod_int hv hw).const_mul (1/2:ℝ)).add ?_
  have hi := prod_int hf hg
  apply (hi.norm.const_mul (V 0)).mono' (hV.continuous.aestronglyMeasurable.mul
    hi.aestronglyMeasurable)
  filter_upwards with x
  rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs (V x)]
  exact mul_le_mul_of_nonneg_right (hV.bound _) (norm_nonneg _)

lemma int_deriv_zero (hf : LocalAC f) (hi : Integrable f) (hv : Integrable v)
    (hd : ∀ᵐ x, HasDerivAt f (v x) x) : (∫ x, v x) = 0 := by
  have ht := intervalIntegral_tendsto_integral hv tendsto_neg_atTop_atBot tendsto_id
  by_contra h
  have hp := abs_pos.mpr h
  let b := |∫ x, v x| / 2
  have hb : 0 < b := half_pos hp
  obtain ⟨R,hR⟩ := eventually_atTop.1 (ht.abs.eventually (lt_mem_nhds (half_lt_self hp)))
  have hconst : IntegrableOn (fun _ => b) (Ici (max R 0)) := by
    refine (hi.sub hi.comp_neg).norm.integrableOn.mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    obtain ⟨hxr,hx0⟩ := max_le_iff.mp (mem_Ici.mp hx)
    have he : b < |∫ t in (-x)..x, v t| := hR x hxr
    have eq : (∫ t in (-x)..x, v t) = f x - f (-x) := by
      rw [← (hf x hx0).integral_deriv_eq_sub]
      exact intervalIntegral.integral_congr_ae (hd.mono fun t ht _ => ht.deriv.symm)
    rw [eq] at he
    rw [Real.norm_eq_abs,abs_of_pos hb,Real.norm_eq_abs]
    exact he.le
  simpa [Real.volume_Ici,hb.ne'] using ((integrableOn_const_iff (by finiteness)).mp hconst)

def Eigen (V : ℝ → ℝ) (l : ℝ) (g w : ℝ → ℝ) :=
  ∀ f v, H1 f v → (∫ x, cross V f v g w x ∂m) = l * dot f g

lemma green (hV : Bounded V) (hg : H1 g w)
    (hc : ∀ x, HasDerivAt g (w x) x ∧ HasDerivAt w (x*w x + 2*(V x-l)*g x) x) :
    Eigen V l g w := by
  intro f v hf
  obtain ⟨k,hk,hd,he⟩ := representative (local_of_mem hf.f_mem)
    (local_of_mem hf.v_mem) hf.weak
  have eg : f =ᵐ[m] k := (ProbabilityTheory.gaussianReal_absolutelyContinuous 0
    (one_ne_zero : (1:NNReal) ≠ 0)).ae_le he
  have hkm := hf.f_mem.ae_eq eg
  have hi := cross_int hV hkm hf.v_mem hg.f_mem hg.v_mem
  have hj := prod_int hkm hg.f_mem
  have hi' := gaussian_integrable.mp (hi.sub (hj.const_mul l))
  have cw : Continuous w := continuous_iff_continuousAt.mpr fun x => (hc x).2.continuousAt
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun x => (hc x).1.continuousAt
  have hw := ac_C1 (fun x => (hc x).2) ((continuous_id'.mul cw).add
    ((continuous_const.mul (hV.continuous.sub continuous_const)).mul cg))
  have hω : Continuous weight :=
    continuous_iff_continuousAt.mpr fun x => (weight_deriv x).continuousAt
  have hA := ac_C1 weight_deriv (continuous_id'.neg.mul hω)
  let F (x) := (1/2:ℝ) * (weight x * (k x * w x))
  have hF : LocalAC F := fun R hR =>
    ((hA R hR).fun_mul ((hk R hR).fun_mul (hw R hR))).const_mul (1/2:ℝ)
  have hJ := int_deriv_zero hF
    ((gaussian_integrable.mp (prod_int hkm hg.v_mem)).const_mul (1/2:ℝ)) hi' (by
      filter_upwards [hd] with x hx
      apply (((weight_deriv x).mul (hx.mul (hc x).2)).const_mul (1/2:ℝ)).congr_deriv
      simp only [Pi.sub_apply,Pi.mul_apply,cross]
      ring)
  rw [← sub_eq_zero,dot,← integral_const_mul,← integral_sub
    (cross_int hV hf.f_mem hf.v_mem hg.f_mem hg.v_mem) ((prod_int hf.f_mem hg.f_mem).const_mul l)]
  calc
    _ = ∫ x, (cross V k v g w - fun y => l * (k y * g y)) x ∂m := by
      apply integral_congr_ae
      filter_upwards [eg] with x hx
      simp only [Pi.sub_apply,cross,hx]
    _ = 0 := by rw [gaussian_integral,hJ,mul_zero]

end StableHeat.Gap
