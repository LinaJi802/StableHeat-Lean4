import StableHeat.Fund.Average
import StableHeat.Both.Kernels
import StableHeat.Density.Atom

/-! Averaging the moving infinite profile over its spatial centre. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


abbrev places := volume.restrict (Ioc (-1:ℝ) 1)
abbrev times := volume.restrict (Ioc (1/2:ℝ) 1)
abbrev sample := times.prod places

lemma places_size : places.real univ = 2 := by
  rw [places,measureReal_restrict_apply_univ,volume_real_Ioc]; norm_num

lemma sample_size : sample.real univ = 1 := by
  rw [sample,measureReal_def,← univ_prod_univ,Measure.prod_prod,ENNReal.toReal_mul,
    ← measureReal_def,← measureReal_def,places_size,times,measureReal_restrict_apply_univ,
    volume_real_Ioc]; norm_num

lemma small_p (h : 19/10 ≤ a) : p a ≤ 10/9 := by
  rw [p,div_le_iff₀ (show 0 < a-1 by linarith)]; linarith

lemma profile_meas {U : Type*} [MeasurableSpace U] {t x y : U → ℝ}
    (ha : a ∈ Ioo (1:ℝ) 2) (ht : Measurable t) (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun w => infiniteTest a (t w) (x w) (y w)) :=
  (ht.pow_const _).mul ((Both.F_bb ha).meas.comp ((hy.sub hx).div ht.sqrt))

lemma dilated_K (hc : 0 < c) (d) :
    Budget volume (fun x => K 2 (d+c*x)) (1/c) := by
  have hi := Levy.affine_integral hc d (K 2)
  have he : (∫ y, K 2 y) = 1 := by simpa using K_mass (t := 2) (by norm_num) 0
  rw [he,mul_comm] at hi
  have hv := (eq_div_iff hc.ne').mpr hi.symm
  refine ⟨ae_of_all _ fun _ => (K_pos (by norm_num) _).le,?_,hv.le⟩
  by_contra hh
  exact (show (0:ℝ) < 1/c by positivity).ne (by rwa [integral_undef hh] at hv)

def Envelope (a C : ℝ) := 0 < C ∧ ∀ x, StableHeat.F a x ≤ C*K 2 x

lemma space_band (ha : a ∈ Ioo (1:ℝ) 2) (hc : Envelope a C)
    (hh : 0 < h) (hr : 0 < r) (v y : ℝ) :
    Budget places (fun x => infiniteTest a (h*r) (v+√h*x) y)
      (C*h^(-p a)*r^(-γ a)) := by
  have ht := mul_pos hh hr
  have hC := hc.1
  have hu := dilated_K (show 0 < √h/√(h*r) by positivity) ((v-y)/√(h*r))
  have hb := (hu.smaller (ν := places) Measure.restrict_le_self).scale
    (show 0 ≤ (h*r)^(-p a)*C by positivity)
  have he : (h*r)^(-p a)*C*(1/(√h/√(h*r))) = C*h^(-p a)*r^(-γ a) := by
    rw [mul_rpow hh.le hr.le,sqrt_mul hh.le,γ,neg_sub,sub_eq_add_neg,rpow_add hr,
      ← sqrt_eq_rpow]
    field_simp
  rw [he] at hb
  refine hb.mono (profile_meas ha measurable_const (by fun_prop) measurable_const)
    (ae_of_all _ fun _ => (infinite_data ha ht _).nn _) (ae_of_all _ fun x => ?_)
  dsimp only [infiniteTest]
  rw [mul_assoc ((h*r)^(-p a)),show (v-y)/√(h*r)+√h/√(h*r)*x =
    -((y-(v+√h*x))/√(h*r)) by ring,K_even]
  exact mul_le_mul_of_nonneg_left (hc.2 _) (by positivity)

end StableHeat.Growth
