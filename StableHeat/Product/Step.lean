import StableHeat.Product.Clip

/-! One-step product inequality on a decreasing family of good histories. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

variable {h r x y z : ℝ} {ϖ : World} {V W : Values}

open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
variable {m b c k L C β ξ ε : ℝ} {j i : ℕ} {A : Set World}

variable {B D R K δ : ℝ} {F G : ℝ → World → ℝ}

variable {Y Z : ℝ → ℝ} {W₁ W₂ : Finset ℝ} {n l : ℕ}

variable {u v : State × State} {E : Set World}


def bond (a d : ℝ) (u v : States) (f g : ℝ → ℝ) (K t : ℝ) (ω : World) :=
  clip a d u f K t ω * clip a d v g K t ω
def errorAt (a d : ℝ) (u v : States) (f g : ℝ → ℝ) (K s t : ℝ) (ω : World) :=
  shake K (track a d u f ω) s t * shake K (track a d v g ω) s t
lemma error_nn (a d u v f g K s t ω) : 0 ≤ errorAt a d u v f g K s t ω :=
  mul_nonneg (shake_nn ..) (shake_nn ..)
lemma error_int (a d u v) (hf : BB f) (hg : BB g) (hK : 0 ≤ K) (s t) :
    Integrable (errorAt a d u v f g K s t) (base a) := by
  refine Integrable.of_bound ((mshake a d u hf K s t).mul
    (mshake a d v hg K s t)).aestronglyMeasurable (K*K) ?_
  exact ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs,abs_of_nonneg (error_nn ..)]
    exact mul_le_mul (cap_bound hK ..) (cap_bound hK ..) (shake_nn ..) hK

lemma clip_pay (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (u : States) (hv : Ordered v)
    (hf : Mask f L) (hg : Mask g L) (hk : 0 ≤ K)
    (hs : 0 ≤ s) (ht : s ≤ t) (hA : MeasurableSet[flow a s] A)
    (hw : ∀ ω ∈ A, inside g K (evolve a d v s ω)) :
    (∫ ω in A, clip a d u f K s ω * clip a d v g K t ω ∂base a) ≤
      (1+2*L*(t-s)) * ∫ ω in A, bond a d u v f g K s ω ∂base a := by
  have hi := clip_product a d u v hf.reg.bb hg.reg.bb hk s t
  have he := condExp_mul_of_stronglyMeasurable_left (clip_past a d u hf.reg.bb K s).stronglyMeasurable
    hi (clip_int a d v hg.reg.bb hk t)
  rw [← setIntegral_condExp ((flow a).le _) hi hA,← integral_const_mul]
  refine integral_mono_ae integrable_condExp.integrableOn
    ((clip_product a d u v hf.reg.bb hg.reg.bb hk s s).const_mul _).integrableOn ?_
  filter_upwards [ae_restrict_of_ae he,ae_restrict_of_ae (clip_cond ha hd hv hg hs ht hk),
    ae_restrict_mem ((flow a).le _ _ hA)] with ω h h' hw'
  refine h.trans_le ?_
  rw [Pi.mul_apply,bond,mul_left_comm (1+2*L*(t-s))]
  exact mul_le_mul_of_nonneg_left (h' (hw _ hw')) (cap_nn hk _)

lemma bond_nn (a d u v f g t ω) (hk : 0 ≤ K) : 0 ≤ bond a d u v f g K t ω :=
  mul_nonneg (cap_nn hk _) (cap_nn hk _)
lemma bond_int (a d u v) (hf : BB f) (hg : BB g) (hk : 0 ≤ K) (t) :
    Integrable (bond a d u v f g K t) (base a) := clip_product _ _ _ _ hf hg hk t t

lemma prod_diff (x y z w : ℝ) : z*w+x*y ≤ x*w + y*z + |z-x| * |w-y| := by
  rw [← abs_mul]
  linarith only [le_abs_self ((z-x)*(w-y))]

lemma bond_step (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hu : Ordered u) (hv : Ordered v)
    (hf : Mask f L) (hg : Mask g L) (hk : 0 ≤ K)
    (hs : 0 ≤ s) (ht : s ≤ t) (hA : MeasurableSet[flow a s] A)
    (hw : ∀ ω ∈ A, inside f K (evolve a d u s ω) ∧ inside g K (evolve a d v s ω))
    (he : E ⊆ A) :
    (∫ ω in E, bond a d u v f g K t ω ∂base a) ≤
      (1+4*L*(t-s)) * (∫ ω in A, bond a d u v f g K s ω ∂base a) +
      ∫ ω, errorAt a d u v f g K s t ω ∂base a := by
  have hi := bond_int a d u v hf.reg.bb hg.reg.bb hk t
  refine (setIntegral_mono_set hi.integrableOn (ae_of_all _ fun ω => bond_nn _ _ _ _ _ _ _ _ hk)
    (Eventually.of_forall he)).trans ?_
  have hx := bond_int a d u v hf.reg.bb hg.reg.bb hk s
  have hy := clip_product a d u v hf.reg.bb hg.reg.bb hk s t
  have hz := clip_product a d v u hg.reg.bb hf.reg.bb hk s t
  have hr := error_int a d u v hf.reg.bb hg.reg.bb hk s t
  have h := integral_mono ((hi.add hx).integrableOn (s := A)) (((hy.add hz).add hr).integrableOn)
    (fun ω => prod_diff (clip a d u f K s ω) (clip a d v g K s ω)
      (clip a d u f K t ω) (clip a d v g K t ω))
  rw [integral_add' hi.integrableOn hx.integrableOn,integral_add' (hy.add hz).integrableOn hr.integrableOn,
    integral_add' hy.integrableOn hz.integrableOn] at h
  have h₁ := clip_pay ha hd u hv hf hg hk hs ht hA (fun ω e => (hw ω e).2)
  have h₂ := clip_pay ha hd v hu hg hf hk hs ht hA (fun ω e => (hw ω e).1)
  rw [show bond a d v u g f K s = bond a d u v f g K s from funext fun _ => mul_comm _ _] at h₂
  have h₃ := setIntegral_le_integral (s := A) hr (ae_of_all _ fun _ => error_nn ..)
  linarith only [h,h₁,h₂,h₃]

end StableHeat.Cut

