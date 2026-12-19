import checks.RayMartingale

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson Heat Geometric Growth.Sampling.Quadratic
variable {a s t T h B δ : ℝ} {φ ψ : ℝ → ℝ} {f g : Surface}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ η : State} {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {u v : SPDE.Density Ω}
  {X Y : SPDE.Path Ω} {A : Set Ω}

def rayStart (E : Geometric.Ground a) (T x : ℝ) (μ : State) :=
  mixed (rayV a T x 0) (rayW E T x 0) μ

def rayL (E : Geometric.Ground a) (T x : ℝ) (μ : State) (X : SPDE.Path Ω) (t : ℝ) (w : Ω) :=
  rayM E T x X t w - rayStart E T x μ

def rayDrift (E : Geometric.Ground a) (T x : ℝ) (X : SPDE.Path Ω) (w : Ω) (s : ℝ) :=
  let Q := Paper.prior X w s
  transform (rayV a T x s) Q * SPDE.eval Q (levyBalance a (rayV a T x s) (rayW E T x s))

omit m in
theorem drift_zero (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a)
    (T x : ℝ) (X : SPDE.Path Ω) (w : Ω) (hs : s < T) :
    rayDrift E T x X w s = 0 := levy_drift_zero ha (ray_data ha E x hs).1 _ _

omit [IsProbabilityMeasure P] in
theorem ray_initial (hx : SPDE.Solution N μ X u) (E : Geometric.Ground a) (T x : ℝ) :
    ∀ᵐ w ∂P, rayM E T x X 0 w = rayStart E T x μ ∧ rayL E T x μ X 0 w = 0 := by
  filter_upwards [hx.initial] with w hw
  simp only [rayM,rayStart,rayL,hw,sub_self,and_self]

theorem centered_martingale (hx : SPDE.Solution N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (E : Geometric.Ground a) (T x : ℝ) :
    Martingale (fun j : Ico (0:ℝ) T => rayL E T x μ X j.val) (rayFiltration ℱ T) P :=
  (ray_martingale hx ha E T x).sub (martingale_const _ _ (rayStart E T x μ))

/-- Integrated form of lines 1159–1166, simultaneously on each compact
subinterval, and with a true martingale on the whole half-open interval. -/
theorem ray_decomposition (hx : SPDE.Solution N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (E : Geometric.Ground a) (T x : ℝ) :
    ∃ L : ℝ → Ω → ℝ, Martingale (fun j : Ico (0:ℝ) T => L j.val) (rayFiltration ℱ T) P ∧
    ∀ᵐ w ∂P, L 0 w = 0 ∧ ∀ t ∈ Ico (0:ℝ) T,
      rayM E T x X t w = rayM E T x X 0 w + L t w + (∫ s in Ioc 0 t, rayDrift E T x X w s) ∧
      rayM E T x X t w = rayM E T x X 0 w + L t w := by
  refine ⟨rayL E T x μ X,centered_martingale hx ha E T x,?_⟩
  filter_upwards [ray_initial hx E T x] with w hw
  refine ⟨hw.2,fun t ht => ?_⟩
  have he : (∫ s in Ioc 0 t, rayDrift E T x X w s) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun s hs =>
      drift_zero ha E T x X w (hs.2.trans_lt ht.2)
  rw [he,add_zero,hw.1,rayL,add_sub_cancel,and_self]

end Details

end Manuscript

#print axioms Manuscript.Details.drift_zero
#print axioms Manuscript.Details.ray_initial
#print axioms Manuscript.Details.centered_martingale
#print axioms Manuscript.Details.ray_decomposition

