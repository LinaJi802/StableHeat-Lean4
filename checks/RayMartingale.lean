import checks.MixedConditional
import checks.ComparisonLoss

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

def rayV (a T x r : ℝ) := Geometric.kernel (p a) (T-r) x (F a)
def rayW (E : Geometric.Ground a) (T x r : ℝ) := Geometric.kernel (Lambda a+1/2) (T-r) x (G E)
def rayM (E : Geometric.Ground a) (T x : ℝ) (X : SPDE.Path Ω) (r : ℝ) (w : Ω) :=
  mixed (rayV a T x r) (rayW E T x r) (X r w)

def rayFiltration (ℱ : Filtration ℝ m) (T : ℝ) : Filtration (Ico (0:ℝ) T) m :=
  ⟨fun i => ℱ i.val, fun _ _ h => ℱ.mono h,fun i => ℱ.le i.val⟩

lemma offset_time (h x r : ℝ) (u : Surface) :
    offset h x u r = fun y => u (max r 0+h) (y-x) := rfl

omit m in
lemma ray_state (E : Geometric.Ground a) (x : ℝ) (hs : s ≤ t) :
    mixedTrack t (offset (T-t) x (Geometric.V a)) (offset (T-t) x (Geometric.U E)) X s =
      rayM E T x X s := by
  funext w
  simp only [mixedTrack,offset_time,max_eq_left (sub_nonneg.mpr hs),
    show t-s+(T-t) = T-s by ring]
  rfl

lemma ray_data (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) (x : ℝ) (ht : t < T) :
    Data (rayV a T x t) ∧ Data (rayW E T x t) := by
  simpa only [offset_time,max_self,zero_add] using!
    data_of_inputs (inputs_direct ha E (sub_pos.mpr ht) x) 0

lemma ray_conditional (hx : SPDE.Solution N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (E : Geometric.Ground a) (x : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < T) :
    P[rayM E T x X t | ℱ s] =ᵐ[P] rayM E T x X s := by
  have hm := mixed_conditional hx ha (inputs_direct ha E (sub_pos.mpr ht) x) hs hst le_rfl
  rwa [ray_state E x le_rfl,ray_state E x hst] at hm

theorem ray_martingale (hx : SPDE.Solution N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (E : Geometric.Ground a) (T x : ℝ) :
    Martingale (fun j : Ico (0:ℝ) T => rayM E T x X j.val) (rayFiltration ℱ T) P := by
  constructor
  · intro i
    have hi := ray_data ha E x i.property.2
    exact ((mixed_meas hi.1 hi.2).comp (hx.adapted _ i.property.1)).stronglyMeasurable
  · intro i j h
    exact ray_conditional hx ha E x i.property.1 h j.property.2

end Details

end Manuscript

#print axioms Manuscript.Details.ray_data
#print axioms Manuscript.Details.ray_conditional
#print axioms Manuscript.Details.ray_martingale
