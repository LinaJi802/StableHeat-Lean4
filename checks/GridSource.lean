import checks.SmoothTests

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson Joint
variable {a h x y τ T s t r C B : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ η : State} {ℱ : Filtration ℝ m}
  {N₀ : Poisson.Noise a P ℱ} {X Y : SPDE.Path Ω} {u v : SPDE.Density Ω}
  {f g d : SPDE.Surface} {φ : ℝ → ℝ} {Z : Ω → ℝ}
open SPDE.Grid

def leftField (f : SPDE.Surface) (s t : ℝ) (k : ℕ) : SPDE.Surface :=
  fun r => f (cell k s t r).1

omit m in
lemma grid_split (a s t : ℝ) (u : SPDE.Density Ω) (f : SPDE.Surface) (k : ℕ) :
    let v := (s+t)/2
    (fun w p => movingSource a u (leftField f s v k) s v w p +
      movingSource a u (leftField f v t k) v t w p) =
      movingSource a u (leftField f s t (k+1)) s t := by
  ext w p
  have hup : p.1 ≤ (s+t)/2 → s < p.1 → p.1 ≤ t := by intro h h'; linarith
  have hlow : ¬ p.1 ≤ (s+t)/2 → p.1 ≤ t → s < p.1 := by intro h h'; linarith
  by_cases h : p.1 ≤ (s+t)/2
  · by_cases hr : s < p.1
    · simp [movingSource,leftField,cell,h,hr,hup h hr,not_lt.mpr h]
    simp [movingSource,h,hr,not_lt.mpr h]
  by_cases hr : p.1 ≤ t
  · simp [movingSource,leftField,cell,h,hr,hlow h hr,lt_of_not_ge h]
  simp [movingSource,h,hr]

theorem grid_source (hx : SPDE.Solution N₀ μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hc : SPDE.Curve T f d) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (k : ℕ) :
    LocalIntegral N₀ s t (movingSource a u (leftField f s t k) s t)
      (fun w => approxI (SPDE.path X w) T T f d s t k) := by
  induction k generalizing s t with
  | zero =>
    apply (smooth_test hx ha hs hst (hc.smooth _ ⟨hs,hst.trans ht⟩)).congr
    refine ae_of_all _ fun w => ?_
    simp only [Joint.output,approxI,SPDE.path,change,Grid.block,temporal,Grid.sample,cell,spatial,Lap,
      drift,min_eq_left ht,min_eq_left (hst.trans ht)]
    rw [← hc.evolve _ hs _ ⟨hst,ht⟩]
    ring
  | succ k ih =>
    have h₁ : s ≤ (s+t)/2 := by linarith
    have h₂ : (s+t)/2 ≤ t := by linarith
    have hl := ih hs h₁ (h₂.trans ht)
    have hr := ih (hs.trans h₁) h₂ ht
    rw [← grid_split]
    apply (hl.join hr hs h₁ h₂).congr
    filter_upwards [hx.cadlag] with w hw
    exact (hc.telescopes (q := SPDE.path X w) hw hs hst ht T k).symm

end Details

end Manuscript

#print axioms Manuscript.Details.grid_split
#print axioms Manuscript.Details.grid_source

