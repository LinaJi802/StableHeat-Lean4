import checks.WeightLift

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {ρ : Ω × Mark → ℝ≥0∞}
  {G H : Ω × Mark → ℝ} {W W' : Ω → ℝ} {A : Set Ω}
variable {X Y L : Track Ω} {F F' : Edges Ω} {D J J' : Fee Ω} {c d : ℝ}
variable {X₀ Y₀ L₀ : Track Ω} {I K : Fee Ω}

variable {σ τ : Ω → ℝ}
open Joint

variable {R R' : Ω × ℝ → ℝ}

variable {U U₀ V V₀ : Track Ω} {E M : Fee Ω} {q : Ω × Mark}

variable {k : ℝ} {Z Z' : Ω → ℝ → ℝ}

variable {w : Ω} {f g : ℝ → ℝ}
local notation "θ" => age k t
local notation "λ₁" => fun x => t+k-age k t x
local notation "D₀" => withinSpan (θ u) τ R

variable {e e' : ℝ → ℝ}
local notation "I₀" => charge ρ D J
local notation "E₁" => prodOffset V Y₀ E D
local notation "J₁" => productMark V Y₀ 0 J
local notation "I₁" => charge ρ E₁ J₁

structure TrackOn (w : Ω) (a k t u v : ℝ) (X X₀ : Track Ω) (D : Fee Ω) (f g : ℝ → ℝ) : Prop where
  now : ∀ r ∈ Icc u v, X (age k t r) w = f r
  prior : ∀ᵐ r ∂volume.restrict (Ioc u v), X₀ (age k t r) w = f r
  rate : FeeOn w a k t u v D g

omit m in
lemma multiplier_panel (w : Ω) (r : ℝ) :
    panel I₁ (w,r) = fun y =>
      panel E (w,r) y * Y₀ r w + V r w * panel I₀ (w,r) y := by
  funext y
  simp only [panel,charge,prodOffset,impulse,productMark,pastValue,Pi.zero_apply]
  ring

omit m in
theorem MultiplierOn.mul (h : MultiplierOn w a k t u v V E e e')
    (hY : TrackOn w a k t u v Y Y₀ I₀ f g)
    (hi : IntegrableOn (fun x => e' x * f x + e x * g x) (Ioc u v)) :
    TrackOn w a k t u v (timesTrack V Y) (timesTrack V Y₀) I₁
      (fun x => e x * f x) (fun x => e' x * f x + e x * g x) := by
  have hh : ∀ᵐ r ∂volume.restrict (Ioc u v), V (θ r) w = e r :=
    (ae_restrict_mem measurableSet_Ioc).mono fun r hr => h.values r (Ioc_subset_Icc_self hr)
  refine ⟨fun r hr => congrArg₂ (· * ·) (h.values r hr) (hY.now r hr),
    (hh.and hY.prior).mono fun _ h => congrArg₂ (· * ·) h.1 h.2,hi,?_⟩
  filter_upwards [h.rate.panel,hY.rate.panel,hh,hY.prior] with r he hg hv hy
  unfold pace
  rw [multiplier_panel,hv,hy]
  have h₀ := he.1.mul_const (f r)
  have h₁ := hg.1.const_mul (e r)
  refine ⟨h₀.add h₁,?_⟩
  rw [integral_add h₀ h₁,integral_mul_const,integral_const_mul,← he.2,← hg.2]
  unfold pace
  ring

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.multiplier_panel
#print axioms StableHeat.Growth.Sampling.Quadratic.MultiplierOn.mul

