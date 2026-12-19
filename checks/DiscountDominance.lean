import checks.ObservableQuotient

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
variable {b l : ℝ} {j : ℝ → ℝ}
open Classical
variable {event : Ω → Prop} {j₀ : Ω → ℝ → ℝ}


lemma stopped_difference {f g : ℝ → ℝ}
    (hs : u ≤ s) (hr : s ≤ r) (hg : ∀ᵐ x ∂volume.restrict (Ioc u v), g x ≤ 0) :
    f (max u (min r v)) - f (max u (min s v)) ≤ fluctuation s (min r v) f g := by
  rcases le_total v s with h|h
  · rw [min_eq_right (h.trans hr),min_eq_right h,sub_self,fluctuation,max_eq_left h,sub_self,
      Ioc_eq_empty_of_le h,setIntegral_empty,sub_zero]
  have ht := le_min hr h
  rw [min_eq_left h,max_eq_right hs,max_eq_right (hs.trans ht),fluctuation,max_eq_right ht]
  exact le_sub_iff_add_le.mpr (add_le_of_nonpos_right (integral_nonpos_of_ae (ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Ioc hs (min_le_right _ _)) hg)))

local notation "P₀" => discountedPi event C u σ j₀ Z
local notation "P₁" => fun (s r : ℝ) (w : Ω) => fluctuation s (min r (σ w))
    (reduced C u (j₀ w) (Z w)) (reducedDrift C u (j₀ w) (Z w) (Z' w))

variable [IsProbabilityMeasure P] [IsFiniteMeasure Q]

variable (h : GatedSpan Q N T ρ τ σ k t u l event j₀)
    (hc : 0 ≤ C) (hY : StoppedLaw Q N T ρ τ Y Y₀ D J)
    (hp : ∀ᵐ w ∂Q, event w →
      TrackOn w a k t u (σ w) Y Y₀ (charge ρ D J) (fun x => exp (Z w x)) (Z' w) ∧
      IntegrableOn (reducedDrift C u (j₀ w) (Z w) (Z' w)) (Ioc u (σ w)) ∧
      ∀ᵐ x ∂volume.restrict (Ioc u (σ w)), Z' w x ≤ C*(1+j₀ w x)*exp (Z w x))
include h hc hY hp

theorem GatedSpan.discount_domination (hs : u ≤ s) (hr : s ≤ r) (ht : θ r ≤ T)
    (hA : MeasurableSet[ℱ (θ s)] A) :
    ∃ F, Centered Q F ∧ ∀ᵐ w ∂Q, A.indicator (P₀ r) w - A.indicator (P₀ s) w ≤ F w := by
  have h₁ := h.conditional hc hY hp hs hr ht hA
  refine ⟨(fun w => @ite ℝ (w ∈ A ∧ event w) (Classical.propDecidable _) (fluctuation s (min r (σ w))
      (reduced C u (j₀ w) (Z w)) (reducedDrift C u (j₀ w) (Z w) (Z' w))) 0),h₁,?_⟩
  filter_upwards [hp] with w hw
  by_cases ha : w ∈ A
  · by_cases he : event w
    · simp only [indicator_of_mem ha,discountedPi,ha,he,ite_true,and_self]
      exact stopped_difference hs hr ((hw he).2.2.mono fun _ h => reduction_drift h _)
    simp [indicator_of_mem ha,discountedPi,he]
  simp [ha]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.stopped_difference
#print axioms StableHeat.Growth.Sampling.Quadratic.GatedSpan.discount_domination

