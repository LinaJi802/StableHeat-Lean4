import checks.StateAtRandomTime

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


/-- A measurable version at the stated physical time, under the changed law. -/
def KnownAt (Q : Measure Ω) (ℱ : Filtration ℝ m) (s : ℝ) (F : Ω → ℝ) :=
  ∃ X : Ω → ℝ, Measurable[ℱ s] X ∧ X =ᵐ[Q] F

lemma KnownAt.mul (h : KnownAt Q ℱ s W) (g : KnownAt Q ℱ s W') :
    KnownAt Q ℱ s (fun w => W w*W' w) := by
  obtain ⟨X,hx,he⟩ := h
  obtain ⟨Y,hy,hf⟩ := g
  exact ⟨_,hx.mul hy,he.mul hf⟩

lemma KnownAt.read (h : KnownAt Q ℱ s W) : AEMeasurable W Q := by
  obtain ⟨X,hx,he⟩ := h
  exact ⟨X,hx.mono (ℱ.le _) le_rfl,he.symm⟩

lemma KnownAt.exp (h : KnownAt Q ℱ s W) :
    KnownAt Q ℱ s (fun w => Real.exp (W w)) := by
  obtain ⟨X,hx,he⟩ := h
  exact ⟨_,hx.exp,he.mono fun _ h => congrArg Real.exp h⟩

omit m in
lemma cost_at (hh : ReadsCost R w k t u v j) (hk : 0 < k) (ht : 0 ≤ t)
    (hi : IntegrableOn j (Ioc u v))
    (hu : 0 ≤ u) (he : τ w = θ v) (s : ℝ) :
    built (withinSpan (θ u) τ (unitsRate k t R)) (θ s) w =
      Sampling.debit u j (max u (min s v)) := by
  have h' := hh.units hk ht hi
  have h₁ := (span_endpoints hk ht).2.1.symm.trans_le ((age_monotone hk ht).monotone hu)
  have h₂ := (age_monotone hk ht).monotone
  have hl : Ioc (0:ℝ) (θ s) ∩ Ioc (θ u) (τ w) = Ioc (θ u) (θ (min s v)) := by
    rw [he,h₂.map_min]
    ext x
    simp only [mem_inter_iff,mem_Ioc,le_min_iff]
    grind
  have hx : (fun x => withinSpan (θ u) τ (unitsRate k t R) (w,x)) =
      (Ioc (θ u) (τ w)).indicator (fun x => unitsRate k t R (w,x)) := by
    funext x
    simp only [withinSpan,indicator,mem_Ioc]
  rw [built,hx,setIntegral_indicator measurableSet_Ioc,hl,
    ((h'.part (min_le_right s v)).time hk ht).2,Sampling.debit]
  rcases le_total u (min s v) with h|h
  · rw [max_eq_right h]
  rw [max_eq_left h,Ioc_eq_empty_of_le h,Ioc_self]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.KnownAt.mul
#print axioms StableHeat.Growth.Sampling.Quadratic.KnownAt.read
#print axioms StableHeat.Growth.Sampling.Quadratic.KnownAt.exp
#print axioms StableHeat.Growth.Sampling.Quadratic.cost_at

