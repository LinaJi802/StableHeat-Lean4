import checks.WindowSuper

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


lemma KnownAt.exhaust {F : ℕ → Ω → ℝ} (h : ∀ n, KnownAt Q ℱ s (F n))
    (he : ∀ᵐ w ∂Q, ∀ᶠ n in atTop, F n w = W w) : KnownAt Q ℱ s W := by
  choose X hm hx using h
  refine ⟨_,Measurable.liminf hm,?_⟩
  filter_upwards [he,ae_all_iff.mpr hx] with w hw hh
  have ht : Tendsto (fun n => X n w) atTop (𝓝 (W w)) :=
    tendsto_const_nhds.congr' (hw.mono fun n hn => hn.symm.trans (hh n).symm)
  exact ht.liminf_eq

variable {τₙ : ℕ → Ω → ℝ}
local notation "P₀" => discountedPi event C u σ j₀ Z
local notation "Pₙ" => fun n => discountedPi event C u (τₙ n) j₀ Z

omit m in
lemma same_cut (ht : τ w = σ w) :
    discountedPi event C u τ j₀ Z s w = P₀ s w := by
  simp only [discountedPi,ht]

omit m in
lemma splice_nn (ht : τ w ≤ σ w) (hs : s ≤ r) :
    0 ≤ P₀ s w + (discountedPi event C u τ j₀ Z r w - discountedPi event C u τ j₀ Z s w) := by
  have hn := discount_nn event C u τ j₀ Z r w
  rcases le_total s (τ w) with he|he
  · have h : discountedPi event C u τ j₀ Z s w = P₀ s w := by
      simp only [discountedPi,min_eq_left he,min_eq_left (he.trans ht)]
    rw [h,add_sub_cancel]
    exact hn
  · have h : discountedPi event C u τ j₀ Z r w = discountedPi event C u τ j₀ Z s w := by
      simp only [discountedPi,min_eq_right he,min_eq_right (he.trans hs)]
    rw [h,sub_self,add_zero]
    exact discount_nn ..

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.KnownAt.exhaust
#print axioms StableHeat.Growth.Sampling.Quadratic.same_cut
#print axioms StableHeat.Growth.Sampling.Quadratic.splice_nn

