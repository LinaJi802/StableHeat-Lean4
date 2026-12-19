import checks.WindowOrder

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


/-- Restrict the time-changed filtration to the closed observation window. -/
def windowFiltration (ℱ : Filtration ℝ m) (hk : 0 < k) (ht : 0 ≤ t) (u l : ℝ) :
    Filtration (Icc u l) m :=
  ⟨fun r => ℱ (θ r.1), fun _ _ hij => ℱ.mono ((age_monotone hk ht).monotone hij),
    fun _ => ℱ.le _⟩

theorem Falling.supermartingale {X : ℝ → Ω → ℝ} [IsFiniteMeasure Q]
    (h : Falling Q ℱ k t u l X) (hk : 0 < k) (ht : 0 ≤ t) :
    ∃ F : Icc u l → Ω → ℝ, Supermartingale F (windowFiltration ℱ hk ht u l) Q ∧
      (∀ s w, 0 ≤ F s w) ∧ (∀ s, F s =ᵐ[Q] X s.1) := by
  choose Y hm he using fun s : Icc u l => h.known s.1 s.2
  let F (s : Icc u l) (w : Ω) := max 0 (Y s w)
  have hF (s) : F s =ᵐ[Q] X s.1 := by
    filter_upwards [he s] with w hw
    exact (max_eq_right ((h.nn _ s.2 w).trans_eq hw.symm)).trans hw
  refine ⟨F,?_,fun _ _ => le_max_left ..,hF⟩
  have hsub : Submartingale (-F) (windowFiltration ℱ hk ht u l) Q := by
    apply submartingale_of_setIntegral_le
    · exact fun s => ((measurable_const.max (hm s)).neg).stronglyMeasurable
    · exact fun s => ((h.int _ s.2).congr (hF s).symm).neg
    intro i j hij A hA
    simp only [Pi.neg_apply,integral_neg,neg_le_neg_iff]
    rw [integral_congr_ae (ae_restrict_of_ae (hF i)),integral_congr_ae (ae_restrict_of_ae (hF j))]
    exact h.order _ _ i.2.1 hij j.2.2 A hA
  simpa only [neg_neg] using hsub.neg

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.windowFiltration
#print axioms StableHeat.Growth.Sampling.Quadratic.Falling.supermartingale

