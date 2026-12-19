import checks.GatedMean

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

omit m in
lemma MultiplierOn.discount
    (h : MultiplierOn w a k t u v V E (reduction C u j) (reductionRate C u j))
    (hY : TrackOn w a k t u v Y Y₀ I₀ (fun x => exp (f x)) g)
    (hi : IntegrableOn (reducedDrift C u j f g) (Ioc u v))
    (hd : ∀ᵐ x ∂volume.restrict (Ioc u v), g x ≤ C*(1+j x)*exp (f x)) :
    PaymentOn w a k t u v (timesTrack V Y) I₁ (reduced C u j f)
      (reducedDrift C u j f g) 0 := by
  have hr := h.mul hY hi
  exact ⟨hr.now,hr.rate,fun _ => mul_nonneg (exp_pos _).le (exp_pos _).le,
    integral_nonpos_of_ae (hd.mono fun _ h => reduction_drift h _)⟩

lemma product_cap (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 < C) (hb : 1 < b)
    (hv : v ≤ l) (hj : IntegrableOn j (Ioc u v))
    (hn : ∀ᵐ x ∂volume.restrict (Ioc u v), 0 ≤ j x)
    (hi : IntegrableOn (productDrift a C b l u j f g) (Ioc u v))
    (hd : ∀ᵐ x ∂volume.restrict (Ioc u v), f x ∈ Icc 0 1 ∧ g x ≤ 0) :
    (∫ x in Ioc u v, productDrift a C b l u j f g x) ≤ 2 := by
  obtain ⟨hh,ht⟩ := (survival_rule ha hc hb l u).int hv hj hn
  refine (integral_mono_ae hi hh.abs ?_).trans ht
  filter_upwards [hd,ae_restrict_mem measurableSet_Ioc] with x hx hu
  have hχ := chi_range (price_pos hb a)
    (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hu.2) hn)
  have hm : 0 ≤ weightAt a C b l u j x := mul_nonneg (exp_pos _).le hχ.1
  apply (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hm hx.2)).trans
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) hx.1.1).trans
    (mul_le_of_le_one_right (abs_nonneg _) hx.1.2)

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.MultiplierOn.discount
#print axioms StableHeat.Growth.Sampling.Quadratic.product_cap

