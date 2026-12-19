import checks.WindowPayments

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

structure SafeReward (a C b l u v : ℝ) (j f g : ℝ → ℝ) : Prop where
  range : ∀ x ∈ Icc u v, f x ∈ Icc 0 1
  sign : ∀ᵐ x ∂volume.restrict (Ioc u v), g x ≤ 0
  int : IntegrableOn (productDrift a C b l u j f g) (Ioc u v)

omit m in
lemma SafeReward.cap (h : SafeReward a C b l u v j f g)
    (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 < C) (hb : 1 < b)
    (hh : CostCurve R w k t u l v j) :
    (∫ x in Ioc u v, productDrift a C b l u j f g x) ≤ 2 :=
  product_cap ha hc hb hh.time hh.int hh.nn h.int
    ((ae_restrict_mem measurableSet_Ioc).and h.sign |>.mono fun x he =>
      ⟨h.range x (Ioc_subset_Icc_self he.1),he.2⟩)

omit m in
lemma MultiplierOn.survival
    (h : MultiplierOn w a k t u v V E (weightAt a C b l u j) (weightRate a C b l u j))
    (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 < C) (hb : 1 < b)
    (hh : CostCurve R w k t u l v j)
    (hY : TrackOn w a k t u v Y Y₀ I₀ f g)
    (hd : SafeReward a C b l u v j f g) :
    PaymentOn w a k t u v (timesTrack V Y) I₁ (reward a C b l u j f)
      (productDrift a C b l u j f g) 2 := by
  have hr := h.mul hY hd.int
  exact ⟨hr.now,hr.rate,fun h => (reward_range ha hc hb hh.nn hh.time
    (hd.range v ⟨h.le,le_rfl⟩)).1,hd.cap ha hc hb hh⟩

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.SafeReward.cap
#print axioms StableHeat.Growth.Sampling.Quadratic.MultiplierOn.survival

