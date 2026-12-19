import checks.ObservedBill
import checks.VerifiedDiscount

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


lemma StoppedLaw.truncate (h : StoppedLaw Q N T ρ τ X X₀ D J)
    (hc : Cutoff ℱ T σ) (hs : ∀ w, σ w ≤ τ w) :
    StoppedLaw Q N T ρ σ X X₀ D J := by
  obtain ⟨U,U₀,E,I,K⟩ := h.model
  refine ⟨hc,h.past,h.mark,?_,U,U₀,E,I,K.law,?_,?_,?_,?_⟩
  · filter_upwards [h.jumps] with w hw p hp
    exact hw p ⟨hp.1,hp.2.trans (hs w)⟩
  · filter_upwards [K.current] with w hw r hr
    exact hw r ⟨hr.1,hr.2.trans_le (hs w)⟩
  · filter_upwards [K.prior] with w hw r hr
    exact hw r ⟨hr.1,hr.2.trans (hs w)⟩
  · filter_upwards [K.quiet] with w hw r hr
    exact hw r ⟨hr.1,hr.2.trans (hs w)⟩
  filter_upwards [K.offset] with q hq ht
  exact hq (ht.trans (hs q.1))

lemma GateAt.later (h : GateAt Q ℱ s event) (hst : s ≤ t)
    (hA : MeasurableSet[ℱ t] A) : GateAt Q ℱ t (fun w => w ∈ A ∧ event w) := by
  obtain ⟨W,hm,he⟩ := h
  refine ⟨A.indicator W,(hm.mono (ℱ.mono hst) le_rfl).indicator hA,?_⟩
  filter_upwards [he] with w hw
  by_cases hv : w ∈ A <;> simp [hv,hw,indicator]

omit m in
lemma PaymentOn.part (hp : PaymentOn w a k t u v X D f g 0)
    (hf : ∀ r, 0 ≤ f r) (hg : ∀ᵐ r ∂volume.restrict (Ioc u v), g r ≤ 0)
    (hs : u ≤ s) (hr : r ≤ v) : PaymentOn w a k t s r X D f g 0 := by
  have hi := Ioc_subset_Ioc hs hr
  exact ⟨fun z hz => hp.now z ⟨hs.trans hz.1,hz.2.trans hr⟩,
    ⟨hp.fee.int.mono_set hi,ae_restrict_of_ae_restrict_of_subset hi hp.fee.panel⟩,
    fun _ => hf _,integral_nonpos_of_ae (ae_restrict_of_ae_restrict_of_subset hi hg)⟩

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.StoppedLaw.truncate
#print axioms StableHeat.Growth.Sampling.Quadratic.GateAt.later
#print axioms StableHeat.Growth.Sampling.Quadratic.PaymentOn.part

