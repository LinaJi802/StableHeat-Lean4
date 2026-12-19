import checks.EarlierStops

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


variable [IsProbabilityMeasure P] [IsFiniteMeasure Q]

theorem GatedSpan.conditional (h : GatedSpan Q N T ρ τ σ k t u l event j₀)
    (hc : 0 ≤ C) (hY : StoppedLaw Q N T ρ τ Y Y₀ D J)
    (hp : ∀ᵐ w ∂Q, event w →
      TrackOn w a k t u (σ w) Y Y₀ I₀ (fun x => exp (Z w x)) (Z' w) ∧
      IntegrableOn (reducedDrift C u (j₀ w) (Z w) (Z' w)) (Ioc u (σ w)) ∧
      ∀ᵐ x ∂volume.restrict (Ioc u (σ w)), Z' w x ≤ C*(1+j₀ w x)*exp (Z w x))
    (hs : u ≤ s) (hr : s ≤ r) (ht : θ r ≤ T) (hA : MeasurableSet[ℱ (θ s)] A) :
    Centered Q (fun w => @ite ℝ (w ∈ A ∧ event w) (Classical.propDecidable _) (fluctuation s (min r (σ w))
      (reduced C u (j₀ w) (Z w)) (reducedDrift C u (j₀ w) (Z w) (Z' w))) 0) := by
  obtain ⟨R,hm,hh⟩ := h.cost
  obtain ⟨V,E,hV,he⟩ := (discount_rule hc u l).lift h.alpha h.step h.time h.start
    h.balance h.cut h.equal hm hh
  have hv := (age_monotone h.step h.time).monotone
  have ha : θ s ∈ Icc (0:ℝ) T := ⟨h.range.1.trans (hv hs),(hv hr).trans ht⟩
  have hf := (Cutoff.constant (s := θ r) ⟨ha.1.trans (hv hr),ht⟩ ℱ).take h.cut
  have h' := (hV.mul hY h.balance).truncate hf (fun _ => min_le_right _ _)
  refine h'.gated (σ := fun w => min r (σ w)) h.balance h.finite h.step h.time (h.start.trans hs)
    ha (h.flag.later (hv hs) hA) ?_ le_rfl ?_
  · filter_upwards [h.equal] with w hw
    rw [hw,hv.map_min]
  filter_upwards [hp,he] with w hw h₀ h₁
  obtain ⟨hy,hi,hd⟩ := hw h₁.2
  exact (h₀.discount hy hi hd).part (fun _ => mul_nonneg (exp_pos _).le (exp_pos _).le)
    (hd.mono fun _ h => reduction_drift h _) hs (min_le_right _ _)

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.GatedSpan.conditional

