import checks.PastWeights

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

def aggregate (W : Ω → ℝ) (F : Edges Ω) (n : ℕ) (s t : ℝ) (w : Ω) :=
  splitSum (fun l r => W w * F w l r) n s t

def impulse (ρ : Ω × Mark → ℝ≥0∞) (J : Fee Ω) (q : Ω × Mark) :=
  (ρ q).toReal * J q

def bill (Q : Measure Ω) (a s t : ℝ) (W : Ω → ℝ) (D : Fee Ω) :=
  ∫ q, W q.1 * D q ∂roll Q a s t

def value (Q : Measure Ω) (s t : ℝ) (W : Ω → ℝ) (X : Track Ω) :=
  ∫ w, W w * move X w s t ∂Q

structure Claim (Q : Measure Ω) (N : Noise a P ℱ) (W : Ω → ℝ) (s t : ℝ)
    (F : Edges Ω) (J : Fee Ω) (c : ℝ) : Prop where
  mark : MarkReal ℱ J
  jumps : ∀ᵐ w ∂Q, ∀ p : Mark, p.1 ∈ Ioc s t → N.N w {p} ≠ 0 →
    Tendsto (fun n => termAt (F w) n s t p.1) atTop (𝓝 (J (w,p)))
  int : ∀ n, Integrable (aggregate W F n s t) Q
  lim : Tendsto (fun n => ∫ w, aggregate W F n s t w ∂Q) atTop (𝓝 c)

theorem Claim.lower [IsProbabilityMeasure P] (h : Claim Q N W s t F J c)
    (C₀ : Balance N Q T ρ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hw : Weight ℱ Q s W) (hn : ∀ᵐ w ∂Q, 0 ≤ W w)
    (hF : ∀ᵐ w ∂Q, Fine s t (F w)) (hJ : Integrable (impulse ρ J) (roll Q a s t)) :
    bill Q a s t W (impulse ρ J) ≤ c := by
  let K := fun q : Ω × Mark => (if s < q.2.1 then W q.1 else 0) * J q
  have he : (fun q : Ω × Mark => W q.1 * impulse ρ J q) =ᵐ[roll Q a s t]
      fun q => (ρ q).toReal * K q := by
    filter_upwards [roll_time Q a s t] with q hq
    simp only [K,ite_eq_left hq.1,impulse]
    ring
  unfold bill
  rw [integral_congr_ae he]
  refine expected_lower C₀ hs hst ht (F := fun w l r => W w * F w l r) ?_
    ((MarkReal.gate hw.past).mul h.mark) ((hw.lift hJ).congr he) ?_ h.int h.lim
  · filter_upwards [hn,hF] with w hw hf l r h₀ h₁ h₂
    exact mul_nonneg hw (hf _ _ h₀ h₁ h₂)
  · filter_upwards [h.jumps] with w hw p hp h₀
    simp only [K,ite_eq_left hp.1]
    exact (hw p hp h₀).const_mul _

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.Claim.lower

