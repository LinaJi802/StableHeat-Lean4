import StableHeat.Stop.Adjacent

/-! The equation on a dyadic grid stopped at the first point above the stopping time. -/
noncomputable section
namespace StableHeat.Joint
open Real Set MeasureTheory Filter Topology Poisson Cloud Loeb
open scoped ENNReal NNReal BoundedContinuousFunction
open SPDE Heat
variable {a s t r h ε C : ℝ} {μ ν : State} {d : ℕ → ℝ} {f g : ℝ → ℝ}

open SPDE.Grid Function
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {P : Measure Ω} {N₀ : Noise a P ℱ}
  {X : Path Ω} {u : Density Ω} {σ : Ω → ℝ} {v b : ℝ}


lemma stop_le (hσ : IsStoppingTime ℱ (fun w => (σ w : WithTop ℝ))) (s) :
    MeasurableSet[ℱ s] {w | σ w ≤ s} := by
  simpa only [WithTop.coe_le_coe] using hσ.measurableSet_le s

lemma stop_meas (hσ : IsStoppingTime ℱ (fun w => (σ w : WithTop ℝ))) : Measurable σ :=
  measurable_of_Iic fun s => ℱ.le s _ (stop_le hσ s)

def upperField (a : ℝ) (u : Density Ω) (f : ℝ → ℝ) (σ : Ω → ℝ) (n : ℕ) (s t : ℝ) (w : Ω) :=
  source a u f s (upperTime n s t (σ w)) w

def upperOutput (X : Path Ω) (f : ℝ → ℝ) (σ : Ω → ℝ) (n : ℕ) (s t : ℝ) (w : Ω) :=
  output X f s (upperTime n s t (σ w)) w

lemma stop_grid (hc : ∀ w, IsCadlag (fun r => X (max r 0) w)) (hf : Test f)
    (hσ : IsStoppingTime ℱ (fun w => (σ w : WithTop ℝ)))
    (he : ∀ s ≥ 0, ∀ t ≥ s, IsIntegral N₀ (∀ x, 0 ≤ f x) s t (source a u f s t)
      (output X f s t)) (n : ℕ) (hs : 0 ≤ s) (hst : s ≤ t) :
    IsIntegral N₀ (∀ x, 0 ≤ f x) s t (upperField a u f σ n s t) (upperOutput X f σ n s t) := by
  classical
  induction n generalizing s t with
  | zero =>
    let D := {w | σ w ≤ s}
    have hh := IsIntegral.branch D (stop_le hσ s) (Poisson.zero N₀ _ s t) (he s hs t hst)
    convert hh using 1
    · ext w : 1
      by_cases hw : σ w ≤ s <;> simp [upperField,upperTime,D,hw]
    · ext w
      by_cases hw : σ w ≤ s <;> simp [upperOutput,upperTime,D,hw]
  | succ n ih =>
    have h₁ : s ≤ (s+t)/2 := by linarith
    have h₂ : (s+t)/2 ≤ t := by linarith
    have hh := (ih hs h₁).join (ih (hs.trans h₁) h₂) hs h₁ h₂
    convert hh using 1
    · ext w p
      unfold upperField
      rw [(upper_split n hst _).1,(upper_split n hst _).2]
      exact (split_source _ _ _ _ _ h₁).symm
    · ext w
      unfold upperOutput
      rw [(upper_split n hst _).1,(upper_split n hst _).2]
      exact (split_output hf (hc w) hs h₁ _).symm

end StableHeat.Joint

