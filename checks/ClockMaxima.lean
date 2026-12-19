import checks.LogMaximalBounds
import checks.RecordFees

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

variable {E : Fee Ω} {δ : ℝ} {w₀ : Ω} {p : Mark} {σ τ : Ω → ℝ}


open Joint

omit m in
lemma FeeOn.shrink {h : ℝ} {f : ℝ → ℝ} (hf : FeeOn w₀ a h t u v D f) (hr : r ≤ v) :
    FeeOn w₀ a h t u r D f :=
  ⟨hf.int.mono_set (Ioc_subset_Ioc_right hr),
    ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right hr) le_rfl) hf.panel⟩

def rMart (l : ℝ) (S : LogSample) (v : ℝ) :=
  S.R v - acc l v (fun u => (S.P u).like)
def gMart (l : ℝ) (S : LogSample) (v : ℝ) :=
  log (S.G (max (l/2) v)) - log (S.G (l/2)) - acc l v (fun u => (S.P u).gap)

def crosses (g : ℝ → LogSample → ℝ → ℝ) (l d : ℝ) (S : LogSample) :=
  ∃ v ∈ Icc (l/2) (S.stop l), d < |g l S v|

lemma real_event_bound {g : ℝ → LogSample → ℝ → ℝ} {l d h : ℝ} {S : Ω → LogSample}
    {Y : Track Ω} [IsFiniteMeasure Q]
    (h₁ : ∀ᵐ w ∂Q, ∀ v ∈ Icc (l/2) ((S w).stop l),
      age h t v ∈ Icc 0 (σ w) ∧ Y (age h t v) w = g l (S w) v) :
    Q.real {w | crosses g l d (S w)} ≤ Q.real (exceeds d Y σ) := by
  refine ENNReal.toReal_mono (measure_ne_top Q _) (measure_mono_ae ?_)
  filter_upwards [h₁] with w hw he
  obtain ⟨v,hv,h⟩ := he
  exact ⟨_,(hw v hv).1,by rw [(hw v hv).2]; exact h⟩

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.FeeOn.shrink
#print axioms StableHeat.Growth.Sampling.Quadratic.real_event_bound

