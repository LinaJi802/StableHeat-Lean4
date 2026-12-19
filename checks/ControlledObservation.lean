import checks.ConditionalRate

noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d h s t r T L K ε δ k x y C : ℝ} {f g : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u v} {D : ℝ → Ω → ℝ} {m₀ : ℝ} {U : Ω → ℝ}


namespace Dyadic
open Mix (grid grid_pos grid_le grid_anti grid_succ grid_zero grid_ratio)
variable {z V B ξ j₀ : ℝ} {φ ψ : ℝ → ℝ} {F G : Surface} {J i j : ℕ}


variable {D₁ D₂ : ℝ → Ω → ℝ} {O R B' O₂ R₂ : Ω × ℝ → ℝ}

/-- Bounded observation with an absolutely continuous predictable drift.
O is its predictable version for time integration, R the rate. -/
structure Signal (Q : Measure Ω) (ℱ : Filtration ℝ m) (T : ℝ) (D : ℝ → Ω → ℝ)
    (O R : Ω × ℝ → ℝ) (B : ℝ) : Prop where
  time : 0 ≤ T
  positive : 0 ≤ B
  read : ∀ r ∈ Icc 0 T, Measurable[ℱ r] (D r)
  unit : ∀ r ∈ Icc 0 T, ∀ w, D r w ∈ Icc 0 1
  past : Past ℱ O
  version : ∀ᵐ q ∂clock Q 0 T, O q = D q.2 q.1
  cost : Past ℱ R
  cap : ∀ᵐ q ∂clock Q 0 T, |R q| ≤ B
  law : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → ∀ A, MeasurableSet[ℱ s] A →
    Balance (Q.restrict A) s t D R

def readDensity (T : ℝ) (F : Surface) (v : Density Ω) (q : Ω × ℝ) :=
  exp (-pair (v q.2 q.1) (F (T-q.2)))

omit [IsProbabilityMeasure P] in
lemma density_pred (hv : Predictable ℱ v) (hF : Flow F Ito.zero) (T) :
    Past ℱ (readDensity T F v) := by
  have hp := past_time ℱ
  let _ := pred ℱ
  exact (mPair (U := fun w : ℝ × Ω => v w.1 w.2)
    (F := fun w : ℝ × Ω => F (T-w.1))
    (hF.base.meas.comp ((measurable_const.sub (hp.comp measurable_fst)).prodMk measurable_snd))
    hv).neg.exp


local notation "Q₀" => shifted P X Y m₀
local notation "Mₜ" => capital X Y
variable (W : Share H m₀)

local notation "r₀" => driftRate a T F u v
local notation "D₀" => reading Y T F
local notation "g₀" => flux a T F u v

include W in
theorem signal (hF : Flow F Ito.zero) (hT : T ∈ Icc (0:ℝ) 1) (hc : 0 ≤ C)
    (hb : ∀ r ∈ Icc 0 T, ∀ x, F (T-r) x ≤ C) :
    Signal Q₀ ℱ T D₀ (readDensity T F v) r₀ (C^(a-1)) := by
  refine ⟨hT.1,rpow_nonneg hc _,fun _ hr => reading_meas H hF T hr.1,
    fun r _ _ => obs_mem _ ⟨hF.base.bb (T-r),hF.nn _⟩,density_pred H.low.predictable hF T,
    ?_,drift_pred H hF T,drift_on_clock (m₀ := m₀) H hF le_rfl hT.2 hb,
    fun _ _ hs hs' ht _ hA => rate_identity W hF hs hs' ht hT.2 hA⟩
  have ha : Q₀ ≪ P := withDensity_absolutelyContinuous _ _
  have hi : clock Q₀ 0 T ≪ clock P 0 T := ha.prod Measure.AbsolutelyContinuous.rfl
  filter_upwards [hi.ae_le ((H.low.shrink hT.2).slices (le_refl (0:ℝ)))] with q hq
  rw [readDensity,reading,observe,hq.eval]

end Dyadic

end StableHeat.Growth

#print axioms StableHeat.Growth.Dyadic.Signal
#print axioms StableHeat.Growth.Dyadic.density_pred
#print axioms StableHeat.Growth.Dyadic.signal

