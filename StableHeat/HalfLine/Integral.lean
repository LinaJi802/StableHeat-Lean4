import StableHeat.HalfLine.Noise

/-! Local compensated stochastic integrals using only nonnegative-time elementary integrands and convergence in probability. -/
noncomputable section
namespace StableHeat.HalfLine
open Set Real MeasureTheory ProbabilityTheory Function Filter Topology Poisson SPDE
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {𝓖 : Filtration ℝ≥0 m} {a s t : ℝ} {A : Set Ω}

/-- Finite sums over successive non-overlapping time intervals.
A selection may be made according to any event already known at the left endpoint. -/
inductive Schedule (a : ℝ) (𝓖 : Filtration ℝ≥0 m) (T : ℝ≥0) : ℝ≥0 → Poisson.Field Ω → Prop
  | zero (r) : Schedule a 𝓖 T r (fun _ _ => 0)
  | branch {r F G} (B : Set Ω) [DecidablePred (· ∈ B)] (hB : MeasurableSet[𝓖 r] B)
      (hF : Schedule a 𝓖 T r F) (hG : Schedule a 𝓖 T r G) :
      Schedule a 𝓖 T r (B.piecewise F G)
  | cons {r v F} (hr : r ≤ v) (hv : v ≤ T)
      {f : Mark → ℝ} (h : Slab a r v f) (tail : Schedule a 𝓖 T v F) :
      Schedule a 𝓖 T r (fun ω p => f p + F ω p)

variable {r T : ℝ≥0} {F : Poisson.Field Ω} {Z : Ω → ℝ}

lemma Schedule.plan (h : Schedule a 𝓖 T r F) : Plan a (extendTime 𝓖) T r F := by
  induction h with
  | zero => exact .zero _
  | @branch r _ _ B _ hB _ _ ih ik =>
    refine .branch B ?_ ih ik
    change MeasurableSet[𝓖 (r:ℝ).toNNReal] B
    rw [Real.toNNReal_coe]
    exact hB
  | @cons r v _ hr hv _ h _ ih => exact .cons r.coe_nonneg hr hv h ih

lemma schedule (h : Plan a (extendTime 𝓖) T s F) :
    Schedule a 𝓖 T s.toNNReal F := by
  induction h with
  | zero => exact .zero _
  | branch B hB _ _ ih ik => exact .branch B hB ih ik
  | @cons s r _ hs hr ht f hf _ ih =>
    have hn := hs.trans hr
    refine .cons (Real.toNNReal_mono hr) ?_ ?_ ih
    · change (r.toNNReal:ℝ) ≤ _
      rwa [Real.coe_toNNReal _ hn]
    · rwa [Real.coe_toNNReal _ hs,Real.coe_toNNReal _ hn]

theorem schedule_iff :
    Schedule a 𝓖 T r F ↔ Plan a (extendTime 𝓖) T r F :=
  ⟨Schedule.plan,fun h => by simpa only [Real.toNNReal_coe] using schedule h⟩

def Compensated (R : Rain a P 𝓖) (T : ℝ≥0) (F : Poisson.Field Ω) (Z : Ω → ℝ) :=
  Measurable (uncurry F) ∧
  (∀ᵐ w ∂P, Integrable (fun p => smallLarge (F w p)) (intensity a)) ∧
  ∃ D : ℕ → Poisson.Field Ω, (∀ n, Schedule a 𝓖 T 0 (D n)) ∧
    TendstoInMeasure P (fun n => discrepancy a (D n) F) atTop (fun _ => 0) ∧
    TendstoInMeasure P (fun n w =>
      (∫ p, D n w p ∂R.N w) - ∫ p, D n w p ∂intensity a) atTop Z

variable [IsProbabilityMeasure P] {R : Rain a P 𝓖}

theorem compensated_iff :
    Compensated R T F Z ↔ ProbIntegral R.extend.toNoise 0 T F Z := by
  unfold Compensated ProbIntegral
  simp only [schedule_iff,NNReal.coe_zero]
  rfl

theorem Compensated.unique {Y : Ω → ℝ} (h : Compensated R T F Z) (k : Compensated R T F Y) :
    Z =ᵐ[P] Y := (compensated_iff.mp h).unique (compensated_iff.mp k) T.coe_nonneg

end StableHeat.HalfLine

