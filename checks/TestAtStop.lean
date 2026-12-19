import checks.TaggedFees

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

lemma tagged_bill [SFinite Q] (hs : 0 ≤ s) (a : ℝ) (τ : Ω → ℝ) (W : Ω → ℝ) (D : Fee Ω)
    (T : ℝ) :
    bill Q a s T W (paidUntil τ D) = ∫ q, tagged W s τ D q ∂roll Q a 0 T := by
  have hm : MeasurableSet {q : Ω × Mark | q.2.1 ∈ Ioc s T} :=
    measurable_snd.fst measurableSet_Ioc
  rw [bill,roll_restrict Q a s T hs le_rfl,← integral_indicator hm]
  apply integral_congr_ae
  filter_upwards [roll_time Q a 0 T] with q hq
  by_cases h : s < q.2.1
  · rw [indicator_of_mem (show q ∈ {q : Ω × Mark | q.2.1 ∈ Ioc s T} from ⟨h,hq.2⟩)]
    simp [tagged,onBand,paidUntil,after,h]
  rw [indicator_of_notMem (show q ∉ {q : Ω × Mark | q.2.1 ∈ Ioc s T} from fun he => h he.1)]
  simp [tagged,onBand,paidUntil,after,h]

def observedMove (W : Ω → ℝ) (s : ℝ) (τ : Ω → ℝ) (X : Track Ω) (w : Ω) :=
  W w * (X (τ w) w - X (min s (τ w)) w)

lemma Mean.tagged [IsFiniteMeasure Q] (hx : Trace Q ℱ T X X₀)
    (h : Mean Q ℱ a T X D) (hc : Cutoff ℱ T τ) (hs : s ∈ Icc (0:ℝ) T)
    (hw : Weight ℱ Q s W) :
    Centered Q (fun w => observedMove W s τ X w - debit a T (Quadratic.tagged W s τ D) w) := by
  have he : (fun w => W w * move (held T τ X) w s T) =ᵐ[Q] observedMove W s τ X := by
    filter_upwards [held_eq hc hx] with w hv
    simp only [observedMove,move,hv,min_eq_right (hc.range w).2]
  have hi := (hw.prod_int (move_int (hx.stopped hc) hs.1 hs.2 le_rfl)).congr he
  have hd := debit_integral (tagged_int hw hc h.int)
  have hv := (h.stopped hc hx).law _ _ hs.1 hs.2 le_rfl _ hw
  rw [value,integral_congr_ae he,tagged_bill hs.1] at hv
  exact ⟨hi.sub hd.1,by rw [integral_sub hi hd.1,hd.2,hv,sub_self]⟩

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.tagged_bill
#print axioms StableHeat.Growth.Sampling.Quadratic.Mean.tagged

