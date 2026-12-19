import checks.RegularTrack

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

structure Mean (Q : Measure Ω) (ℱ : Filtration ℝ m) (a T : ℝ)
    (X : Track Ω) (D : Fee Ω) : Prop where
  int : Integrable D (roll Q a 0 T)
  law : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → ∀ W, Weight ℱ Q s W →
    value Q s t W X = bill Q a s t W D

def mainSquare (X : Track Ω) (t : ℝ) (w : Ω) := X t w ^ 2

def bracket (ρ : Ω × Mark → ℝ≥0∞) (J : Fee Ω) :=
  impulse ρ (fun q => J q ^ 2)

def secondBill (ρ : Ω × Mark → ℝ≥0∞) (X₀ : Track Ω) (D J : Fee Ω) (q : Ω × Mark) :=
  2 * (pastValue X₀ q * D q) + bracket ρ J q

/-- First and second conditional increments with all quadratic variation
accounted for by the jumps. D is a drift written against the unweighted
time and mark measure, J is the actual signed jump. -/
structure Process (Q : Measure Ω) (N : Noise a P ℱ) (T : ℝ) (ρ : Ω × Mark → ℝ≥0∞)
    (X X₀ : Track Ω) (D J : Fee Ω) : Prop where
  trace : Trace Q ℱ T X X₀
  points : Changes Q N T X X₀ J
  mean : Mean Q ℱ a T X D
  energy : Integrable (bracket ρ J) (roll Q a 0 T)
  square : Mean Q ℱ a T (mainSquare X) (secondBill ρ X₀ D J)

lemma Mean.on_span [SFinite Q] (h : Mean Q ℱ a T X D) (hs : 0 ≤ s) (ht : t ≤ T) :
    Integrable D (roll Q a s t) :=
  h.int.mono_measure (roll_le Q a hs ht)

lemma move_int [IsFiniteMeasure Q] (hX : Trace Q ℱ T X X₀) (hs : 0 ≤ s)
    (hst : s ≤ t) (ht : t ≤ T) : Integrable (fun w => move X w s t) Q :=
  (hX.weight ⟨hs.trans hst,ht⟩).int.sub (hX.weight ⟨hs,hst.trans ht⟩).int

omit m in
lemma telescoping (W : Ω → ℝ) (X : Track Ω) (n : ℕ) (s t : ℝ) (w : Ω) :
    aggregate W (move X) n s t w = W w * move X w s t := by
  unfold aggregate
  induction n generalizing s t with
  | zero => rfl
  | succ n ih =>
    rw [split_succ,ih,ih]
    unfold move
    ring

lemma edge_right (hr : r ∈ Ioc s t) (ht : t ≤ T) :
    Tendsto (fun n => (cell n s t r).2) atTop (𝓝[Icc r T] r) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨(converges hr).2.mono_right nhdsWithin_le_nhds,
      .of_forall fun n => ⟨(bounds n hr).2.2.1,(cells n hr).2.2.trans ht⟩⟩

theorem endpoints [IsFiniteMeasure Q] (hX : Trace Q ℱ T X X₀)
    (hJ : Changes Q N T X X₀ J) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hw : Weight ℱ Q s W) : Claim Q N W s t (move X) J (value Q s t W X) := by
  refine ⟨hJ.mark,?_,?_,?_⟩
  · filter_upwards [hX.left,hX.right,hJ.jumps] with w hl hr hj p hp hn
    have he := Ioc_subset_Ioc hs ht hp
    rw [← hj p he hn]
    exact ((hr p.1 (Ioc_subset_Icc_self he)).comp (edge_right hp ht)).sub
      ((hl _ he).comp (cell_before hp))
  · intro n
    rw [show aggregate W (move X) n s t = (fun w => W w * move X w s t)
      from funext (telescoping W X n s t)]
    exact hw.prod_int (move_int hX hs hst ht)
  · simp_rw [telescoping]
    exact tendsto_const_nhds

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.Mean.on_span
#print axioms StableHeat.Growth.Sampling.Quadratic.telescoping
#print axioms StableHeat.Growth.Sampling.Quadratic.endpoints
