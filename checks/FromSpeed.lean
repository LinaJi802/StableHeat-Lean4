import checks.SpeedLaw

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

variable {R R' : Ω × ℝ → ℝ} {Φ Ψ : Ω → ℝ}

def twiceRate (X₀ : Track Ω) (D : Fee Ω) (q : Ω × Mark) := 2 * (pastValue X₀ q * D q)

omit m in
lemma twice_pace (ha : a ∈ Ioo (1:ℝ) 2) (X₀ : Track Ω) (R : Ω × ℝ → ℝ) (q : Ω × ℝ) :
    pace a (twiceRate X₀ (allocate R)) q = 2 * (X₀ q.2 q.1 * R q) := by
  simp only [pace,twiceRate,panel,pastValue,allocate,integral_const_mul,unitPulse_one ha,mul_one]

theorem Process.of_speed [IsFiniteMeasure P] (ha : a ∈ Ioo (1:ℝ) 2) (ht : 0 ≤ T)
    (hx : Trace P ℱ T X X₀) (hj : Changes P N T X X₀ J)
    (h : Speed P ℱ T X R) (hs : Speed P ℱ T (mainSquare X) R')
    (hv : ∀ᵐ q ∂clock P 0 T, Integrable (fun y => panel J q y ^ 2) (marks a) ∧
      (∫ y, panel J q y ^ 2 ∂marks a) = R' q - 2 * (X₀ q.2 q.1 * R q)) :
    Process P N T 1 X X₀ (allocate R) J := by
  have hu := h.mean ha ht hx
  have hb : bracket 1 J = fun q => J q ^ 2 := by
    ext
    simp [bracket,impulse]
  have hi : Integrable (twiceRate X₀ (allocate R)) (roll P a 0 T) :=
    (hx.carry le_rfl le_rfl hu.int).const_mul 2
  have he : pace a (bracket 1 J) =ᵐ[clock P 0 T]
      R' - pace a (twiceRate X₀ (allocate R)) := by
    rw [hb]
    filter_upwards [hv] with q hq
    rw [Pi.sub_apply,twice_pace ha]
    exact hq.2
  have hk : Integrable (bracket 1 J) (roll P a 0 T) := by
    refine roll_nonneg ?_ ?_ ?_
      (((hs.int ht).sub (pace_fubini hi).2.1).congr he.symm)
    · rw [hb]; exact hj.mark.meas.pow_const 2
    · rw [hb]; exact fun _ => sq_nonneg _
    · rw [hb]; exact hv.mono fun _ hw => hw.1
  refine ⟨hx,hj,hu,hk,Mean.of_rates hx.square (hi.add hk) ?_ hs⟩
  filter_upwards [(pace_fubini hi).1,(pace_fubini hk).1,he] with q hq hj' heq
  change (∫ y, panel (twiceRate X₀ (allocate R)) q y + panel (bracket 1 J) q y ∂marks a) = _
  rw [integral_add hq hj']
  change pace a _ q + pace a (bracket 1 J) q = _
  rw [heq,Pi.sub_apply,add_sub_cancel]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.Process.of_speed

