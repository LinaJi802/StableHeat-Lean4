import checks.StaticSmooth

noncomputable section
namespace StableHeat.Physical
open Set Real Filter Topology MeasureTheory SPDE Heat Bands Jump
open scoped ENNReal NNReal
variable (q : Tune) {a τ T s t h ε : ℝ} {f g : ℝ → ℝ}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N₀ : Poisson.Noise a P ℱ} {X Y : Path Ω}
  {u v : Density Ω} {μ : State}

open SPDE.Dynkin
variable {b d x : ℝ}

def focus (b : Bool) (f : ℝ → ℝ) (i : Bool) : Surface :=
  if i = b then fun _ => f else Ito.zero

lemma focus_sum (l : Jet.Vec Bool) (b : Bool) (f : ℝ → ℝ) :
    Ito.combo l (focus b f) = fun _ y => l b * f y := by
  ext r y
  cases b <;> simp [Ito.combo,focus,Ito.zero]

lemma focus_field (hf : Continuous f) (hb : ∃ C ≥ 0, ∀ x, |f x| ≤ C) (b i : Bool) :
    SPDE.Field (focus b f i) := by
  by_cases he : i = b
  · obtain ⟨C,hC,hb⟩ := hb
    rw [focus,ite_eq_left he]
    exact ⟨hf.measurable.comp measurable_snd,fun _ => hf,fun _ => continuous_const,C,hC,fun _ => hb⟩
  rw [focus,ite_eq_right he]
  exact Ito.zero_field

lemma focus_family (hf : Smooth f) (hn : ∀ y, 0 ≤ f y) (b : Bool) :
    Ito.Family (focus b f) (focus b (halfLap f)) := by
  obtain ⟨C,hC,hB⟩ := hf.bounded
  refine ⟨focus_field hf.smooth.continuous ⟨C,hC,fun x => (hB x).1⟩ b,
    fun i r y => ?_,focus_field (continuous_const.mul hf.lap_cont) ⟨C,hC,fun y => ?_⟩ b⟩
  · unfold focus
    split
    · exact hn _
    · exact le_rfl
  · change |halfLap f y| ≤ C
    rw [halfLap,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by norm_num)).trans (hB y).2.2

end StableHeat.Physical

#print axioms StableHeat.Physical.focus_sum
#print axioms StableHeat.Physical.focus_field
#print axioms StableHeat.Physical.focus_family

