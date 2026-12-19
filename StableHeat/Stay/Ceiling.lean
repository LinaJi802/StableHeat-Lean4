import StableHeat.Stay.First

/-! Uniform control of the whole mass path under the tilted law. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

variable {h r x y z : ℝ} {ϖ : World} {V W : Values}

open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
variable {m b c k L C β ξ ε : ℝ} {j i : ℕ} {A : Set World}

variable {B D R K δ u v : ℝ} {F G : ℝ → World → ℝ}


def ceilingTest (a d : ℝ) (μ ν : State) (K t : ℝ) (ω : World) := K - excess a d μ ν t ω
lemma ceiling_read (a d μ ν K t) :
    Measurable[flow a t] (ceilingTest a d μ ν K t) :=
  measurable_const.sub (excess_meas ..)

lemma Couple.path_cap (H : Couple a d μ ν m) (ht : T ∈ Icc (0:ℝ) 1)
    (hk : Likely (biased a d μ ν m) (1/10) (fun ω => excess a d μ ν 1 ω ≤ K)) :
    Likely (biased a d μ ν m) (1/5) (Checks (ceilingTest a d μ ν (2*K)) T) := by
  let A := {ω | ¬ excess a d μ ν 1 ω ≤ K}
  let Y := A.indicator (excess a d μ ν 1)
  have hA : MeasurableSet[flow a 1] A := (measurableSet_le (excess_meas ..) measurable_const).compl
  have hB := (flow a).le _ _ hA
  have hi : Integrable Y (base a) := (H.int zero_le_one).indicator hB
  have he : Budget (base a) Y (1/10*m) := by
    refine ⟨?_,hi,?_⟩
    · filter_upwards [H.nn 1] with ω hw
      change 0 ≤ excess a d μ ν 1 ω at hw
      by_cases h : ω ∈ A <;> simp [Y,h,hw]
    rw [Likely,H.event ⟨zero_le_one,le_rfl⟩ hA,div_le_iff₀ H.pos] at hk
    unfold Y
    rwa [integral_indicator hB]
  refine Pays.checks (Y := fun ω => 2*Y ω) ?_ H ht.1
  refine ⟨fun _ _ => ceiling_read ..,(he.scale two_pos.le).bigger (le_of_eq (by ring)),?_⟩
  intro t ht' E hE hs
  have hv := ht'.2.trans ht.2
  have hu := H.int ht'.1
  have hw := H.int zero_le_one
  rw [H.event ⟨ht'.1,hv⟩ hE,div_mul_cancel₀ _ H.pos.ne',integral_const_mul]
  have hl : (∫ ω in E, 2*excess a d μ ν 1 ω - excess a d μ ν t ω ∂base a) ≤
      ∫ ω in E, 2*Y ω ∂base a := by
    refine integral_mono_ae (((hw.const_mul _).sub hu).integrableOn)
      (hi.const_mul _).integrableOn ?_
    filter_upwards [ae_restrict_mem ((flow a).le _ _ hE),ae_restrict_of_ae (H.nn t)] with ω hω hn
    by_cases h : ω ∈ A
    · rw [show Y ω = _ from Set.indicator_of_mem h _]
      exact sub_le_self _ hn
    have ho := not_not.mp (show ¬ ¬excess a d μ ν 1 ω ≤ K from h)
    have hb : 2*K - excess a d μ ν t ω < 0 := hs hω
    rw [show Y ω = 0 from Set.indicator_of_notMem h _]
    linarith only [ho,hb]
  rw [integral_sub (hw.const_mul _).integrableOn hu.integrableOn,integral_const_mul,
    H.fair ht'.1 hv hE,integral_const_mul] at hl
  linarith only [hl]

lemma ceiling_uniform (ha : 1 < a) (B) :
    ∃ K > 0, ∀ {d : ℝ} {μ ν : State} {m T : ℝ}, Couple a d μ ν m → m ≤ B →
      T ∈ Icc (0:ℝ) 1 → Likely (biased a d μ ν m) (1/5) (Checks (ceilingTest a d μ ν K) T) := by
  obtain ⟨K,hK,h⟩ := tilted_tail ha B
  exact ⟨2*K,by positivity,fun H hb ht => H.path_cap ht (h H hb ⟨zero_le_one,le_rfl⟩)⟩

end StableHeat.Cut

