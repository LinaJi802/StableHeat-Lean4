import checks.PathByStopping
import StableHeat.Statement.Multi

noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology SPDE Poisson
open Mix (grid ledger)
universe w

theorem multi_by_stopping {a β : ℝ} (ha : a ∈ Ioo (1:ℝ) 2) (hp : p a < 10/9) (hβ : p a < β) :
    ∀ᶠ k in 𝓝[>] (0:ℝ), ∀ᶠ L in 𝓝[>] (0:ℝ), ∀ C ≥ 0, ∀ c > 0, ∃ z > 0,
      ∀ {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {μ η : State} {X Y : Path Ω} {u v : Density Ω}
        {J : ℕ} {ξ m₀ : ℝ} {H : Twin N μ η X Y u v},
        Share H m₀ → Pin μ η m₀ ξ → c*grid J^p a ≤ m₀ →
        (∀ n ≤ J, ledger a L ξ n η ≤ k*n+C) →
        IsProbabilityMeasure (shifted P X Y m₀) ∧
        9/10 ≤ (shifted P X Y m₀).real
          {ω | ∀ t ∈ Icc (0:ℝ) (1-grid J), 2*z*(grid J+t)^β ≤ capital X Y t ω} := by
  filter_upwards [Restart.path_by_stopping.{w} ha hp hβ] with k hk
  filter_upwards [hk] with L hl
  intro C hC c hc
  obtain ⟨z,hz,h⟩ := hl C hC c hc
  refine ⟨z/2,half_pos hz,?_⟩
  intro Ω m P hP ℱ N μ η X Y u v J ξ m₀ H q₀ hx hi hs
  let _ := q₀.prob
  rw [show 2*(z/2) = z by ring]
  exact ⟨q₀.prob,le_trans (by norm_num : (9:ℝ)/10 ≤ 1-4/50) (h q₀ hx hi hs).lower⟩

end StableHeat.Growth

namespace StableHeat.Statement
open Real Set MeasureTheory ProbabilityTheory Filter Topology SPDE HalfLine
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {𝓖 : Filtration ℝ≥0 m}
  {a : ℝ} {N : Rain a P 𝓖} {μ η : FiniteMeasure ℝ} {X Y : Process Ω} {u v : SpaceDensity Ω}
  {T : ℝ≥0}

open Mix (grid)
universe z

theorem multi_by_stopping {β : ℝ} (ha : a ∈ Ioo (1:ℝ) 2) (hp : p a < 10/9) (hβ : p a < β) :
    ∀ᶠ k in 𝓝[>] (0:ℝ), ∀ᶠ L in 𝓝[>] (0:ℝ), ∀ C ≥ 0, ∀ c > 0, ∀ d ≥ c, ∃ b > 0,
      ∀ {Ω : Type z} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {𝓖 : Filtration ℝ≥0 m} {N : Rain a P 𝓖} {μ η : State}
        {X Y : Process Ω} {u v : SpaceDensity Ω} {J : ℕ} {z : ℝ},
        OrderedPair N μ η X Y u v →
        (μ : Measure ℝ) = (η : Measure ℝ) + ENNReal.ofReal z • Measure.dirac (0:ℝ) →
        c*grid J^p a ≤ z → z ≤ d*grid J^p a →
        (∀ n, 1 ≤ n → n ≤ J → screenSum a L 0 η n ≤ k*n+C) →
        IsProbabilityMeasure (biasedLaw P X Y z) ∧
        9/10 ≤ (biasedLaw P X Y z).real
          {w | ∀ t ∈ Icc (0:ℝ) (1-grid J), 2*b*(grid J+t)^β ≤ massDifference X Y t w} := by
  filter_upwards [Growth.multi_by_stopping.{z} ha hp hβ] with k hk
  filter_upwards [hk] with L hL
  intro C hC c hc d _
  obtain ⟨b,hb,h⟩ := hL C hC c hc
  refine ⟨b,hb,?_⟩
  intro Ω m P hP 𝓖 N μ η X Y u v J z H he hz _ hh
  have hpos := (mul_pos hc (rpow_pos_of_pos (Mix.grid_pos J) (p a))).trans_le hz
  have hp : Growth.Pin μ η z 0 := by
    have hem : μ = Cut.place η 0 z :=
      FiniteMeasure.toMeasure_injective (he.trans (Cut.place_raw η 0 z).symm)
    exact hem.symm ▸ Cut.pin_place η 0 hpos.le
  have hs (n : ℕ) (hn : n ≤ J) : Mix.ledger a L 0 n η ≤ k*n+C := by
    rw [ledger_eq]
    rcases n with _|n
    · simpa [screenSum] using hC
    exact hh _ (Nat.succ_pos _) hn
  have hevent : {w | ∀ t ∈ Icc (0:ℝ) (1-grid J), 2*b*(grid J+t)^β ≤
      Growth.capital (stoppedState 1 X) (stoppedState 1 Y) t w} =
      {w | ∀ t ∈ Icc (0:ℝ) (1-grid J), 2*b*(grid J+t)^β ≤ massDifference X Y t w} := by
    ext w
    simp only [mem_ofPred_eq]
    apply forall_congr'
    intro t
    apply forall_congr'
    intro ht
    rw [difference_before (ht.2.trans (sub_le_self _ (Mix.grid_pos J).le))]
  simpa only [shifted_eq,hevent] using h (H := H.twin ha) ⟨hpos,hp.mass_eq⟩ hp hz hs

end StableHeat.Statement

#print axioms StableHeat.Growth.multi_by_stopping
#print axioms StableHeat.Statement.multi_by_stopping

