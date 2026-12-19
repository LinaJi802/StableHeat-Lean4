import checks.PowerTiltTail

noncomputable section
namespace StableHeat.Cut.Concentration
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal NNReal
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open SPDE.Dynkin
open Function ProbabilityTheory
open ShortDip (Room)
variable {η l u v K a d T t s h r x y z m b c k L C B β δ ε ξ : ℝ} {μ ν : State} {ω : World}
  {J i j n : ℕ} {A : Set World} {f g : ℝ → ℝ}
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P Q : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {X Y : Path Ω} {U V : Density Ω} {D : ℝ → Ω → ℝ} {τ σ : World → ℝ} {E : Set Ω} {ρ : Ω → ℝ}
  {D₀ w₀ : ℕ → ℝ} {μ₀ ν₀ : ℕ → State} {p : Mark}
  {F G : World → Mark → ℝ}
local notation "p₀" => StableHeat.p

lemma threshold (ha : 1 < a) (B : ℝ) :
    ∀ᶠ K in (atTop : Filter ℝ), 0 < K ∧
      ∀ {d : ℝ} {μ ν : State} {m t : ℝ}, Couple a d μ ν m → m ≤ B →
      t ∈ Icc (0:ℝ) 1 → Likely (biased a d μ ν m) (1/10)
        (fun w => excess a d μ ν t w ≤ K) := by
  have ht : Tendsto (fun K => tailConst a*K^(1-a)) atTop (𝓝 0) := by
    simpa only [neg_sub,mul_zero] using
      (tendsto_rpow_neg_atTop (sub_pos.mpr ha)).const_mul (tailConst a)
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (2*B),
    ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/10))] with K hK hx hy
  refine ⟨hK,?_⟩
  intro d μ ν m t H hm hh
  have h := power_tail H hh (show 2*m ≤ K by linarith)
  simp only [Likely,not_le]
  exact h.2.trans hy

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.threshold

