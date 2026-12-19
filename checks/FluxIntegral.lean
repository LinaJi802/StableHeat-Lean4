import checks.PathSensors

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {Ω : Type*} {X Y : Path Ω} {u u' : Density Ω}
  {b₀ : (ℝ × ℝ) × Ω} {Z : (ℝ × ℝ) × Ω → ℝ → ℝ}
local notation "S₀" => record X Y u u' a z h Z b₀

local notation "τ₀" => ell h / 2
local notation "τ₁" => LogSample.stop (S₀) (ell h)

variable {M B K : ℝ}
local notation "D₀" => testGap X Y a h b₀
local notation "r₀" => remaining h b₀
local notation "u₀" => fun t => u (oldTime h b₀ t) (Prod.snd b₀)
local notation "u₁" => fun t => u' (oldTime h b₀ t) (Prod.snd b₀)

abbrev Flux := ℝ → ℝ → ℝ → ℝ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ

lemma Covered.integral {E : ℝ}
    (h₁ : Covered X Y u u' a h b₀ E) (h₂ : Detected X Y u u' a h b₀ E) (F : Flux)
    (hb : ∀ M, ∃ L, ∀ {D r x b f g}, Patch a h M D r x f g → b ∈ Icc (0:ℝ) 1 →
      |F b D r x f g| ≤ L)
    (hm : ∀ {D : ℝ → ℝ}, Sensors a D r₀ (fun _ => b₀.1.2) (coefficient h) u₀ u₁ →
      Measurable (fun t => F (coefficient h t) (D t) (r₀ t) b₀.1.2 (u₀ t) (u₁ t))) :
    IntegrableOn (fun t => F (coefficient h t) (D₀ t) (r₀ t) b₀.1.2 (u₀ t) (u₁ t))
      (Ioc (0:ℝ) E) := by
  obtain ⟨M,hM⟩ := h₁
  obtain ⟨D',hs,he⟩ := h₂
  obtain ⟨L,hL⟩ := hb M
  refine Integrable.of_bound ((hm hs).aestronglyMeasurable.congr ?_) L ?_
  · filter_upwards [he] with t ht
    simp only [ht]
  · filter_upwards [hM] with t ht
    exact (Real.norm_eq_abs _).trans_le (hL ht (coefficient_range h t))

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Covered.integral

