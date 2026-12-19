import checks.TouchBefore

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

variable {E : Fee Ω} {δ : ℝ} {w₀ : Ω} {p : Mark} {σ τ : Ω → ℝ}


variable {U : Ω → ℝ} {𝒜 : ℚ → Set Ω}

variable {l : ℝ} {F₁ F₂ : Ω × ℝ → ℝ} {U₁ U₂ : Ω → ℝ → ℝ}

lemma Known.touch [IsFiniteMeasure Q]
    (h₁ : Measurable[(ℱ r).prod inferInstance] F₁)
    (h₂ : Measurable[(ℱ r).prod inferInstance] F₂)
    (he : ∀ᵐ w ∂Q, ∀ t ∈ Ico (l/2) u, F₁ (w,t) = U₁ w t)
    (hg : ∀ᵐ w ∂Q, ∀ t ∈ Ico (l/2) u, F₂ (w,t) = U₂ w t) :
    Known Q ℱ r {w | hitBefore l u (U₁ w) (U₂ w)} := by
  let V (p : Ω × ℝ) := ∫ t in Ioc (l/2) p.2, F₁ (p.1,t)
  refine Known.project (D := {p : Ω × ℝ | p.2 ∈ Ico (l/2) u ∧
    (9*p.2 ≤ V p ∨ p.2/4 ≤ F₂ p)}) ?_ ?_
  · let _ := ℱ r
    have hv : Measurable V := measurable_interval (F := fun p : Ω × ℝ => fun t => F₁ (p.1,t))
      (S := fun _ => l/2) (T := Prod.snd) (h₁.comp (measurable_fst.fst.prodMk measurable_snd))
      measurable_const measurable_snd
    exact (measurable_snd measurableSet_Ico).inter
      ((measurableSet_le (measurable_const.mul measurable_snd) hv).union
        (measurableSet_le (measurable_snd.div_const 4) h₂))
  filter_upwards [he,hg] with w hw hz
  change (∃ t ∈ Ico (l/2) u, 9*t ≤ V (w,t) ∨ t/4 ≤ F₂ (w,t)) ↔ _
  apply exists_congr
  intro t
  apply and_congr_right
  intro ht
  have hv : V (w,t) = ∫ s in Ioc (l/2) t, U₁ w s := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    exact hw v ⟨hv.1.le,hv.2.trans_lt ht.2⟩
  rw [hv,hz t ht]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.Known.touch

