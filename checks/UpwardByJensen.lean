import checks.JensenExpectation

noncomputable section
namespace StableHeat.Growth.SourceStop
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b s t r L k : ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u v} {m₀ : ℝ}
variable {τ : Ω → ℝ}


variable (W : Share H m₀)
local notation "Q₀" => shifted P X Y m₀
local notation "Mₜ" => capital X Y
include W


theorem stopped_exit (h₀ : 0 < k) (hk : k ≤ b)
    (hl : (∫ w, min (b+1) (log (Mₜ 1 w / m₀)) ∂Q₀) ≤ L) :
    (Q₀).real {w | first Mₜ (exp k*m₀) w ≤ ↑(1:ℝ)} ≤ (L + 1/exp 1)/k := by
  have hb := (h₀.trans_le hk).le
  rw [le_div_iff₀ h₀,mul_comm]
  refine (hit_payment W h₀ hk).trans (add_le_add_left ?_ _)
  exact (jensen W (bounded H _) hb).trans ((W.trunc_le hb).trans hl)

theorem by_jensen (h₀ : 0 < k) (hk : k+1 ≤ b)
    (hl : (∫ w, min b (log (Mₜ 1 w / m₀)) ∂Q₀) ≤ L) :
    MeasurableSet[ℱ 1] {w | ∃ r ∈ Icc (0:ℝ) 1, exp k*m₀ < Mₜ r w} ∧
    (Q₀).real {w | ∃ r ∈ Icc (0:ℝ) 1, exp k*m₀ < Mₜ r w} ≤ (L + 1/exp 1)/k := by
  have hh := stopped_exit W h₀ (show k ≤ b-1 by linarith only [hk])
    (L := L) (by rwa [sub_add_cancel])
  have he : {w | ∃ r ∈ Icc (0:ℝ) 1, exp k*m₀ < Mₜ r w} =
      {w | first Mₜ (exp k*m₀) w ≤ ↑(1:ℝ)} := Set.ext fun _ => first_by_one.symm
  rw [he]
  exact ⟨stopping H (exp k*m₀) 1,hh⟩

end StableHeat.Growth.SourceStop

#print axioms StableHeat.Growth.SourceStop.stopped_exit
#print axioms StableHeat.Growth.SourceStop.by_jensen

