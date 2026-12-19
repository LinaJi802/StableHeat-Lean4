import checks.TailTimeMass

noncomputable section
namespace StableHeat.Cut.WindowLimit
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal NNReal
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open Joint (spanTime strip panel Lone pack push)
open Manuscript.Mesh (Timeline time_distance timePack timePack_coe timePack_meas)
open scoped Manuscript.Mesh Joint
variable {a d T t s h r x y z m b c k L C B β δ ε ξ : ℝ} {μ ν : State} {ω : World}
  {J i j n : ℕ} {A : Set World} {u v : Timeline 1} {f g : ℝ → ℝ}
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P Q : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {X Y : Path Ω} {U V : Density Ω} {D : ℝ → Ω → ℝ} {Z : Ω → Timeline 1}
  {D₀ w₀ : ℕ → ℝ} {μ₀ ν₀ : ℕ → State}
local notation "p₀" => StableHeat.p

variable [IsProbabilityMeasure P] (q : Backed P ℱ Q D m)
  (hd : Measurable (fun p : ℝ × Ω => D p.1 p.2))
  (he : ∀ᵐ w ∂P, ⇑(Z w) =ᵐ[spanTime 1] fun t => D t w)
include q hd he

lemma terminal_int (hh : 0 ≤ h) : Integrable (fun w => terminal h (Z w)) P := by
  have hν : volume.restrict (Ioc h 1) ≤ spanTime 1 :=
    Measure.restrict_mono_set _ (Ioc_subset_Ioc hh le_rfl)
  exact ((full_int q hd).mono_measure (Measure.prod_mono hν le_rfl)).integral_prod_right.congr
    (terminal_eq q hd he hh).symm

lemma terminal_price (hh : h ∈ Icc (0:ℝ) 1) {E : Set Ω} (hE : MeasurableSet[ℱ h] E) :
    (∫ w in E, terminal h (Z w) ∂P) = (1-h)*(Q.real E*m) := by
  have hν : volume.restrict (Ioc h 1) ≤ spanTime 1 :=
    Measure.restrict_mono_set _ (Ioc_subset_Ioc hh.1 le_rfl)
  have hi := (full_int q hd).mono_measure (Measure.prod_mono hν (Measure.restrict_le_self (s := E)))
  rw [integral_congr_ae (ae_restrict_of_ae (terminal_eq q hd he hh.1)),
    ← integral_integral_swap hi]
  have heq : ∀ᵐ t ∂volume.restrict (Ioc h 1), (∫ w in E, D t w ∂P) = Q.real E*m := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact ((eq_div_iff q.pos.ne').mp
      (q.event t ⟨hh.1.trans ht.1.le,ht.2⟩ E (ℱ.mono ht.1.le _ hE))).symm
  rw [integral_congr_ae heq,setIntegral_const,Real.volume_real_Ioc_of_le hh.2,smul_eq_mul]

end StableHeat.Cut.WindowLimit

#print axioms StableHeat.Cut.WindowLimit.terminal_int
#print axioms StableHeat.Cut.WindowLimit.terminal_price

