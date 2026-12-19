import checks.TerminalPrice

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

lemma terminal_event (hac : Q ≪ P) (hh : h ∈ Icc (0:ℝ) 1)
    {E : Set Ω} (hp : ∃ F, MeasurableSet[ℱ h] F ∧ F =ᵐ[P] E) :
    (∫ w in E, terminal h (Z w) ∂P) = (1-h)*(Q.real E*m) := by
  obtain ⟨F,hF,h⟩ := hp
  rw [← setIntegral_congr_set h,← measureReal_congr (hac.ae_le h)]
  exact terminal_price q hd he hh hF

theorem average_identity (hac : Q ≪ P) (hε : ε ∈ Ioc (0:ℝ) 1)
    {E : Set Ω} (hE : MeasurableSet E)
    (hp : ∃ F, MeasurableSet[ℱ (1-ε/2)] F ∧ F =ᵐ[P] E) :
    Q.real E = ∫ w, E.indicator
      (fun v => (2/(ε*m))*(∫ t in Ioc (1-ε/2) 1, D t v)) w ∂P := by
  have hh : 1-ε/2 ∈ Icc (0:ℝ) 1 := ⟨by linarith [hε.2],by linarith [hε.1]⟩
  rw [integral_indicator hE,integral_const_mul,
    ← integral_congr_ae (ae_restrict_of_ae (terminal_eq q hd he hh.1)),
    terminal_event q hd he hac hh hp]
  have := hε.1
  have := q.pos
  field_simp
  ring

lemma tilt_by_law (hac : Q ≪ P) (hh : h ∈ Icc (0:ℝ) 1) (hz : Measurable Z)
    {O : Set (Timeline 1)} (hO : MeasurableSet O)
    (hp : ∃ F, MeasurableSet[ℱ h] F ∧ F =ᵐ[P] Z ⁻¹' O) :
    (∫⁻ u in O, ENNReal.ofReal (terminal h u) ∂P.map Z) =
      ENNReal.ofReal ((1-h)*(Q.real (Z ⁻¹' O)*m)) := by
  have hi : Integrable (terminal h) (P.map Z) :=
    (integrable_map_measure (terminal_cont _).aestronglyMeasurable hz.aemeasurable).mpr
      (terminal_int q hd he hh.1)
  rw [← ofReal_integral_eq_lintegral_ofReal hi.integrableOn (ae_of_all _ (terminal_nn h)),
    setIntegral_map hO (terminal_cont _).aestronglyMeasurable hz.aemeasurable,
    terminal_event q hd he hac hh hp]

end StableHeat.Cut.WindowLimit

#print axioms StableHeat.Cut.WindowLimit.terminal_event
#print axioms StableHeat.Cut.WindowLimit.average_identity
#print axioms StableHeat.Cut.WindowLimit.tilt_by_law

