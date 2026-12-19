import checks.AveragedTilt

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

structure View (P : Measure Ω) (ℱ : Filtration ℝ mΩ) (Q : Measure Ω) (D : ℝ → Ω → ℝ)
    (m : ℝ) (Z : Ω → Timeline 1) : Prop where
  backed : Backed P ℱ Q D m
  measurable : Measurable Z
  joint : Measurable (fun p : ℝ × Ω => D p.1 p.2)
  agrees : ∀ᵐ w ∂P, ⇑(Z w) =ᵐ[spanTime 1] fun t => D t w
  ac : Q ≪ P
  past : ∀ {T r h : ℝ} {f : ℝ → ℝ}, 0 ≤ T → 0 < r → ContinuousOn f (Icc 0 T) → T+r ≤ h →
    ∃ F, MeasurableSet[ℱ h] F ∧ F =ᵐ[P] Z ⁻¹' good T r f

lemma cut_view (H : Couple a d μ ν m) :
    View (base a) (flow a) (biased a d μ ν m) (excess a d μ ν) m (cutMass a d μ ν) := by
  refine ⟨H.backed,cutMass_meas ..,?_,cutMass_ae H.ha H.hd μ ν,withDensity_absolutelyContinuous ..,?_⟩
  · exact (mass_meas.comp (mstate _ _ _ measurable_fst measurable_snd)).sub
      (mass_meas.comp (mstate _ _ _ measurable_fst measurable_snd))
  · exact fun hT hr hf hh => good_past (predictable ..) (predictable ..)
      ((Joint.regularized H.ha H.hd μ).finite 1) ((Joint.regularized H.ha H.hd ν).finite 1) hT hr hf hh

abbrev target (R : Joint.Run a μ D₀) (S : Joint.Run a ν D₀) (m : ℝ) :=
  shifted (Joint.Q a) R.state S.state m

lemma limit_view (R : Joint.Run a μ D₀) (S : Joint.Run a ν D₀)
    {H : Twin (Joint.rain a) μ ν R.state S.state R.field S.field} (q : Share H m) :
    View (Joint.Q a) (Joint.F a) (target R S m) (capital R.state S.state) m
      (diffTotal R.field S.field) := by
  refine ⟨q.backed,diffTotal_meas R.field_pred S.field_pred,?_,limit_ae R S,
      withDensity_absolutelyContinuous ..,?_⟩
  · have hm := (mass_meas.comp R.state_joint).sub (mass_meas.comp S.state_joint)
    have hc := hm.comp (measurable_swap (α := ℝ) (β := Joint.Room a))
    exact hc
  · exact fun hT hr hf hh => good_past R.field_pred S.field_pred (R.field_int 1)
      (S.field_int 1) hT hr hf hh

end StableHeat.Cut.WindowLimit

#print axioms StableHeat.Cut.WindowLimit.cut_view
#print axioms StableHeat.Cut.WindowLimit.limit_view

