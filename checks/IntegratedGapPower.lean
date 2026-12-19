import checks.LeftGapPower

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

lemma flat_room (a) (ht : T ∈ Icc (0:ℝ) 1) : Room a (fun _ => 0) T := by
  refine ⟨⟨isStoppingTime_const (flow a) 0,fun _ => ⟨le_rfl,zero_le_one⟩⟩,ht.1,?_⟩
  intro w
  simpa using ht.2
variable (H : Couple a d μ ν m)
local notation "Mₜ" => excess a d μ ν
local notation "P₀" => base a
local notation "Q₀" => biased a d μ ν m
include H

lemma gap_power_cost :
    ∀ᵐ w ∂P₀, ∀ᵐ t ∂Joint.spanTime 1,
      Budget volume (fun x => gapRoot a d μ ν t w x ^ a) (Mₜ t w) := by
  filter_upwards [good H.ha H.hd μ,ShortDip.space_budget H] with w hw hh
  filter_upwards [hh] with t ht
  refine ht.mono ?_ (ae_of_all _ fun x => (gap_power_bound H hw t x).1)
    (ae_of_all _ fun x => (gap_power_bound H hw t x).2)
  have h (η) := (predictable a d η).space t w
  unfold gapRoot root
  fun_prop

lemma mass_flat (ht : T ∈ Icc (0:ℝ) 1) :
    Integrable (fun w => ∫ t, Mₜ t w ∂Joint.spanTime T) (P₀) ∧
    (∫ w, ∫ t, Mₜ t w ∂Joint.spanTime T ∂P₀) = T*m := by
  have h := ShortDip.stopped_volume H (flat_room a ht).start ht.1 (flat_room a ht).finish
  simpa only [ShortDip.volumeMass,zero_add,Joint.spanTime] using! h

theorem integrated_gap_power (ht : T ∈ Icc (0:ℝ) 1) :
    Integrable (fun w => ∫ t, gapPower a d μ ν w t ∂Joint.spanTime T) (P₀) ∧
    Integrable (fun w => ∫ t, leftAmount a d μ ν w t ∂Joint.spanTime T) (P₀) ∧
    (∫ w, ∫ t, gapPower a d μ ν w t ∂Joint.spanTime T ∂P₀) ≤
      (∫ w, ∫ t, leftAmount a d μ ν w t ∂Joint.spanTime T ∂P₀) ∧
    (∫ w, ∫ t, leftAmount a d μ ν w t ∂Joint.spanTime T ∂P₀) = T*m ∧ T*m ≤ m := by
  have hi := (mass_flat H ht).1
  have hj := (WindowLimit.full_int H.backed (WindowLimit.cut_view H).joint).prod_left_ae
  have hm := gap_power_meas a d μ ν
  have he : ∀ᵐ w ∂P₀, Budget (Joint.spanTime T) (gapPower a d μ ν w)
      (∫ t, Mₜ t w ∂Joint.spanTime T) := by
    filter_upwards [gap_power_cost H,hj] with w hw hx
    have hm' := hm.comp (measurable_prodMk_left (x := w))
    have hr : Joint.spanTime T ≤ Joint.spanTime 1 :=
      Measure.restrict_mono_set _ (Ioc_subset_Ioc_right ht.2)
    have ha : ∀ᵐ t ∂Joint.spanTime T, Budget volume
        (fun x => gapRoot a d μ ν t w x ^ a) (Mₜ t w) := ae_mono hr hw
    have h₁ : Budget (Joint.spanTime T) (fun t => Mₜ t w) (∫ t, Mₜ t w ∂Joint.spanTime T) :=
      ⟨ha.mono fun _ hh => hh.pos,hx.mono_measure hr,le_rfl⟩
    exact h₁.mono (g := gapPower a d μ ν w) hm' (ha.mono fun _ h => integral_nonneg_of_ae h.nn)
      (ha.mono fun _ h => h.le)
  have hk : Budget (P₀) (fun w => ∫ t, Mₜ t w ∂Joint.spanTime T) (T*m) :=
    ⟨he.mono fun _ h => h.pos,hi,(mass_flat H ht).2.le⟩
  have hu := hk.mono
    (show Measurable (fun w => ∫ t, gapPower a d μ ν w t ∂Joint.spanTime T) from
      hm.stronglyMeasurable.integral_prod_right'.measurable)
    (he.mono fun _ h => integral_nonneg_of_ae h.nn) (he.mono fun _ h => h.le)
  have hx : (fun w => ∫ t, leftAmount a d μ ν w t ∂Joint.spanTime T) =ᵐ[base a]
      fun w => ∫ t, Mₜ t w ∂Joint.spanTime T := (left_amount_ae H T).mono (fun _ he => integral_congr_ae he)
  have hy := (integral_congr_ae hx).trans (mass_flat H ht).2
  exact ⟨hu.int,hi.congr hx.symm,hu.le.trans_eq hy.symm,hy,mul_le_of_le_one_left H.pos.le ht.2⟩

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.flat_room
#print axioms StableHeat.Cut.Concentration.gap_power_cost
#print axioms StableHeat.Cut.Concentration.mass_flat
#print axioms StableHeat.Cut.Concentration.integrated_gap_power

