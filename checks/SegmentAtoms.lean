import checks.SegmentJumps

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}
variable {τ : ℕ → Ω → ℝ} {n : ℕ} {w₀ : Ω}
open Joint Paper

theorem segment_at_atom (h : Segment N μ X u T) (hT : 0 ≤ T) :
    ∀ᵐ w ∂P, ∀ p : Mark, p.1 ≤ T ∧ N.N w {p} ≠ 0 →
      X p.1 w = Cut.place (Paper.prior X w p.1) p.2.1 (u p.1 w p.2.1 ^ (1/a)*p.2.2) := by
  apply identify_simultaneously (R := fun w p => p.1 ≤ T ∧ N.N w {p} ≠ 0)
    (U := fun w p => X p.1 w) (V := fun w p =>
      Cut.place (Paper.prior X w p.1) p.2.1 (u p.1 w p.2.1 ^ (1/a)*p.2.2))
  intro f hf
  obtain ⟨C,hC⟩ := hf.2.exists_bound_of_continuous hf.1.continuous
  have hb : BB f := ⟨hf.meas,C,fun x => by rw [← Real.norm_eq_abs]; exact hC x⟩
  filter_upwards [segment_jumps h hT hf,N.simple_marks] with w hw hs p hp
  obtain ⟨ht,hz⟩ := (hs.atom hp.2).1
  have hn := mul_nonneg (rpow_nonneg (h.nonneg p.1 w p.2.1) (1/a)) hz.le
  have he := hw p.1 ⟨ht,hp.1⟩
  rw [hs.level_eq hp.2,integral_dirac,Paper.atMark] at he
  rw [Cut.place_eval _ _ hn hb]
  linarith only [he]

theorem segment_off_atoms (h : Segment N μ X u T) (hT : 0 ≤ T) :
    ∀ᵐ w ∂P, ∀ t ∈ Ioc (0:ℝ) T, (∀ p : Mark, p.1 = t → N.N w {p} = 0) → X t w = Paper.prior X w t := by
  have hh : ∀ᵐ w ∂P, ∀ t, (t ∈ Ioc (0:ℝ) T ∧ ∀ p : Mark, p.1 = t → N.N w {p} = 0) →
      X t w = Paper.prior X w t := by
    apply identify_simultaneously (R := fun w t =>
      t ∈ Ioc (0:ℝ) T ∧ ∀ p : Mark, p.1 = t → N.N w {p} = 0)
      (U := fun w t => X t w) (V := Paper.prior X)
    intro f hf
    filter_upwards [segment_jumps h hT hf,N.simple_marks] with w hw hs t ht
    have he := hw t ht.1
    rw [Measure.restrict_eq_zero.mpr (hs.empty ht.2),integral_zero_measure] at he
    exact sub_eq_zero.mp he
  exact hh.mono fun _ hw t ht he => hw t ⟨ht,he⟩

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.segment_at_atom
#print axioms StableHeat.Growth.Sampling.segment_off_atoms

