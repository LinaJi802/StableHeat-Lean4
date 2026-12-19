import checks.AreaLimit
import StableHeat.Statement.Main

noncomputable section
namespace StableHeat.Cut.Concentration
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w : World}
  {u v : States} {X Y : ℝ → States} {i j n : ℕ} {H : Target}

open Selection Selection.Randomized
open Function (uncurry)
variable {U : Rule} {c : Coins} {p q : Mark} {ω : World} {S : Finset Mark}
  {E : Type*} [MeasurableSpace E] {W : E → World} {g : E → Coins} {P : E → Mark}

open Joint

lemma positive_duration {D E : ℕ → ℝ} (R : Run a μ D) (S : Run a μ E)
    (hξ : 0 < ξ)
    (hg : ξ ≤ (Q a).real {w | ξ ≤ |Area.area R.state w - Area.area S.state w|}) :
    0 < ∫ s in Icc (1:ℝ) 3, (Q a).real {w | R.state s w ≠ S.state s w} := by
  let f := fun s => (Q a).real {w | R.state s w ≠ S.state s w}
  have hm := state_equal R.state_joint S.state_joint
  have hf : Measurable f := (measurable_measure_prodMk_right (μ := Q a) hm.compl).ennreal_toReal
  have hn : 0 ≤ f := fun _ => measureReal_nonneg
  have hi : Integrable f (volume.restrict (Icc (1:ℝ) 3)) := by
    refine Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ fun s => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (hn s)]
    exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  refine lt_of_le_of_ne (integral_nonneg hn) fun he => ?_
  have he' := (integral_eq_zero_iff_of_nonneg hn hi).mp he.symm
  have ha : ∀ᵐ w ∂Q a, ∀ᵐ s ∂volume.restrict (Icc (1:ℝ) 3), R.state s w = S.state s w := by
    refine (Measure.ae_ae_comm hm).mpr ?_
    filter_upwards [he'] with s hs
    exact ae_iff.mpr ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp hs)
  have h₀ : (Q a).real {w | ξ ≤ |Area.area R.state w - Area.area S.state w|} = 0 := by
    refine (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr ?_
    apply measure_mono_null _ (ae_iff.mp ha)
    intro w hw hh
    have hs : Area.area R.state w = Area.area S.state w :=
      integral_congr_ae (hh.mono fun _ ht => congrArg mass ht)
    have hx : ξ ≤ |Area.area R.state w - Area.area S.state w| := hw
    rw [hs,sub_self,abs_zero] at hx
    exact hξ.not_ge hx
  exact hξ.not_ge (hg.trans_eq h₀)

open HalfLine Statement

/-- The independent proof route through (4.21)–(4.24), the rank-wise
involutions and the conditional expectations of the restricted noise.
The conclusion uses the same explicit weak equation as the main theorem. -/
theorem separation (ha : a ∈ Ioo (1:ℝ) 2) (hl : eigenvalue a < 1) (hμ : μ ≠ 0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (𝓖 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (N : HalfLine.Rain a P 𝓖)
      (X Y : Process Ω) (u v : SpaceDensity Ω),
      WeakEquation N μ X u ∧ WeakEquation N μ Y v ∧
      P.map (fun w t => X t w) = P.map (fun w t => Y t w) ∧
      0 < (∫ s in Icc (1:ℝ) 3, P.real {w | X s.toNNReal w ≠ Y s.toNNReal w}) ∧
      (∫ w, duration X Y w ∂P) =
        (∫ s in Icc (1:ℝ) 3, P.real {w | X s.toNNReal w ≠ Y s.toNNReal w}) ∧
      0 < P.real {w | 0 < duration X Y w} ∧
      ∃ ξ > 0, ξ ≤ P.real {w | ξ ≤ |integrated X w - integrated Y w|} := by
  rw [eigenvalue_eq ha] at hl
  obtain ⟨D,E,R,S,ξ,hξ,_,h⟩ := gap_runs ha hl hμ
  have hx := restrict_solution (R := Counting.toRain (rain a))
    ((Paper.weakSolution_iff ha).mpr R.solution)
  have hy := restrict_solution (R := Counting.toRain (rain a))
    ((Paper.weakSolution_iff ha).mpr S.solution)
  have hi := positive_duration R S hξ h
  have ht := Paper.expected_duration (P := Q a) (X := R.state) (Y := S.state)
    R.state_joint S.state_joint
  have hj : (∫ s in Icc (1:ℝ) 3, (Q a).real
      {w | R.state s.toNNReal w ≠ S.state s.toNNReal w}) =
      ∫ s in Icc (1:ℝ) 3, (Q a).real {w | R.state s w ≠ S.state s w} := by
    refine setIntegral_congr_fun measurableSet_Icc (fun t hv => ?_)
    simp only [Real.coe_toNNReal _ (zero_le_one.trans hv.1)]
  refine ⟨_,_,_,inferInstance,_,_,_,_,_,_,(weakEquation_iff ha).mpr hx,
    (weakEquation_iff ha).mpr hy,hx.same_law hy ha,hi.trans_eq hj.symm,?_,?_,ξ,hξ,?_⟩
  · simpa only [duration_eq] using ht.trans hj.symm
  · simpa only [duration_eq] using
      (Paper.duration_pos (X := R.state) (Y := S.state) (hi.trans_eq ht.symm))
  simpa only [integrated_eq] using h

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.positive_duration
#print axioms StableHeat.Cut.Concentration.separation

