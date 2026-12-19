import checks.PanelDifference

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

variable {σ τ : Ω → ℝ}
open Joint

variable {R R' : Ω × ℝ → ℝ}

variable {w : Ω} {h : ℝ} {f g : ℝ → ℝ}

lemma FeeOn.band (hF : FeeOn w a h t u v D f) (hh : 0 < h) (ht : 0 ≤ t)
    (hu : 0 ≤ u) (hs : τ w = age h t v) (hc : Cutoff ℱ T τ) :
    SectionInt a T (onBand (age h t u) τ D) w ∧
    debit a T (onBand (age h t u) τ D) w = ∫ r in Ioc u v, f r := by
  refine ⟨⟨ae_restrict_of_ae (hF.sections hh ht hs),?_⟩,?_⟩
  · rw [pace_band,hs]
    exact ((integrable_indicator_iff measurableSet_Ioc).mpr (hF.physics hh ht).1).integrableOn
  rw [onBand,debit_cut hc,hs]
  exact hF.amount hh ht hu

lemma tag_from_clock (hh : 0 < h) (ht : 0 ≤ t)
    (hu : 0 ≤ u) (hs : τ w = age h t v) (hc : Cutoff ℱ T τ)
    (hF : W w ≠ 0 → FeeOn w a h t u v D f) :
    SectionInt a T (tagged W (age h t u) τ D) w ∧
    debit a T (tagged W (age h t u) τ D) w = W w * ∫ r in Ioc u v, f r := by
  by_cases hw : W w = 0
  · have hv (r) : panel (tagged W (age h t u) τ D) (w,r) = 0 := by
      funext y
      simp [panel,tagged,hw]
    simp [SectionInt,hv,pace,debit,built,hw]
  have hg := (hF hw).band hh ht hu hs hc
  have hi := hg.1.scale W
  exact ⟨hi.1,hi.2.trans (congrArg (W w * ·) hg.2)⟩

omit m in
lemma read_move {Z : ℝ → ℝ} (hh : 0 < h) (ht : 0 ≤ t) (hs : τ w = age h t v)
    (hZ : X (age h t v) w = Z v)
    (hu : X (age h t u) w = Z u) :
    observedMove W (age h t u) τ X w = W w * (Z (max u v) - Z u) := by
  have hm := (age_monotone hh ht).monotone
  unfold observedMove
  rw [hs]
  rcases le_total u v with he|he
  · rw [min_eq_left (hm he),max_eq_right he,hZ,hu]
  rw [min_eq_right (hm he),max_eq_left he,sub_self,sub_self]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.FeeOn.band
#print axioms StableHeat.Growth.Sampling.Quadratic.tag_from_clock
#print axioms StableHeat.Growth.Sampling.Quadratic.read_move

