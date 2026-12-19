import checks.ReadFromSlices

noncomputable section
namespace StableHeat.Selection.Randomized
open Real Set MeasureTheory Filter Topology Heat SPDE Cloud Mix
open scoped ENNReal NNReal

variable {a L η d t c r ε x y z : ℝ} {μ ν : State} {J i n : ℕ} {H : Bounds}
  {U : Rule} {R : ℕ → ℝ} {C B : ℝ≥0}
open Joint Manuscript.Mesh
variable {T l : ℝ} {X Y : Lone T} {V : ℕ → Lone T} {φ : ℝ → ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {ℱ : Filtration ℝ m} {Z : SPDE.Path Ω} {u : SPDE.Density Ω}
  {f : ℝ → ℝ} {M : ℕ → ℝ}

def panelRating (H : Bounds) (a L η : ℝ) (J : ℕ) (Z : SPDE.Path Ω) (u : SPDE.Density Ω)
    (w : Ω × ℝ × ℝ) :=
  bare H a L η J w.2.2 (Z w.2.1 w.1) (u w.2.1 w.1 w.2.2)

lemma panelRating_meas (h : Predictable ℱ u)
    (hm : Measurable (fun w : Ω × ℝ => Z w.2 w.1)) (H a L η J) :
    Measurable (panelRating H a L η J Z u) :=
  bare_meas H a L η J measurable_snd.snd
    (hm.comp (measurable_fst.prodMk measurable_snd.fst)) (mpanel h)

def expectedPoint (P : Measure Ω) (H : Bounds) (a L η : ℝ) (J : ℕ)
    (Z : SPDE.Path Ω) (u : SPDE.Density Ω) (v : ℝ × ℝ) :=
  ∫⁻ w, ENNReal.ofReal (panelRating H a L η J Z u (w,v)) ∂P

theorem box_expectation [IsProbabilityMeasure P] (h : Predictable ℱ u)
    (hu : ∀ t w y, 0 ≤ u t w y)
    (hm : Measurable (fun w : Ω × ℝ => Z w.2 w.1))
    (hz : ∀ᵐ w ∂P.prod (volume.restrict (Ioi (0:ℝ))),
      (Z w.2 w.1 : Measure ℝ) = volume.withDensity fun y => ENNReal.ofReal (u w.2 w.1 y))
    (hi : ∀ᵐ w ∂P, Integrable (panel u w) (strip 2)) (H a L η J) :
    ENNReal.ofReal (∫ w, boxAverage H a L η J (pack 2 (panel u w)) ∂P) =
      ∫⁻ v in box, expectedPoint P H a L η J Z u v ∂spacetime := by
  let := box_finite
  let F := panelRating H a L η J Z u
  have hf : Measurable F := panelRating_meas h hm H a L η J
  have hint : Integrable F (P.prod (spacetime.restrict box)) := by
    refine Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ fun p => ?_)
    unfold F panelRating bare
    rw [Real.norm_eq_abs,abs_of_nonneg (taper_range ..).1]
    exact (taper_range ..).2
  have hn : 0 ≤ᵐ[P.prod (spacetime.restrict box)] F :=
    ae_of_all _ fun _ => (taper_range ..).1
  refine Eq.trans (b := ENNReal.ofReal (∫ z, F z ∂P.prod (spacetime.restrict box))) ?_
    ((ofReal_integral_eq_lintegral_ofReal hint hn).trans
      (lintegral_prod_symm _ hf.ennreal_ofReal.aemeasurable))
  rw [integral_prod _ hint]
  apply congrArg ENNReal.ofReal
  apply integral_congr_ae
  filter_upwards [fromPanel h hu hz hi a L J] with w hw
  exact integral_congr_ae (hw.mono fun _ he => congrArg (taper H η J) he)

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.panelRating_meas
#print axioms StableHeat.Selection.Randomized.box_expectation

