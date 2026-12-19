import checks.BoxFunctional
import checks.LawByCompactness
import checks.ScreenByMaxima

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

lemma fromFields_eq (hv : SPDE.Represents ν f) (he : sliceAt X t =ᵐ[volume] f)
    (hx : X (t,x) = f x) (a L J) :
    fromFields a L J X (t,x) = observe a L J x ν (f x) := by
  have hm (g : ℝ → ℝ) : pairPoint g X t = eval ν g := by
    rw [hv.eval]
    exact integral_congr_ae (he.mono fun _ h => congrArg (· * _) h)
  unfold fromFields observe
  simp only [hx,hm,eval_one]
  rfl

lemma fromPanel (h : Predictable ℱ u) (hu : ∀ t w y, 0 ≤ u t w y)
    (hz : ∀ᵐ w ∂P.prod (volume.restrict (Ioi (0:ℝ))),
      (Z w.2 w.1 : Measure ℝ) = volume.withDensity fun y => ENNReal.ofReal (u w.2 w.1 y))
    (hi : ∀ᵐ w ∂P, Integrable (panel u w) (strip 2)) (a L J) :
    ∀ᵐ w ∂P, ∀ᵐ v ∂spacetime.restrict box,
      fromFields a L J (pack 2 (panel u w)) v = observe a L J v.2 (Z v.1 w) (u v.1 w v.2) := by
  filter_upwards [Measure.ae_ae_of_ae_prod hz,hi] with w hw hi
  have hh : ∀ᵐ t ∂spanTime 2, SPDE.Represents (Z t w) (u t w) :=
    (hw.filter_mono (ae_mono (Measure.restrict_mono_set volume
      (show Ioc (0:ℝ) 2 ⊆ Ioi 0 from fun _ hr => hr.1)))).mono fun t ht =>
        ⟨h.space t w,hu t w,ht⟩
  have hv := pack_coe hi
  apply Filter.Eventually.filter_mono (ae_mono box_strip)
  filter_upwards [hv,Measure.quasiMeasurePreserving_fst.ae hh,
    Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ae_of_ae_prod hv)] with v he hr hf
  exact fromFields_eq hr hf he a L J

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.fromFields_eq
#print axioms StableHeat.Selection.Randomized.fromPanel

