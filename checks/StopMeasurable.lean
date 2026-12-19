import checks.StopEvent

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {I : Type*} [MeasurableSpace I] {P : Measure I}
    {E : I → ℝ} {Y K : I → ℝ → ℝ}

def CostVersion (P : Measure I) (l : ℝ) (E : I → ℝ) (K : I → ℝ → ℝ) : Prop :=
  ∃ U : I → ℝ → ℝ, Measurable (Function.uncurry U) ∧
    ∀ᵐ w ∂P, U w =ᵐ[volume.restrict (Ioc (l/2) (E w))] K w

lemma CostVersion.integral (H : CostVersion P l E K) :
    ∃ B : I × ℝ → ℝ, Measurable B ∧
      ∀ᵐ w ∂P, ∀ t ∈ Ico (l/2) (E w), B (w,t) = running l (E w) (K w) t := by
  obtain ⟨U,hU,he⟩ := H
  let B := fun p : I × ℝ => ∫ t in Ioc (l/2) p.2, U p.1 t
  have hb : Measurable B := measurable_interval (F := fun p : I × ℝ => U p.1)
    (S := fun _ => l/2) (T := Prod.snd)
    (hU.comp (show Measurable (fun z : (I × ℝ) × ℝ => (z.1.1,z.2)) by fun_prop))
    measurable_const measurable_snd
  refine ⟨B,hb,?_⟩
  filter_upwards [he] with w hw t ht
  rw [running,min_eq_left ht.2.le]
  exact integral_congr_ae (hw.filter_mono (ae_mono
    (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2.le) le_rfl)))

theorem stop_meas [SFinite P] (he : AEMeasurable E P)
    (hk : CostVersion P l E K)
    (hy : ∀ n, AEMeasurable (fun w => Y w (Joint.Round.q n)) P)
    (hp : ∀ᵐ w ∂P, LogPath l (E w) (K w) (Y w)) :
    AEMeasurable (fun w => omega l (E w) (K w) (Y w)) P := by
  obtain ⟨B,hB,hb⟩ := hk.integral
  obtain ⟨Z,hZ,hz⟩ := right_version he hy (hp.mono fun _ h => h.right)
  refine debut (touch_meas he.measurable_mk hB hZ l) ?_
  filter_upwards [he.ae_eq_mk,hb,hz,hp] with w hw h₁ h₂ h₃
  rw [hw] at h₁ h₂ h₃ ⊢
  exact touch_spec h₃.rule h₁ h₂

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.CostVersion.integral
#print axioms StableHeat.Growth.Sampling.stop_meas

