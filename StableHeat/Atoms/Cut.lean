import StableHeat.Atoms.Identify
import StableHeat.Statement.Cutoff

/-! Jumps of the finite-activity model. -/
noncomputable section
namespace StableHeat.Counting
open Real Set MeasureTheory Filter Topology Function SPDE Poisson Joint Paper
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t d : ℝ} {X : Path Ω} {u : Density Ω} {N : Noise a P ℱ} {μ : State}
  {f : ℝ → ℝ} {I : ℝ → Ω → ℝ} {w : Ω} {p : Mark} [IsProbabilityMeasure P]
variable {R : Rain a P ℱ}

omit [IsProbabilityMeasure P] in
lemma cut_known (a d s t : ℝ) (hu : Predictable ℱ u) (hf : Measurable f) :
    Known ℱ (cutInput a d u f s t) := by
  let _ := predict ℱ
  have hp := predict_mark ℱ
  unfold Known uncurry cutInput Cut.J SPDE.Dynkin.root
  exact Measurable.ite (hp.fst measurableSet_Ioc) ((hf.comp hp.snd.fst).mul
    (((((predict_field hu).pow measurable_const).mul hp.snd.snd).sub measurable_const).max
      measurable_const)) measurable_const

theorem CutSolution.conditional (h : CutSolution R d μ X u) (hf : Test f)
    (hs : 0 ≤ s) (ht : s ≤ t) :
    output X f 0 s =ᵐ[P] P[output X f 0 t | ℱ s] := by
  have h0 := h.equation 0 le_rfl t (hs.trans ht) f hf.smooth
  have h1 := h.equation 0 le_rfl s hs f hf.smooth
  have h2 := h.equation s hs t ht f hf.smooth
  have he : output X f 0 t =ᵐ[P] fun w => output X f 0 s w + output X f s t w :=
    h.cadlag.mono fun _ hw => (output_join f hf hw le_rfl hs ht).symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) h0.centered.1
    (fun _ _ _ => h1.centered.1.integrableOn) _ (h1.adapted hs).1.aestronglyMeasurable
  intro A hA _
  rw [integral_congr_ae (ae_restrict_of_ae he),integral_add h1.centered.1.integrableOn
    h2.centered.1.integrableOn,h2.centered.2 _ hA,add_zero]

def cutMark (a d : ℝ) (u : Density Ω) (f : ℝ → ℝ) (w : Ω) (p : Mark) :=
  f p.2.1 * Cut.J a d (u p.1 w p.2.1) p.2.2

theorem CutSolution.jumps (h : CutSolution R d μ X u) (hf : Test f) :
    ∀ᵐ w ∂P, ∀ t > 0, SPDE.eval (X t w) f - SPDE.eval (prior X w t) f =
      ∫ p in Cloud.level t, cutMark a d u f w p ∂R.toNoise.N w := by
  have hj (n : ℕ) : ∀ᵐ w ∂P, ∀ t ∈ Ioo (0:ℝ) n, ∀ v : ℝ,
      Across (fun r => output X f 0 r w) t v →
      v = ∫ p in Cloud.level t, cutInput a d u f 0 n w p ∂R.toNoise.N w := by
    have hi := h.equation 0 le_rfl n (Nat.cast_nonneg _) f hf.smooth
    exact hi.local_jump (I := output X f 0) (σ := fun _ => n)
      (cut_known _ _ _ _ h.predictable hf.meas) (Nat.cast_nonneg _) (fun _ => le_rfl)
      (fun _ hr => (h.conditional hf hr.1 hr.2).mono fun _ hw _ => hw)
  filter_upwards [h.cadlag,ae_all_iff.mpr hj] with w hc hw t ht
  obtain ⟨n,hn⟩ := exists_nat_gt t
  rw [hw n t ⟨ht,hn⟩ _ (across_output hc hf ht)]
  refine setIntegral_congr_fun (Cloud.mlevel _) (fun p hp => ?_)
  have hp' : p.1 = t := hp
  exact ite_eq_left (show p.1 ∈ Ioc (0:ℝ) n from hp' ▸ ⟨ht,hn.le⟩)

theorem CutSolution.at_atom (h : CutSolution R d μ X u) :
    ∀ᵐ w ∂P, ∀ p : Mark, R.N w {p} ≠ 0 →
      X p.1 w = Cut.place (prior X w p.1) p.2.1 (Cut.J a d (u p.1 w p.2.1) p.2.2) := by
  apply identify_simultaneously (R := fun w p => R.N w {p} ≠ 0)
    (U := fun w p => X p.1 w) (V := fun w p =>
      Cut.place (prior X w p.1) p.2.1 (Cut.J a d (u p.1 w p.2.1) p.2.2))
  intro f hf
  obtain ⟨C,hC⟩ := hf.2.exists_bound_of_continuous hf.1.continuous
  have hb : Heat.BB f := ⟨hf.meas,C,fun x => by rw [← Real.norm_eq_abs]; exact hC x⟩
  filter_upwards [h.jumps hf,R.toNoise.simple_marks] with w hw hs p hp
  obtain ⟨ht,_⟩ := (hs.atom hp).1
  have hn := Cut.J_nn a d (u p.1 w p.2.1) p.2.2
  have he := hw p.1 ht
  rw [hs.level_eq hp,integral_dirac,cutMark] at he
  rw [Cut.place_eval _ _ hn hb]
  linarith only [he]

theorem CutSolution.off_atoms (h : CutSolution R d μ X u) :
    ∀ᵐ w ∂P, ∀ t > 0, (∀ p : Mark, p.1 = t → R.N w {p} = 0) → X t w = prior X w t := by
  have hh : ∀ᵐ w ∂P, ∀ t, (0 < t ∧ ∀ p : Mark, p.1 = t → R.N w {p} = 0) →
      X t w = prior X w t := by
    apply identify_simultaneously (R := fun w t =>
      0 < t ∧ ∀ p : Mark, p.1 = t → R.N w {p} = 0)
      (U := fun w t => X t w) (V := prior X)
    intro f hf
    filter_upwards [h.jumps hf,R.toNoise.simple_marks] with w hw hs t ht
    have he := hw t ht.1
    rw [Measure.restrict_eq_zero.mpr (hs.empty ht.2),integral_zero_measure] at he
    exact sub_eq_zero.mp he
  exact hh.mono fun _ hw t ht he => hw t ⟨ht,he⟩

end StableHeat.Counting

