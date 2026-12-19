import checks.RecordLimit

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson ProbabilityTheory Function Space
variable {a d s t r T h ξ z : ℝ} {μ η : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}
variable {j : Side} {Q : Measure Record} {Z : Ω → Record}
open Joint Paper
variable {F G : Poisson.Field Record} {U : Poisson.Field Ω} {g : Mark → ℝ}
  {D : ℕ → Poisson.Field Record} {C : Record → ℝ} {W : Ω → ℝ}

variable [IsProbabilityMeasure P]

lemma payment_subseq (hw : LocalIntegral N s t U W) (ht : s ≤ t)
    (hs : 0 ≤ s) (hz : Measurable Z) (hp : Respects ℱ Z)
    (hn : marks ∘ Z =ᵐ[P] N.N) (hF : ∀ᵐ w ∂P, F (Z w) =ᵐ[intensity a] U w)
    (hD : ∀ n, Plan a history.rightCont t s (D n))
    (hd : ∀ᵐ R ∂P.map Z, Tendsto (fun n => charge a (D n) F R) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
      ∀ᵐ w ∂P, Tendsto (fun n => pay a (D (k n)) (Z w)) atTop (𝓝 (W w)) := by
  choose Y V hy using fun n => (pull_plan hp hs (hD n)).realize N
  have he : ∀ᵐ w ∂P, Tendsto (fun n => charge a (D n ∘ Z) U w) atTop (𝓝 0) := by
    filter_upwards [ae_of_ae_map hz.aemeasurable hd,hF] with w h h'
    refine h.congr' (Eventually.of_forall fun n => integral_congr_ae ?_)
    filter_upwards [h'] with p he
    simp only [comp_apply,he]
  obtain ⟨_,_,_,h₁,h₂,h₃⟩ := hw.approx
  obtain ⟨k,hk,hk'⟩ := Elementary.close h₁ hy ht h₂ he hw.field h₃
  refine ⟨k,hk,?_⟩
  filter_upwards [hk',ae_all_iff.mpr fun n => (hy n).payment_eq,hn] with w hx he hn'
  refine hx.congr' (Eventually.of_forall fun n => ?_)
  simp only [comp_apply] at hn'
  simp only [he,Poisson.payment,pay,comp_apply,hn']

theorem record_integral (hw : LocalIntegral N s t U W) (hs : 0 ≤ s) (ht : s ≤ t)
    (hz : Measurable Z) (hp : Respects ℱ Z) (hn : marks ∘ Z =ᵐ[P] N.N)
    (hf : Known history.rightCont F) (hu : ∀ R p, p.1 ∉ Ioc s t → F R p = 0)
    (hF : ∀ᵐ w ∂P, F (Z w) =ᵐ[intensity a] U w)
    (hc : Measurable C) (he : C ∘ Z =ᵐ[P] W) : RecordLimit a s t (P.map Z) F C := by
  have hi : FiniteAction (P.map Z) a F := by
    refine ⟨hf.meas,(ae_map_iff hz.aemeasurable (mfinite a hf.meas)).mpr ?_⟩
    filter_upwards [hw.field.finite,hF] with w hi h
    exact hi.congr (h.symm.mono fun _ hp => congrArg toll hp)
  obtain ⟨D,hD,hd⟩ := hf.local_approximation hs ht hi hu
  obtain ⟨k,hk,hk'⟩ := payment_subseq hw ht hs hz hp hn hF hD hd
  refine ⟨hi,D ∘ k,fun _ => hD _,hd.mono fun _ h => h.comp hk,?_⟩
  refine (ae_map_iff hz.aemeasurable (measurableSet_tendsto_fun
    (fun n => mpay (hD (k n))) hc)).mpr ?_
  filter_upwards [hk',he] with w hx he'
  rw [←he'] at hx
  exact hx

end StableHeat.Restart

#print axioms StableHeat.Restart.payment_subseq
#print axioms StableHeat.Restart.record_integral

