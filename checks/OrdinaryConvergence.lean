import checks.SmallOrdinaryError

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat Function SPDE Poisson Joint
open scoped ENNReal NNReal
variable {a s t : ℝ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {F G : Poisson.Field Ω}
  {D E : ℕ → Poisson.Field Ω} {W : Ω → ℝ}

variable [IsProbabilityMeasure P]

/-- Predictable L¹ fields are legitimate
approximants, with the two ordinary integrals as their payments. -/
theorem ordinary_convergence (hw : LocalIntegral N s t F W) (hs : 0 ≤ s) (ht : s ≤ t)
    (hd : ∀ n, Known ℱ (D n)) (hi : ∀ n, Integrable (uncurry (D n)) (P.prod (intensity a)))
    (hu : ∀ n w p, p.1 ∉ Ioc s t → D n w p = 0)
    (hc : ∀ᵐ w ∂P, Tendsto (fun n => charge a (D n) F w) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n => Poisson.payment N (D n)) atTop W := by
  choose G hG hδ using fun n => (hd n).dense hs ht (hi n) (hu n) (dime_pos n)
  have herr := small_ordinary_error N hd (fun n => (hG n).known) hi (fun n => (hG n).int P)
    (fun n => (hδ n).le)
  have ha n : FiniteAction P a (D n) := ⟨(hd n).meas,(toll_int (hi n)).prod_right_ae⟩
  choose Y V hy using fun n => (hG n).realize N
  have hg : ∀ᵐ w ∂P, Tendsto (fun n => charge a (G n) F w) atTop (𝓝 0) := by
    filter_upwards [herr,hc,ae_all_iff.mpr fun n =>
      charge_tri (hy n).finiteAction (ha n) hw.field] with w h₁ h₂ h₃
    have he := (h₁.1.add h₂).const_mul 4
    rw [add_zero,mul_zero] at he
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
      (fun _ => charge_nn _ _ _ _) h₃
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => payment_ae N (hd n) (hi n))).mpr
  intro i hi'
  obtain ⟨_,_,_,he,hh,hz⟩ := hw.approx
  obtain ⟨k,hk,hk'⟩ := Elementary.close he (E := G ∘ i) (V := Y ∘ i) (W := V ∘ i)
    (fun n => hy (i n)) ht hh (hg.mono fun _ h => h.comp hi'.tendsto_atTop) hw.field hz
  obtain ⟨r,hr,hr'⟩ := strictMono_subseq_of_tendsto_atTop hk
  refine ⟨k ∘ r,hr',?_⟩
  filter_upwards [hk',herr,ae_all_iff.mpr fun n => (hy n).payment_eq] with w hx hv hp
  have hl := (hv.2.comp (hi'.comp hr').tendsto_atTop).add (hx.comp hr.tendsto_atTop)
  rw [zero_add] at hl
  exact hl.congr' (.of_forall fun n => by simp only [comp_apply,hp,sub_add_cancel])

end StableHeat.Restart

#print axioms StableHeat.Restart.ordinary_convergence

