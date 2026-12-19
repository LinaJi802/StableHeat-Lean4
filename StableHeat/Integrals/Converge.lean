import StableHeat.Paper.Compatibility

/-! Completeness for the compensated elementary integrals in the local modular. -/
noncomputable section
namespace StableHeat.Poisson
open Real Set MeasureTheory Filter Topology Function Joint
open scoped ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t : ℝ} {F : Field Ω} {N : Noise a P ℱ} {Z U : ℕ → Ω → ℝ} {D : ℕ → Field Ω}

lemma clipped_cauchy {z : ℕ → ℝ}
    (h : (∑' n, ENNReal.ofReal (clipped (z n - z (n+1)))) ≠ ⊤) : CauchySeq z := by
  have hs : Summable (fun n => clipped (z n - z (n+1))) := by
    simpa only [ENNReal.toReal_ofReal (clipped_nn _)] using ENNReal.summable_toReal h
  apply cauchySeq_of_summable_dist
  apply hs.congr_atTop
  filter_upwards [hs.tendsto_atTop_zero.eventually (gt_mem_nhds one_pos)] with n hn
  rw [Real.dist_eq]
  exact min_eq_right (le_of_not_gt (fun he => hn.not_ge (le_min le_rfl he.le)))

lemma clipped_limit (hz : ∀ n, Measurable (Z n))
    (h : ∀ n, (∫⁻ w, ENNReal.ofReal (clipped (Z n w - Z (n+1) w)) ∂P) ≤ dime n) :
    ∀ᵐ w ∂P, Tendsto (fun n => Z n w) atTop (𝓝 (limUnder atTop fun n => Z n w)) := by
  let g := fun n w => ENNReal.ofReal (clipped (Z n w - Z (n+1) w))
  have hm (n) : Measurable (g n) :=
    (clipped_cont.measurable.comp ((hz n).sub (hz (n+1)))).ennreal_ofReal
  have hi : (∫⁻ w, ∑' n, g n w ∂P) < ∞ := by
    rw [lintegral_tsum fun n => (hm n).aemeasurable]
    exact (tsum_le_tsum (g := dime) (f := fun n => ∫⁻ w, g n w ∂P) h).trans_lt
      (ENNReal.tsum_geometric_two.trans_lt (by norm_num))
  filter_upwards [ae_lt_top (Measurable.tsum hm) hi.ne] with w hw
  exact (clipped_cauchy (z := fun n => Z n w) hw.ne).tendsto_limUnder

variable [IsProbabilityMeasure P]

lemma Elementary.cauchy (h : ∀ n, Elementary N False t s (D n) (Z n) (U n))
    (ht : s ≤ t) (hf : FiniteAction P a F)
    (hd : ∀ᵐ w ∂P, Tendsto (fun n => charge a (D n) F w) atTop (𝓝 0)) (k : ℕ) :
    ∃ i : ℕ, ∀ n ≥ i, ∀ j ≥ i,
      (∫⁻ w, ENNReal.ofReal (clipped (Z n w - Z j w)) ∂P) ≤ dime k := by
  by_contra! bad
  choose f h₁ g h₂ hb using bad
  have hf' : Tendsto f atTop atTop := tendsto_atTop_mono h₁ tendsto_id
  have hg' : Tendsto g atTop atTop := tendsto_atTop_mono h₂ tendsto_id
  choose Y R hy he using fun n => (h (f n)).add (h (g n)).neg
  have hr : ∀ᵐ w ∂P, Tendsto (fun n => R n w) atTop (𝓝 0) := by
    filter_upwards [hd,ae_all_iff.mpr fun n =>
      charge_tri (h (f n)).finiteAction hf (h (g n)).finiteAction] with w hw hh
    have hu := ((hw.comp hf').add (hw.comp hg')).const_mul 4
    rw [add_zero,mul_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun n => (hy n).nn _) (fun n => ?_)
    simp only [comp_apply]
    rw [← ((hy n).properties w).2.2.2,charge_flip a (D (g n)) F]
    exact hh n
  obtain ⟨l,_,hl⟩ := Elementary.vanish hy ht hr
  let A := fun n w => Z (f (l n)) w - Z (g (l n)) w
  have hm n : Measurable (Z n) := ((h n).adapted ht).1.mono (ℱ.le _) le_rfl
  have ha n : Measurable (A n) := (hm _).sub (hm _)
  have hv : ∀ᵐ w ∂P, Tendsto (fun n => A n w) atTop (𝓝 0) := by
    filter_upwards [hl,ae_all_iff.mpr he] with w hw hw'
    exact hw.congr' (Eventually.of_forall fun n => by rw [hw' (l n)]; rfl)
  obtain ⟨n,hn⟩ := (clip_bound ha (clip_expectation ha hv) k).exists
  exact (hb (l n)).not_ge hn

theorem Elementary.limit (h : ∀ n, Elementary N False t s (D n) (Z n) (U n))
    (ht : s ≤ t) (hf : FiniteAction P a F)
    (hd : ∀ᵐ w ∂P, Tendsto (fun n => charge a (D n) F w) atTop (𝓝 0)) :
    ∃ X, LocalIntegral N s t F X := by
  choose k hk using fun n => Elementary.cauchy h ht hf hd n
  let l := fun n => max n (max (k n) (k (n-1)))
  have hl : Tendsto l atTop atTop := tendsto_atTop_mono (fun _ => le_max_left _ _) tendsto_id
  have hm n : Measurable (Z (l n)) := ((h _).adapted ht).1.mono (ℱ.le _) le_rfl
  have he := clipped_limit (P := P) (Z := Z ∘ l) hm (fun n =>
    hk n (l n) (le_max_of_le_right (le_max_left _ _)) (l (n+1))
      (le_max_of_le_right (le_max_right _ _)))
  exact ⟨_,hf,D ∘ l,Z ∘ l,U ∘ l,fun _ => h _,hd.mono (fun _ hw => hw.comp hl),he⟩

end StableHeat.Poisson
