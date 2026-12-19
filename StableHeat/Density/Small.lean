import StableHeat.Density.Atom

/-! The sharp upper small-density bound, Lemma 2.5. -/
noncomputable section
namespace StableHeat.SPDE
open Real Set MeasureTheory Topology Filter Heat Poisson
variable {a s τ L b C y : ℝ} {μ : State} {f g : ℝ → ℝ}

lemma exp_gap {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    exp (-x) - exp (-y) ≤ y - x := by
  have h₁ := (small_exp (sub_nonneg.mpr hxy)).2
  have h₂ : 0 ≤ 1-exp (-(y-x)) := sub_nonneg.mpr
    (exp_le_one_iff.mpr (neg_nonpos.mpr (sub_nonneg.mpr hxy)))
  have he : exp (-x) * (1-exp (-(y-x))) = exp (-x) - exp (-y) := by
    rw [mul_sub,mul_one,← exp_add,show -x + -(y-x) = -y by ring]
  exact he.ge.trans ((mul_le_of_le_one_left h₂ (exp_le_one_iff.mpr (neg_nonpos.mpr hx))).trans h₁)

lemma transform_gap (μ : State) (hf : Data f) (hg : Data g)
    (hle : ∀ x, f x ≤ g x) (hb : ∀ x, g x - f x ≤ C) :
    transform f μ - transform g μ ≤ C*mass μ := by
  apply (exp_gap (eval_nn μ hf.nn) (integral_mono hf.integrable hg.integrable hle)).trans
  unfold eval
  rw [← integral_sub hg.integrable hf.integrable,← eval_one μ,← eval_scale]
  exact integral_mono (hg.integrable.sub hf.integrable) (integrable_const _)
    (fun x => by simpa using hb x)

lemma strip_deficit (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) :
    ∃ C > 0, ∀ s ≥ τ, ∀ L > 0, ∀ y x,
      infiniteTest a s y x - diracTest a L s y x ≤ C*L^(-q a (Lambda a)) := by
  obtain ⟨C,hC,hc⟩ := point_deficit ha (d := 0) (by norm_num)
  have hp := zero_lt_one.trans (one_lt_p ha)
  have hr := (rates ha).1
  refine ⟨C*τ^(-(p a + ρ a (Lambda a))),by positivity,fun s hs L hL y x => ?_⟩
  have hs' := hτ.trans_le hs
  have hi := (hc (L*s^γ a) (by positivity) ((x-y)/√s)).2
  rw [neg_zero,zero_mul,exp_zero,mul_one,mul_rpow hL.le (rpow_nonneg hs'.le _),
    ← rpow_mul hs'.le,mul_neg,gamma_q ha] at hi
  rw [infiniteTest,diracTest,point_scaling ha hL.le hs',← mul_sub]
  apply (mul_le_mul_of_nonneg_left hi (rpow_nonneg hs'.le _)).trans
  calc
    _ = C*s^(-(p a + ρ a (Lambda a)))*L^(-q a (Lambda a)) := by
      rw [neg_add,rpow_add hs']; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hτ hs (by linarith)) hC.le

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X : Path Ω} {u : Density Ω}

lemma Solution.positive_laplace (h : Solution N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hd : DensityPoint P X u s y) (hL : 0 ≤ L) :
    (∫ ω in {ω | 0 < u s ω y}, exp (-(L*u s ω y)) ∂P) =
      transform (diracTest a L s y) μ - transform (infiniteTest a s y) μ := by
  let A := {ω | u s ω y = 0}
  have hm : MeasurableSet A := measurableSet_eq_fun (h.predictable.sample _ _) measurable_const
  have e : {ω | 0 < u s ω y} = Aᶜ := by
    ext ω
    exact (h.nonneg s ω y).lt_iff_ne.trans (ne_comm)
  rw [e,setIntegral_compl hm (density_exp_int h hL s y),h.point_laplace ha hd hL,
    ← h.density_atom ha hd]
  congr 1
  refine Eq.trans (setIntegral_congr_fun hm (g := fun _ => 1) ?_) ?_
  · intro ω hω
    simp [show u s ω y = 0 from hω]
  · simp [A]

lemma Solution.density_upper (h : Solution N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hτ : 0 < τ) :
    ∃ C > 0, ∀ s ≥ τ, ∀ y, DensityPoint P X u s y → ∀ L > 0,
      (∫ ω in {ω | 0 < u s ω y}, exp (-(L*u s ω y)) ∂P) ≤ C*L^(-q a (Lambda a)) := by
  obtain ⟨C,hC,hc⟩ := strip_deficit ha hτ
  have hp := mass_nn μ
  refine ⟨C*(mass μ+1),by positivity,fun s hs y hd L hL => ?_⟩
  rw [h.positive_laplace ha hd hL.le]
  apply (transform_gap μ (dirac_data ha hL.le hd.1 y) (infinite_data ha hd.1 y)
    (fun x => dirac_le_infinite ha hL.le hd.1 x y) (hc s hs L hL y)).trans
  rw [mul_right_comm C (mass μ+1)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)

theorem Solution.small_density (h : Solution N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hτ : 0 < τ) :
    ∃ C > 0, ∀ᵐ z ∂spacetime, τ ≤ z.1 → ∀ b > 0,
      P.real {ω | 0 < u z.1 ω z.2 ∧ u z.1 ω z.2 ≤ b} ≤ C*b^(q a (Lambda a)) := by
  obtain ⟨C,hC,hc⟩ := h.density_upper ha hτ
  refine ⟨exp 1*C,by positivity,?_⟩
  filter_upwards [h.density_point] with z hz hs b hb
  let A := {ω | 0 < u z.1 ω z.2 ∧ u z.1 ω z.2 ≤ b}
  let D := {ω | 0 < u z.1 ω z.2}
  let H := fun ω => exp (-(b⁻¹*u z.1 ω z.2))
  have hi := density_exp_int h (inv_pos.mpr hb).le z.1 z.2
  have he : P.real A * exp (-1) ≤ ∫ ω in D, H ω ∂P := by
    rw [← smul_eq_mul,← setIntegral_const]
    refine (integral_mono_ae (integrable_const _) hi.integrableOn ?_).trans
      (setIntegral_mono_set hi.integrableOn (ae_of_all _ fun _ => (exp_pos _).le)
        (ae_of_all _ fun _ hω => hω.1))
    have hm := h.predictable.sample z.1 z.2
    have hA : MeasurableSet A := (measurableSet_lt (measurable_const (a := (0:ℝ))) hm).inter
      (measurableSet_le hm (measurable_const (a := b)))
    filter_upwards [ae_restrict_mem hA] with ω hω
    exact exp_le_exp.mpr (neg_le_neg ((inv_mul_le_iff₀ hb).mpr (by simpa using hω.2)))
  have ht := he.trans (hc _ hs _ hz _ (inv_pos.mpr hb))
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),inv_rpow hb.le,rpow_neg hb.le,inv_inv] at ht
  exact ht.trans_eq (by ring)

end StableHeat.SPDE
