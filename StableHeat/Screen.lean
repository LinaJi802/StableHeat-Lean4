import StableHeat.Screen.Density

/-! Proposition 3.4. Simultaneous screening under the original law. -/
noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal
open SPDE Poisson
variable {a b c d l s t r T L ε δ h x y z C D R : ℝ} {f g : ℝ → ℝ} {μ : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X : Path Ω} {u : Density Ω}


structure Bounds where
  c₁ : ℝ
  c₂ : ℝ
  c₃ : ℝ
  C₀ : ℝ
  p₁ : 0 < c₁
  p₂ : 0 < c₂
  p₃ : 0 < c₃
  p₀ : 0 < C₀

def Pass (B : Bounds) (a L η : ℝ) (J : ℕ) (x : ℝ) (ν : State) (w : ℝ) :=
  pulse a (grid J)*w ∈ Icc B.c₁ B.c₂ ∧ mass ν ≤ B.c₃ ∧
    ∀ n ≤ J, ledger a L x n ν ≤ η*n+B.C₀

lemma bill_meas (a x : ℝ) (hL : 0 ≤ L) (j : ℕ) :
    Measurable (bill a L x j) :=
  measurable_const.sub (transform_meas
    (center_data (grid_local a hL le_rfl (j+1)).hg x).meas
    (center_data (grid_local a hL le_rfl (j+1)).hg x).nn)

lemma ledger_meas (a x : ℝ) (hL : 0 ≤ L) (n : ℕ) :
    Measurable (ledger a L x n) :=
  Finset.measurable_fun_sum _ (fun j _ => bill_meas a x hL j)

omit [IsProbabilityMeasure P] in
lemma pass_meas (B : Bounds) (S : Solution N μ X u) (ht : 0 ≤ t) (x : ℝ) (J : ℕ)
    (hL : 0 ≤ L) (η : ℝ) :
    MeasurableSet {ω | Pass B a L η J x (X t ω) (u t ω x)} := by
  have hm := (S.adapted t ht).mono (ℱ.le _) le_rfl
  simp only [Pass,ofPred_and]
  refine (band_m S (grid J) B.c₁ B.c₂ t x).inter ((measurableSet_le (measurable_mass.comp hm)
    measurable_const).inter ?_)
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
    measurableSet_le ((ledger_meas a x hL n).comp hm) measurable_const

lemma screen_inter {A B D : Set Ω} (hA : P.real Aᶜ ≤ 1/8) (hB : P.real B ≤ 1/8)
    (hD : 1-1/8 ≤ P.real D) : 1/2 ≤ P.real (A ∩ (Bᶜ ∩ D)) := by
  have hh : D ⊆ (Aᶜ ∪ B) ∪ (A ∩ (Bᶜ ∩ D)) := by
    intro ω hw
    by_cases ha : ω ∈ A
    · by_cases hb : ω ∈ B
      · exact Or.inl (Or.inr hb)
      · exact Or.inr ⟨ha,hb,hw⟩
    · exact Or.inl (Or.inl ha)
  have he := (measureReal_mono (μ := P) hh).trans ((measureReal_union_le _ _).trans
    (add_le_add (measureReal_union_le _ _) le_rfl))
  linarith

def Screened (P : Measure Ω) (a L η : ℝ) (X : Path Ω) (u : Density Ω)
    (B : Bounds) (c : ℝ) :=
  ∀ᵐ z ∂spacetime, z.1 ∈ Icc (1:ℝ) 2 → |z.2| ≤ 1 → ∀ J : ℕ,
    c * (grid J)^ρ a (Lambda a) ≤ P.real
      {ω | Pass B a L η J z.2 (X z.1 ω) (u z.1 ω z.2)}

lemma Constants.screen {η : ℝ} (K : Constants a μ 64) (S : Solution N μ X u)
    (hη : 0 < η) (hL : L ∈ Ioc (0:ℝ) 1) (he : K.enter*L^(a-1) ≤ η/2) :
    ∃ B : Bounds, Screened P a L η X u B (K.lo/2) := by
  obtain ⟨c,hc,d,hd,h⟩ := K.density_tight S
  obtain ⟨b,hb,hb'⟩ := mass_tight (N := N) (X := X) (u := u) K.ha μ
  let B : Bounds := ⟨c,d,b,allowance K.mixing (ratio a) η,hc,hd,hb,allowance_pos _ _ hη⟩
  refine ⟨B,?_⟩
  filter_upwards [S.density_point] with z hz ht hx J
  have H := K.spot S hz ht hx (grid_mem J)
  have hP := H.prob
  have hh := screen_inter (h H) (hb' H) (K.prefix H hL hη he)
  have hi : 1/2 ≤ (biased P a (grid J) u z.1 z.2).real
      {ω | Pass B a L η J z.2 (X z.1 ω) (u z.1 ω z.2)} := by
    refine hh.trans (measureReal_mono ?_)
    intro ω hw
    exact ⟨hw.1,le_of_not_gt hw.2.1,hw.2.2⟩
  refine le_trans ?_ (H.back (pass_meas B S hz.1.le z.2 J hL.1.le η))
  rw [show K.lo/2*grid J^ρ a (Lambda a) = 1/2*(grid J^ρ a (Lambda a)*K.lo) by ring]
  exact mul_le_mul hi (K.total_bounds S hz ht hx (grid_mem J)).1
    (mul_nonneg (rpow_nonneg (grid_pos _).le _) K.hlo.le) measureReal_nonneg

theorem screen {η : ℝ} (ha : a ∈ Ioo (1:ℝ) 2) (hμ : μ ≠ 0) (S : Solution N μ X u)
    (hη : 0 < η) : ∀ᶠ L in 𝓝[>] (0:ℝ),
      ∃ c > 0, ∃ B : Bounds, Screened P a L η X u B c := by
  obtain ⟨K⟩ := constants ha hμ (show (1:ℝ) ≤ 64 by norm_num)
  have hp := sub_pos.mpr ha.1
  have hl : Tendsto (fun L : ℝ => K.enter*L^(a-1)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_rpow hp.ne',mul_zero,id_eq] using!
      (((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := 0))).rpow_const
        (Or.inr hp.le)).const_mul K.enter)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one),
    hl.eventually (gt_mem_nhds (show 0 < η/2 by positivity))] with L hL hL' he
  exact ⟨K.lo/2,div_pos K.hlo (by norm_num),K.screen S hη ⟨hL,(show L<1 from hL').le⟩
    (show K.enter*L^(a-1)<η/2 from he).le⟩

end StableHeat.Mix
