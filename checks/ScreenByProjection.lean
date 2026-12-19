import checks.GridMassLimit

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D ε δ : ℝ} {f g : ℝ → ℝ} {u v F G : SpaceTime}
open SPDE Poisson
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {μ : State} {X : Path Ω} {w : Density Ω}
variable {h b c R : ℝ} {I : Window h l}
variable {J : ℕ} {η : ℝ}

theorem screen_by_projection (ha : a ∈ Ioo (1:ℝ) 2) (hμ : μ ≠ 0) (S : Solution N μ X w)
    (hη : 0 < η) : ∀ᶠ L in 𝓝[>] (0:ℝ),
      ∃ c > 0, ∃ B : Bounds, Screened P a L η X w B c := by
  obtain ⟨c,hc,C,_,hh⟩ := projected_grid ha hμ S
  obtain ⟨b,hb,d,hd,h⟩ := grid_density_tight S ha hc (show (0:ℝ) < 1/8 by norm_num)
  obtain ⟨D,hD,hD'⟩ := mass_cutoff (N := N) (X := X) (w := w) ha μ
    (show (0:ℝ) < 1/8 by norm_num)
  let B : Bounds := ⟨b,d,D,allowance C (ratio a) η,hb,hd,hD,allowance_pos _ _ hη⟩
  have hp := sub_pos.mpr ha.1
  have hl : Tendsto (fun L : ℝ => C*L^(a-1)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_rpow hp.ne',mul_zero,id_eq] using!
      (((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := 0))).rpow_const
        (Or.inr hp.le)).const_mul C)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one),
    hl.eventually (gt_mem_nhds (show 0 < η/2 by positivity))] with L hL hu he
  have hv : L ∈ Ioc (0:ℝ) 1 := ⟨hL,(show L < 1 from hu).le⟩
  refine ⟨c/2,by positivity,B,?_⟩
  filter_upwards [hh] with z hz ht hx J
  have H := hz ht hx J
  have hP := H.point.prob
  have hi := screen_inter (h H) (hD' H.point) (H.prefix hv hη (show C*L^(a-1) < η/2 from he).le)
  have hj : 1/2 ≤ (biased P a (grid J) w z.1 z.2).real
      {ω | Pass B a L η J z.2 (X z.1 ω) (w z.1 ω z.2)} :=
    hi.trans (measureReal_mono fun ω hw => ⟨hw.1,le_of_not_gt hw.2.1,hw.2.2⟩)
  refine le_trans ?_ (H.point.back (pass_meas B S H.point.hd.1.le z.2 J hv.1.le η))
  rw [show c/2*grid J^ρ a (Lambda a) = 1/2*(c*grid J^ρ a (Lambda a)) by ring]
  exact mul_le_mul hj H.lower (mul_nonneg hc.le (rpow_nonneg (grid_pos _).le _)) measureReal_nonneg

end StableHeat.Mix

#print axioms StableHeat.Mix.screen_by_projection

