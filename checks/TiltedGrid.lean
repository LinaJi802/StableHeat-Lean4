import checks.ArbitraryGridTolerance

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

structure GridControl (N : Noise a P ℱ) (μ : State) (X : Path Ω) (w : Density Ω)
    (c C : ℝ) (J : ℕ) (t x : ℝ) : Prop where
  point : Spot N μ X w (grid J) t x
  lower : c*grid J^ρ a (Lambda a) ≤ total P a (grid J) w t x
  weak : ∀ L ∈ Ioc (0:ℝ) 1,
    Weak (biased P a (grid J) w t x) (varGrid a L x t X) J C (ratio a)
  increments : ∀ L ∈ Ioc (0:ℝ) 1, ∀ j < J,
    (∫ ω, 1 - varGrid a L x t X j ω ∂biased P a (grid J) w t x) ≤ C*L^(a-1)

lemma grid_gaussian (hL : 0 ≤ L) (hl : L ≤ C) :
    Gaussian (1/64) C (fun y => L*exp (-(1/64)*y^2)) :=
  ⟨by fun_prop,fun y => ⟨by positivity,mul_le_mul_of_nonneg_right hl (exp_pos _).le⟩⟩

theorem projected_grid (ha : a ∈ Ioo (1:ℝ) 2) (hμ : μ ≠ 0) (S : Solution N μ X w) :
    ∃ c > 0, ∃ C > 0, ∀ᵐ z ∂spacetime,
      z.1 ∈ Icc (1:ℝ) 2 → |z.2| ≤ 1 → ∀ J, GridControl N μ X w c C J z.1 z.2 := by
  obtain ⟨_,c,hc,C,hC,hh⟩ := mix_by_projection ha hμ (show (0:ℝ) < 1/64 by norm_num) S
  refine ⟨c,hc,C,hC,?_⟩
  filter_upwards [S.density_point,hh] with z hz h ht hx J
  obtain ⟨hn,_,he,hm⟩ := h ht hx (grid J) (grid_mem J)
  have hp := (mul_pos hc (rpow_pos_of_pos (grid_pos J) _)).trans_le hn.1
  refine ⟨⟨S,ha,hz,ht,hx,grid_mem J,hp⟩,hn.1,?_,?_⟩
  · intro L hL
    have hj j := grid_local a hL.1.le hL.2 (j+1)
    refine ⟨fun j => regular_Z S hz.1.le (hj j).hg _,fun j ω =>
      ⟨(Z_bd _ _ (hj j).hg).1.le,(Z_bd _ _ (hj j).hg).2⟩,hC,ratio_mem ha,?_⟩
    intro i j hij hj'
    have hg := grid_gaussian hL.1.le hL.2
    have hu := hm _ _ (grid_anti hj') (grid_anti (Nat.add_le_add_right hij 1))
      (grid_le (i+1)) _ _ hg hg
    rw [grid_ratio _ hij] at hu
    exact (le_abs_self _).trans hu
  · exact fun L hL j hj => he _ ⟨grid_anti hj,grid_le (j+1)⟩ L hL _ (grid_gaussian hL.1.le le_rfl)

end StableHeat.Mix

#print axioms StableHeat.Mix.grid_gaussian
#print axioms StableHeat.Mix.projected_grid

