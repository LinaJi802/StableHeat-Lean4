import checks.GroundCoefficient

noncomputable section
namespace StableHeat.Gap
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal
open Form Shooting Mix
open scoped BoundedContinuousFunction
variable {a s t T x y z C D R c b ε : ℝ} {u v V : SpaceTime}
  {Q : Frame a} {F G : ℝ →ᵇ ℝ} {g : ℝ → ℝ}

theorem residual_meter (Q : Frame a) (hs : 0 < s) (hu : Killed s t (Mix.potential a) u)
    (he : u s = incoming a s 1) (ht : s ≤ t) :
    ∃ hi : MemLp (gauged a (residualPath Q u) t) 2 m,
      ‖hi.toLp _‖ ≤ (s/t)^delta a := by
  obtain ⟨D,H⟩ := Covered.family Q hs hu (by rw [he]; exact incoming_covered hs _ _)
  have hh : MemLp (gauged a (residualPath Q u) t) 2 m :=
    (H.subtract (overlap Q / (√(normSq Q.G.ψ)/Form.Z)) ht).gauged_mem (right_mem_Icc.mpr ht)
  have hp := hs.trans_le ht
  refine ⟨hh,le_of_sq_le_sq ?_ (rpow_nonneg (div_nonneg hs.le hp.le) _)⟩
  rw [norm_ae hh.coeFn_toLp,residual_gauge Q _ hp]
  have hr := H.rank_one ht
  rw [gauged_start hs he] at hr
  have h₁ : normSq ((1 : ℝ →ᵇ ℝ) : ℝ → ℝ) = 1 := by simp [normSq]
  rw [h₁,mul_one] at hr
  exact hr

theorem ground_final_smoothing (Q : Frame a) (hs : 0 < s) (ht : s ≤ T/exp 1)
    (hu : Killed s T (Mix.potential a) u) (he : u s = incoming a s 1) (z) :
    exp (-(z^2)/2) * |gauged a u T z - overlap Q * Q.G.unit z| ≤
      exp (Lambda a) * mehlerC * (s/(T/exp 1))^delta a := by
  have hp := hs.trans_le ht
  have hT : 0 < T := by simpa using (lt_div_iff₀ (exp_pos _)).mp hp
  have hh := (last_unit hT (t := T/exp 1) rfl).2.1.le
  obtain ⟨hi,hb⟩ := residual_meter Q hs (hu.restrict le_rfl hh) he ht
  have hr : Killed (T/exp 1) T (Mix.potential a) (residualPath Q u) :=
    (hu.restrict ht le_rfl).sub ((Q.eig hp hh).scale hp _)
  have hh' := final_unit_estimate hT rfl hr (Q.rate hp _) hi z
  rw [residual_gauge Q _ hT] at hh'
  exact hh'.trans (mul_le_mul_of_nonneg_left hb (by unfold mehlerC; positivity))

end StableHeat.Gap

#print axioms StableHeat.Gap.residual_meter
#print axioms StableHeat.Gap.ground_final_smoothing

