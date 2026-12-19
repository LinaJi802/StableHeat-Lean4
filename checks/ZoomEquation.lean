import checks.ZoomTest

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson ProbabilityTheory Function Space
variable {a d s t r T h ξ z : ℝ} {μ η : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}
namespace Zoom
variable (D : Zoom a)
variable {f g : ℝ → ℝ}

open Joint Paper

omit m in
lemma drift_eq (hf : Test f) {w : Ω} (hc : IsCadlag (fun s => X (max s 0) w)) (t) :
    drift (D.path X) f w 0 t = drift X (D.test f) w D.S (D.clock t) := by
  have hi := along (D.valid hf).eval_lap_cont hc D.hS (D.clock t)
  have he := D.integral_clock t hi
  simp only [drift,path,D.lap_weak hf,integral_const_mul]
  rw [he,← mul_assoc D.h,mul_inv_cancel₀ D.hh.ne',one_mul]

omit m in
lemma output_eq (hf : Test f) {w : Ω} (hc : IsCadlag (fun s => X (max s 0) w)) (t) :
    output (D.path X) f 0 t w = output X (D.test f) D.S (D.clock t) w := by
  rw [output,output,D.drift_eq hf hc]
  simp only [path,D.clock_zero,D.eval_zoom _ hf.meas,test]

lemma boost_eq (hy : 0 ≤ z) :
    D.weight * z^(1/a) * D.jumpUnit = (D.densityFactor*z)^(1/a) := by
  rw [mul_right_comm,mul_rpow D.density_pos.le hy]
  exact congrArg (· * z^(1/a)) D.jump_balance

omit m in
lemma source_eq (hu : ∀ t w x, 0 ≤ u t w x) (f t) :
    D.lift (source a u (D.test f) D.S (D.clock t)) =
    source a (D.field u) f 0 t := by
  funext w p
  obtain ⟨s,y,z⟩ := p
  have ht : D.clock s ∈ Ioc D.S (D.clock t) ↔ s ∈ Ioc 0 t :=
    and_congr (D.after_iff _) D.mono.le_iff_le
  have hf : D.test f (D.place y) = D.weight * f y :=
    congrArg (fun r => D.weight * f r) (D.offset_place y)
  simp only [lift,source,comp_apply,shape,big,Prod.map_apply,panel,field,hf,ht,Dynkin.root,jump]
  split
  · rw [←D.boost_eq (hu _ _ _)]
    ring
  rfl

end Zoom

end StableHeat.Restart

#print axioms StableHeat.Restart.Zoom.drift_eq
#print axioms StableHeat.Restart.Zoom.output_eq
#print axioms StableHeat.Restart.Zoom.boost_eq
#print axioms StableHeat.Restart.Zoom.source_eq

