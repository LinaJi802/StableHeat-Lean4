import checks.SpatialNoise

noncomputable section
namespace StableHeat.Spatial
open Set Real Filter Topology Function MeasureTheory ProbabilityTheory
open Poisson SPDE
open Cut (recenter recenter_mass recenter_eval recenter_lim recenter_ne)
open scoped ENNReal NNReal
variable {a s t r x y z b d ξ : ℝ} {μ ν : SPDE.State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {u v : SPDE.Density Ω} {X Y : SPDE.Path Ω}
  {D : Poisson.Field Ω} {f : Mark → ℝ} {φ : ℝ → ℝ} {M V : Ω → ℝ} {positive : Prop}

def moveField (x : ℝ) (D : Poisson.Field Ω) (w : Ω) (p : Mark) := D w (shift (-x) p)

lemma move_elementary (x : ℝ) (h : Elementary N positive t s D M V) :
    Elementary (moveNoise x N) positive t s (moveField x D) M V := by
  induction h with
  | zero s => exact .zero s
  | @branch s F G X Y V W B dec hB _ _ ih ik =>
    have he : moveField x (B.piecewise F G) =
        B.piecewise (moveField x F) (moveField x G) := by
      funext w p
      by_cases hw : w ∈ B
      · simp only [moveField,piecewise_eq_of_mem _ _ _ hw]
      · simp only [moveField,piecewise_eq_of_notMem _ _ _ hw]
    rw [he]
    exact .branch B hB ih ik
  | cons hs hsr hrt h hn _ ih =>
    have hr := Elementary.cons hs hsr hrt (shift_test h (-x)) (fun hv _ => hn hv _) ih
    rw [step_back x N h,action_back] at hr
    exact hr

lemma move_integral [SFinite P] (x : ℝ) (h : IsIntegral N positive s t D M) :
    IsIntegral (moveNoise x N) positive s t (moveField x D) M := by
  obtain ⟨A⟩ := h
  have hp := (MeasurePreserving.id P).prod (preserves a (-x))
  refine ⟨⟨fun n => moveField x (A.H n),A.Y,A.V,fun n => move_elementary x (A.simple n),
    hp.quasiMeasurePreserving.ae A.fieldLimit,?_,A.limit,A.dom⟩⟩
  obtain ⟨B,hB,hD⟩ := A.fieldDom
  exact ⟨_,hp.integrable_comp_of_integrable hB,fun n => hp.quasiMeasurePreserving.ae (hD n)⟩

end StableHeat.Spatial

#print axioms StableHeat.Spatial.move_elementary
#print axioms StableHeat.Spatial.move_integral

