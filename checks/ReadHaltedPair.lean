import checks.RunningProductGrid

noncomputable section
namespace StableHeat.Cut.Concentration
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w : World}
  {u v : States} {X Y : ℝ → States} {i j n : ℕ} {H : Target}

open Manuscript.Details (inf_lower inf_strict)
open ProbabilityTheory
variable {D : ℝ → World → ℝ} {f g : ℝ → ℝ} {L h : ℝ} {A : Set World}
  {τ σ : World → WithTop ℝ} {l : ℕ}

def held (τ : World → WithTop ℝ) (D : ℝ → World → ℝ) (t : ℝ) (w : World) :=
  D (haltTime τ t w) w

def localProduct (a d : ℝ) (u v : States) (f g : ℝ → ℝ) (L K : ℝ) :=
  held (pairLimitTime a d u v f g K) (discounted a d u v f g L K)

lemma reduction_read (hτ : IsStoppingTime (flow a) τ) (L t : ℝ) :
    Measurable[flow a t] (fun w => reduction L (haltTime τ t w)) := by
  have he : Continuous (reduction L) := by unfold reduction; fun_prop
  exact he.measurable.comp (halt_read hτ t)

lemma test_read (hτ : IsStoppingTime (flow a) τ) (d u) (hf : Mask f L) (t) :
    Measurable[flow a t] (fun w => track a d u f w (haltTime τ t w)) :=
  ((eval_meas hf.reg.bb).comp (halt_at_state hτ d u.1 t)).sub
    ((eval_meas hf.reg.bb).comp (halt_at_state hτ d u.2 t))

lemma local_read (a d u v) (hf : Mask f L) (hg : Mask g L) (K t) :
    Measurable[flow a t] (localProduct a d u v f g L K t) := by
  have hτ := limited_stops a d u v hf hg K
  exact (reduction_read hτ L t).mul
    ((measurable_const.min (measurable_const.max (test_read hτ d u hf t))).mul
      (measurable_const.min (measurable_const.max (test_read hτ d v hg t))))

lemma local_nn (a d u v f g L) (hk : 0 ≤ K) (t w) :
    0 ≤ localProduct a d u v f g L K t w :=
  discounted_nn a d u v f g L hk _ _

lemma local_int (a d u v) (hf : Mask f L) (hg : Mask g L) (hk : 0 ≤ K) (ht : 0 ≤ t) :
    Integrable (localProduct a d u v f g L K t) (base a) :=
  Integrable.of_bound
    ((local_read a d u v hf hg K t).mono ((flow a).le _) le_rfl).aestronglyMeasurable
    (K*K) (ae_of_all _ fun w => discounted_bound a d u v f g hf.pos hk w _
      (halt_mem (limited_nn ..) ht).1)

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.local_read
#print axioms StableHeat.Cut.Concentration.local_nn
#print axioms StableHeat.Cut.Concentration.local_int

