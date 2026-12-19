import checks.AlarmBoundary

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

def deficit (f : ℝ → ℝ) (u : States) := net u - 2 * localTest f u

def worse (a d : ℝ) (u v : States) (f g : ℝ → ℝ) (t : ℝ) (w : World) :=
  max (deficit f (evolve a d u t w)) (deficit g (evolve a d v t w))

def overCap (a d : ℝ) (u v : States) (K t : ℝ) (w : World) :=
  max (net (evolve a d u t w)) (net (evolve a d v t w)) - K

def pairExit (a d : ℝ) (u v : States) (f g : ℝ → ℝ) := alarm (worse a d u v f g)

def pairLimitTime (a d : ℝ) (u v : States) (f g : ℝ → ℝ) (K : ℝ) (w : World) :=
  min (pairExit a d u v f g w) (alarm (overCap a d u v K) w)

lemma test_cont (hf : Mask f L) : Continuous (localTest f) := by
  have he := eval_continuous hf.reg.smooth.continuous hf.abs_le
  exact (he.comp continuous_fst).sub (he.comp continuous_snd)

lemma deficit_cont (hf : Mask f L) : Continuous (deficit f) :=
  net_cont.sub (continuous_const.mul (test_cont hf))

lemma worse_right (hf : Mask f L) (hg : Mask g L)
    (hu : regularPair (walk a d u w)) (hv : regularPair (walk a d v w)) :
    IsRightContinuous (fun t => worse a d u v f g (max t 0) w) :=
by
  have h₁ := IsRightContinuous.continuous_comp hu (deficit_cont hf)
  have h₂ := IsRightContinuous.continuous_comp hv (deficit_cont hg)
  exact h₁.continuous_comp₂ (φ := max) h₂ (continuous_fst.max continuous_snd)

lemma over_right (hu : regularPair (walk a d u w)) (hv : regularPair (walk a d v w)) (K) :
    IsRightContinuous (fun t => overCap a d u v K (max t 0) w) :=
  ((IsRightContinuous.continuous_comp hu net_cont).continuous_comp₂ (φ := max)
    (IsRightContinuous.continuous_comp hv net_cont)
      (continuous_fst.max continuous_snd)).sub IsRightContinuous.const

lemma pair_stops (a d u v) (hf : Mask f L) (hg : Mask g L) :
    IsStoppingTime (flow a) (pairExit a d u v f g) := by
  apply alarm_stops
  intro t
  exact ((excess_meas a d u.1 u.2 t).sub
    (measurable_const.mul (read_tested a d u.1 u.2 hf.reg.bb t))).max
      ((excess_meas a d v.1 v.2 t).sub
        (measurable_const.mul (read_tested a d v.1 v.2 hg.reg.bb t)))

lemma limited_stops (a d u v) (hf : Mask f L) (hg : Mask g L) (K) :
    IsStoppingTime (flow a) (pairLimitTime a d u v f g K) :=
  (pair_stops a d u v hf hg).min (alarm_stops fun t =>
    ((excess_meas a d u.1 u.2 t).max (excess_meas a d v.1 v.2 t)).sub measurable_const)

lemma limited_nn (a d u v f g K w) : ↑(0:ℝ) ≤ pairLimitTime a d u v f g K w :=
  le_min (alarm_nn ..) (alarm_nn ..)

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.worse_right
#print axioms StableHeat.Cut.Concentration.pair_stops
#print axioms StableHeat.Cut.Concentration.limited_stops
#print axioms StableHeat.Cut.Concentration.limited_nn

