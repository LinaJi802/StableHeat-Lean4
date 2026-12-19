import checks.JointEvent

noncomputable section
namespace StableHeat.Cut.Concentration
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w : World}
  {u v : States} {X Y : ℝ → States} {i j n : ℕ} {H : Target}

/-- A measurable majorant of the event of success at both marks. The
dyadic class is left closed. Applying the auxiliary product estimate at
the next smaller radius also covers equality of distance with r. -/
def jointCover (H : Target) (j : ℕ) (a d x y s : ℝ) (i : ℕ) (u v : States) :=
  necessary H a d x y s (horizon j) (i+1) u v

lemma joint_cover_meas (H : Target) (j a d x y s i u v) :
    MeasurableSet (jointCover H j a d x y s i u v) := by
  refine MeasurableSet.iUnion fun n => ?_
  exact (levelUp H n).mneed a d x y s (horizon j) (i+1)
    (measurable_const (a := u)) (measurable_const (a := v)) measurable_id'

theorem joint_bound (H : Target) (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hu : Ordered u) (hv : Ordered v) (hs : 0 ≤ s) (hj : 1 ≤ j)
    (hr : grid i ≤ Selection.distance s (y-x)) :
    (base a).real (jointCover H j a d x y s i u v) ≤
      H.factor * (grid i)^(-H.power) * (net u * net v) := by
  have hr' : grid (i+1) < Selection.distance s (y-x) := by
    rw [Mix.grid_succ]
    linarith only [grid_pos i,hr]
  exact H.shell_bound (grid_pos _) (i := i+1) (by rw [Mix.grid_succ];linarith)
    measureReal_nonneg (necessary_bound H ha hd hu hv (horizon_long hj) hs hr')

lemma joint_prob (H : Target) (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hu : Ordered u) (hv : Ordered v) (hs : 0 ≤ s) (hj : 1 ≤ j)
    (hr : grid i ≤ Selection.distance s (y-x))
    {E : Set World} (he : ∀ᵐ w ∂base a, w ∈ E → w ∈ simultaneous H j a d x y s u v) :
    (base a).real E ≤ H.factor * (grid i)^(-H.power) * (net u * net v) := by
  apply le_trans _ (joint_bound H ha hd hu hv hs hj hr)
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [he,simultaneous_need ha hd hu hv hs hj H x y (i+1)] with w hw hh
  exact fun he => hh (hw he)

open Selection Selection.Randomized

/-- Formula (4.23) on the common future space, after fixing the history
at the second accepted mark. The earlier pair u is read at the minimum
of the elapsed time and its own deadline, as encoded in simultaneous. -/
theorem accepted_joint {U : Rule} {coins : Coins} {p q : Mark}
    (hc : ∀ i, coins i ∈ Ioo (0:ℝ) 1) (hj : 1 ≤ U.j)
    (hs : Conditions a d B K U) (H : Target) (hu : Ordered u)
    (hq : accepted U a d μ B K w coins q) (ht : p.1 < q.1) (hr : grid i ≤ sep p q)
    {E : Set World} (he : ∀ᵐ ω ∂base a, ω ∈ E →
      ω ∈ simultaneous H U.j a d p.2.1 q.2.1 (q.1-p.1) u
        (Selection.seed a d μ U.j (wipe q.1 w) q)) :
    (base a).real E ≤ (H.factor * major a (relax U.H)) *
      (grid U.j)^StableHeat.p a * (grid i)^(-H.power) * net u := by
  have hp : 0 < Selection.credit a d μ U.j (wipe q.1 w) q := hs.gain_pos hc hq
  have hv := (seed_couple hs.ha hs.hd.1 hp).order
  apply (joint_prob H hs.ha hs.hd.1 hu hv (sub_nonneg.mpr ht.le) hj hr he).trans
  rw [net_seed]
  have hb : Selection.credit a d μ U.j (wipe q.1 w) q ≤ major a (relax U.H)*Selection.weight a U.j :=
    (hs.gain hc hq).2.2
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hu.nn)
    (mul_nonneg H.factor_pos.le (rpow_pos_of_pos (grid_pos _) _).le)).trans_eq ?_
  unfold Selection.weight
  ring

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.joint_bound
#print axioms StableHeat.Cut.Concentration.accepted_joint

