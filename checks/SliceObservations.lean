import checks.SliceLimits

noncomputable section
namespace StableHeat.Selection.Randomized
open Real Set MeasureTheory Filter Topology Heat SPDE Cloud Mix
open scoped ENNReal NNReal

variable {a L η d t c r ε x y z : ℝ} {μ ν : State} {J i n : ℕ} {H : Bounds}
  {U : Rule} {R : ℕ → ℝ} {C B : ℝ≥0}
open Joint Manuscript.Mesh
variable {T l u m : ℝ} {X Y : Lone T} {V : ℕ → Lone T} {φ : ℝ → ℝ}

def localProbe (a L : ℝ) (i : ℕ) (x : ℝ) :=
  Mix.center x (Mix.test a (grid (i+1)) (fun y => L*exp (-(1/64)*y^2)))

def fromFields (a L : ℝ) (J : ℕ) (X : Lone T) (v : ℝ × ℝ) : Observations :=
  (pulse a (grid J)*X v,pairPoint (fun _ => 1) X v.1,fun n => ∑ i ∈ Finset.range n,
    (1-exp (-pairPoint (localProbe a L i v.2) X v.1)))

lemma fixed_meas (X : Lone T) {f : ℝ → ℝ → ℝ} (hm : Measurable (Function.uncurry f)) :
    Measurable fun v : ℝ × ℝ => pairPoint (f v.2) X v.1 :=
  param_integral (((Lp.stronglyMeasurable X).measurable.comp
    (measurable_fst.fst.prodMk measurable_snd)).mul
    (hm.comp (measurable_fst.snd.prodMk measurable_snd)))

lemma fromFields_meas (a L J) (X : Lone T) : Measurable (fromFields a L J X) := by
  have hm : Measurable fun v : ℝ × ℝ => pairPoint (fun _ => 1) X v.1 :=
    fixed_meas X (f := fun _ _ => 1) measurable_const
  refine ((Lp.stronglyMeasurable X).measurable.const_mul _).prodMk
    (hm.prodMk (Measurable.of_eval fun n => Finset.measurable_fun_sum _ fun i _ =>
      measurable_const.sub (Measurable.exp (Measurable.neg ?_))))
  apply fixed_meas X (f := localProbe a L i)
  unfold Function.uncurry localProbe Mix.center Mix.test
  fun_prop

lemma fromFields_tendsto (hL : 0 ≤ L) (a J) {v : ℝ × ℝ}
    (he : Tendsto (fun n => V n v) atTop (𝓝 (X v))) (hv : sliceGood V X v.1) :
    Tendsto (fun n => fromFields a L J (V n) v) atTop (𝓝 (fromFields a L J X v)) := by
  obtain ⟨hi,hx,ht⟩ := hv
  refine (he.const_mul _).prodMk_nhds ((spatial_limit hi hx ht (φ := fun _ => 1)
    measurable_const (c := 1) (fun _ => by norm_num)).prodMk_nhds
    (tendsto_pi_nhds.mpr fun n => tendsto_finsetSum _ fun i _ => ?_))
  have hb : BB (localProbe a L i v.2) :=
    (center_data (grid_local a hL le_rfl (i+1)).hg v.2).toBB
  obtain ⟨c,hc⟩ := hb.bound
  exact tendsto_const_nhds.sub ((Real.continuous_exp.tendsto _).comp
    (spatial_limit hi hx ht hb.meas hc).neg)

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.fromFields_meas
#print axioms StableHeat.Selection.Randomized.fromFields_tendsto

