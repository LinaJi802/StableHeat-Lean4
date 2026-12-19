import checks.ZeroOnDivergence
import checks.CountableJumps
import StableHeat.Forecast.Field

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson ProbabilityTheory Function Space
variable {a d s t r T h ξ z : ℝ} {μ η : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}

private lemma clockIndex : (3/2:ℝ) ∈ Ioo (1:ℝ) 2 := by constructor <;> norm_num

/-- The clock merely selects strictly earlier times increasing in accuracy.
First take the one-sided limit and then remove the spatial smoothing. -/
def readField (X : Path Ω) : Density Ω := fun s w y =>
  max (finiteLimit (fun n => finiteLimit (fun i =>
    M (mesh n) y (Joint.sample clockIndex 0 i X s w)))) 0

omit m in
lemma readField_nn (X : Path Ω) (s w y) : 0 ≤ readField X s w y := le_max_right _ _

lemma readField_pred (hx : Observed ℱ X) : Predictable ℱ (readField X) := by
  let _ := pred ℱ
  exact (finiteLimit_meas (fun n => finiteLimit_meas (fun i =>
    Physical.mM ((Joint.sample_meas clockIndex 0 i hx).comp measurable_fst)
      (measurable_const (a := mesh n)) measurable_snd))).max measurable_const

omit m in
/-- On every path with a left limit, this is precisely the heat-kernel
recovery at times 1/n, n = 1, 2, ... . -/
theorem readField_left {w : Ω} (hs : 0 < s)
    (hl : Tendsto (fun t => X t w) (𝓝[<] s) (𝓝 μ)) (y : ℝ) :
    readField X s w y = finiteLimit (fun n => M (1/((n:ℝ)+1)) y μ) := by
  have ht : Tendsto (fun i => Joint.Clock.past clockIndex 0 i s) atTop (𝓝[<] s) :=
    tendsto_nhdsWithin_iff.mpr ⟨Joint.Clock.past_time clockIndex 0 hs,
      Eventually.of_forall fun i => (Joint.Clock.scheduled clockIndex 0 i hs).1⟩
  have hv : Tendsto (fun i => Joint.sample clockIndex 0 i X s w) atTop (𝓝 μ) := by
    simpa only [Joint.sample,ite_eq_left hs,comp_def] using hl.comp ht
  have hf (n) : Tendsto (fun i => M (mesh n) y (Joint.sample clockIndex 0 i X s w)) atTop
      (𝓝 (M (mesh n) y μ)) := ((Joint.M_cont (mesh_pos n) y).tendsto _).comp hv
  simp only [readField,finiteLimit_of_tendsto (hf _)]
  exact max_eq_left (finiteLimit_nn fun n => M_nn (mesh_pos n) y μ)

omit m in
theorem readField_divergent {w : Ω} (hs : 0 < s)
    (hl : Tendsto (fun t => X t w) (𝓝[<] s) (𝓝 μ)) {y : ℝ}
    (hn : ¬ ∃ x, Tendsto (fun n : ℕ => M (1/((n:ℝ)+1)) y μ) atTop (𝓝 x)) :
    readField X s w y = 0 := by
  rw [readField_left hs hl,finiteLimit_of_divergent hn]

omit m in
theorem readField_agrees {w : Ω} {f : ℝ → ℝ} (hs : 0 < s)
    (hl : Tendsto (fun t => X t w) (𝓝[<] s) (𝓝 (X s w)))
    (hm : Measurable f) (hn : ∀ y, 0 ≤ f y)
    (he : (X s w : Measure ℝ) = volume.withDensity fun y => ENNReal.ofReal (f y)) :
    readField X s w =ᵐ[volume] f := by
  have hi := density_int (μ := X s w) hm hn he
  filter_upwards [Heat.ae_P_limit hi hm] with y hy
  rw [readField_left hs hl y]
  change finiteLimit (fun n => M (mesh n) y (X s w)) = f y
  simp only [M_density (μ := X s w) hm hn he (mesh_pos _)]
  exact finiteLimit_of_tendsto (hy.comp mesh_limit)

end StableHeat.Restart

#print axioms StableHeat.Restart.readField_left
#print axioms StableHeat.Restart.readField_divergent

#print axioms StableHeat.Restart.readField_pred
#print axioms StableHeat.Restart.readField_agrees

