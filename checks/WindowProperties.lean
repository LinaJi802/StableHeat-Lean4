import checks.RestoredPath
import checks.WholeClosedInterval

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details
open SPDE Counting Joint Poisson
open scoped StableHeat.Restart.Space
set_option synthInstance.maxSize 1024

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  [IsProbabilityMeasure P] {a T t C : ℝ} {N : Noise a P ℱ} {μ : SPDE.State}
  {u : SPDE.Density Ω} {φ : ℝ → ℝ} {F : Poisson.Field Ω}
  {I J : ℝ → Ω → ℝ} {Z : ℕ → ℝ → Ω → ℝ} {w : Ω} {i j n k : ℕ}

lemma radius_ge (n : ℕ) : (n:ℝ) + 1 ≤ radius n := by
  induction n with
  | zero => simp [radius]
  | succ n ih =>
    rw [radius,pow_succ,Nat.cast_succ]
    unfold radius at ih
    linarith [Nat.cast_nonneg (α := ℝ) n]

lemma window_flat {x : ℝ} (hx : x ∈ Icc (-(n:ℝ)) n) : window n x = 1 :=
  window_one ((abs_le.mpr hx).trans
    ((le_add_of_nonneg_right zero_le_one).trans (radius_ge n)))

theorem window_lap_limit : TendstoUniformly (fun n x => lap (window n) x)
    (fun _ => 0) atTop := by
  obtain ⟨C,_,hc⟩ := SPDE.cutoff_bound
  have hh := (tendsto_const_nhds (x := C)).div_atTop
    ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp radius_top)
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [hh.eventually (gt_mem_nhds hε)] with n hn x
  simp only [Real.dist_eq,zero_sub,abs_neg]
  exact lt_of_le_of_lt (hc _ (radius_pos n) x) hn

lemma window_family :
    (∀ j, SPDE.Test (window j) ∧ (∀ x ∈ Icc (-(j:ℝ)) j, window j x = 1)) ∧
    (∀ x, Monotone (fun j => window j x) ∧ Tendsto (fun j => window j x) atTop (𝓝 1)) ∧
    TendstoUniformly (fun n x => lap (window n) x) (fun _ => 0) atTop :=
  ⟨fun j => ⟨window_test j,fun _ hx => window_flat hx⟩,
    fun x => ⟨window_mono x,tendsto_const_nhds.congr' ((window_eventually x).mono fun _ h => h.symm)⟩,
    window_lap_limit⟩

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.radius_ge
#print axioms Manuscript.Mesh.window_flat
#print axioms Manuscript.Mesh.window_lap_limit
#print axioms Manuscript.Mesh.window_family

