import StableHeat.Atoms.Front
import StableHeat.WeakLp.Peak
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! Simultaneous convergence of the restrictions along a subsequence.
A weak L¹ maximal estimate on the rational clock suffices. -/
noncomputable section
namespace StableHeat.Poisson
open Set Real MeasureTheory Function Filter Topology
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {a s t r c v T L : ℝ} {N : Noise a P ℱ}
  {F G : Field Ω} {X Y Z V W : Ω → ℝ} {b : Prop} {A : Set Ω}
variable {D : Set ℝ} {p : Mark} {ν : Measure Mark} {f : Mark → ℝ}
open SPDE

lemma Approx.terminal_L1 (h : Approx N b 0 T F X) :
    Tendsto (fun n => ∫ w, |h.Y n w - X w| ∂P) atTop (𝓝 0) := by
  obtain ⟨B,hB,hb⟩ := h.dom
  have hi := (show IsIntegral N b 0 T F X from ⟨h⟩).centered.1
  have ht : Tendsto (fun n => ∫ w, |h.Y n w - X w| ∂P) atTop
      (𝓝 (∫ _ : Ω, (0:ℝ) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n =>
      ((h.simple n).centered.1.sub hi).abs.aestronglyMeasurable) (hB.add hi.abs) ?_ ?_
    · intro n
      filter_upwards [hb n] with w hw
      rw [Real.norm_eq_abs,abs_abs,Pi.add_apply]
      rw [Real.norm_eq_abs] at hw
      exact (abs_sub _ _).trans (add_le_add hw le_rfl)
    · filter_upwards [h.limit] with w hw
      simpa using (hw.sub_const (X w)).abs
  simpa using ht

def errorPath (P : Measure Ω) (ℱ : Filtration ℝ m) (Y X : Ω → ℝ) :=
  fun t => P[Y-X | ℱ t]

lemma terminal_grid (hy : Integrable Y P) (hx : Integrable X P) (ℱ : Filtration ℝ m)
    (hT : 0 ≤ T) (hv : 0 < v) :
    v * P.real (crossing (clockGrid T) (errorPath P ℱ Y X) v) ≤
      ∫ w, |Y w - X w| ∂P := by
  have ht := grid_times hT
  have hm : ∀ t ∈ clockGrid T, Measurable[ℱ t] (errorPath P ℱ Y X t) :=
    fun _ _ => stronglyMeasurable_condExp.measurable
  exact (grid_bound (grid_count T) (fun _ h => (ht h).1) hm (hy.sub hx)
    (fun _ _ => EventuallyEq.rfl) hv).trans
      (setIntegral_le_integral (hy.sub hx).abs (ae_of_all _ fun _ => abs_nonneg _))

lemma Approx.uniform (h : Approx N b 0 T F X) (hT : 0 ≤ T) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
      ∀ᵐ w ∂P, ∀ᶠ n in atTop, ∀ r ∈ clockGrid T,
        |prefixValue N (h.H (k n)) r w - P[X | ℱ r] w| ≤ mesh n := by
  choose ε he hd using fun n => Joint.small_real (dime_pos n)
  choose k hk hk' using fun n => ((eventually_ge_atTop n).and
    (h.terminal_L1.eventually (gt_mem_nhds (mul_pos (mesh_pos n) (he n))))).exists
  have hi := (show IsIntegral N b 0 T F X from ⟨h⟩).centered.1
  let E := fun n => crossing (clockGrid T) (errorPath P ℱ (h.Y (k n)) X) (mesh n)
  have hb (n) : P (E n) ≤ dime n := by
    have he' : P.real (E n) ≤ ε n :=
      le_of_mul_le_mul_left ((terminal_grid (h.simple _).centered.1 hi ℱ hT
        (mesh_pos n)).trans (le_of_lt (hk' n))) (mesh_pos n)
    rw [← ofReal_measureReal (μ := P) (s := E n)]
    exact (ENNReal.ofReal_le_ofReal he').trans (hd n)
  have hs : (∑' n, P (E n)) < ∞ :=
    (tsum_le_tsum (g := dime) hb).trans_lt (ENNReal.tsum_geometric_two.trans_lt (by norm_num))
  have hg (n) : ∀ᵐ w ∂P, ∀ r ∈ clockGrid T,
      errorPath P ℱ (h.Y (k n)) X r w = prefixValue N (h.H (k n)) r w - P[X | ℱ r] w := by
    refine (ae_ball_iff (grid_count T)).mpr (fun r hr => ?_)
    obtain ⟨hr₁,hr₂⟩ := grid_times hT hr
    filter_upwards [condExp_sub (h.simple (k n)).centered.1 hi (ℱ r),
      (h.simple (k n)).prefix_conditional hr₁ hr₂] with w hw hw'
    exact hw.trans (by rw [Pi.sub_apply,hw'])
  refine ⟨k,tendsto_atTop_mono hk tendsto_id,?_⟩
  filter_upwards [ae_eventually_notMem (s := E) hs.ne,ae_all_iff.mpr hg] with w hw hw'
  filter_upwards [hw] with n hn r hr
  rw [← hw' n _ hr]
  exact not_lt.mp (fun he => hn ⟨r,hr,(grid_times hT hr).1,he,mem_univ _⟩)

end StableHeat.Poisson
