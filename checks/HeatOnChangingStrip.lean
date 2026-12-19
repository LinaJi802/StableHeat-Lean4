import checks.VaryingPath
import StableHeat.Stability.Density

noncomputable section
namespace StableHeat.Joint
open Real Set MeasureTheory Filter Topology
open SPDE hiding delta delta_nn
open Heat Cloud Loeb Function
open scoped ENNReal NNReal
variable {a s t r T x : ℝ} {μ ν : State} {D : ℕ → ℝ} {U V : ℕ → State}

lemma mass_of_heat (ht : 0 < t) (μ : State) :
    (∫ x, M t x μ) = mass μ := (Physical.state_slice ht μ).2

lemma heat_l1 (h : Tendsto U atTop (𝓝 μ)) (ht : 0 < t) :
    Tendsto (fun n => delta volume (fun x => M t x (U n)) (fun x => M t x μ))
      atTop (𝓝 0) := by
  refine scheffe (fun n => (Physical.state_slice ht (U n)).1.int)
    (Physical.state_slice ht μ).1.int (fun _ _ => M_nn ht _ _) (fun _ => M_nn ht _ _)
    (fun x => ((M_cont ht x).tendsto _).comp h) ?_
  simp_rw [mass_of_heat ht _]
  exact (mass_cont.tendsto _).comp h

theorem initial_l1 (h : Tendsto U atTop (𝓝 μ)) (T : ℝ) :
    Tendsto (fun n => delta (strip T) (block 0 univ (U n)) (block 0 univ μ)) atTop (𝓝 0) := by
  let F := fun n t => delta volume (fun x => block 0 univ (U n) (t,x))
    (fun x => block 0 univ μ (t,x))
  have hi n := ((block_int T 0 MeasurableSet.univ (U n)).sub
    (block_int T 0 MeasurableSet.univ μ)).abs
  have he n : delta (strip T) (block 0 univ (U n)) (block 0 univ μ) =
      ∫ t, F n t ∂spanTime T := integral_prod _ (hi n)
  simp_rw [he]
  obtain ⟨B,hB⟩ := ((mass_cont.tendsto _).comp h).bddAbove_range
  conv_rhs => rw [← integral_zero (μ := spanTime T) (G := ℝ)]
  refine tendsto_integral_of_dominated_convergence (fun _ => B+mass μ)
    (fun n => (hi n).integral_prod_left.aestronglyMeasurable)
    (integrable_const _) (fun n => ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hh : t ∈ (univ : Set ℝ) ∩ Ioi 0 := ⟨mem_univ _,ht.1⟩
    dsimp only [F]
    rw [norm_eq_abs,abs_of_nonneg (delta_nn ..)]
    simp only [delta,block,ite_eq_left hh,sub_zero]
    have h1 := (Physical.state_slice ht.1 (U n)).1.int
    have h2 := (Physical.state_slice ht.1 μ).1.int
    refine (integral_mono (h1.sub h2).abs (h1.add h2) fun y => ?_).trans ?_
    · simpa only [Pi.sub_apply,Pi.add_apply,abs_of_nonneg (M_nn ht.1 y μ),
        abs_of_nonneg (M_nn ht.1 y (U n))] using abs_sub (M t y (U n)) (M t y μ)
    rw [integral_add' h1 h2,mass_of_heat ht.1 _,mass_of_heat ht.1 _]
    exact add_le_add_left (hB (mem_range_self n)) _
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hh : t ∈ (univ : Set ℝ) ∩ Ioi 0 := ⟨mem_univ _,ht.1⟩
  simpa only [F,block,ite_eq_left hh,sub_zero] using heat_l1 h ht.1

end StableHeat.Joint

#print axioms StableHeat.Joint.heat_l1
#print axioms StableHeat.Joint.initial_l1

