import checks.MarkedPause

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
variable {D : ℝ → World → ℝ} {f g : ℝ → ℝ} {L : ℝ} {A : Set World}
  {τ σ : World → WithTop ℝ} {l : ℕ}

open Selection Selection.Randomized
open Function (uncurry)
variable {U : Rule} {c : Coins} {p q : Mark} {ω : World} {S : Finset Mark}
  {Λ : Type*} [MeasurableSpace Λ] {W : Λ → World} {g₁ : Λ → Coins} {P Q : Λ → Mark}

lemma charge_short (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hu : Ordered u) (hv : Ordered v) (hj : 1 ≤ j) (hs : s < H.pause i)
    (hr : grid i ≤ |x-y|) :
    3*H.level i * ((base a).real (requisite H a d x y s j i u v) * H.z) ≤
      8 * ∫ w, shortValue H a d x y i u v w ∂base a := by
  have hi := H.duration i
  have hh : H.pause i ≤ horizon j := by linarith only [hi.2,horizon_long hj]
  have he := charge_at_pause (E := requisite H a d x y s j i u v)
    ha hd hu hv (H.hl _ (grid_pos i) x) (H.hl _ (grid_pos i) y)
    (disjoint_lens (grid_pos i) hr) hi.1.le hh (H.level_pos i).le H.hz.le
    MeasurableSet.univ (ae_of_all _ fun w hw => by
      rw [requisite,ite_eq_right (not_le.mpr hs)] at hw
      exact hw)
  rw [univ_inter,setIntegral_univ] at he
  exact he

lemma charge_long (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hu : Ordered u) (hv : Ordered v) (hs : H.pause i ≤ s) (x y j) :
    H.level i * ((base a).real (requisite H a d x y s j i u v) * H.z) ≤
      net u * net v := by
  rw [requisite,ite_eq_left hs]
  by_cases he : H.level i ≤ net u
  · refine mul_le_mul he ?_ (mul_nonneg measureReal_nonneg H.hz.le) hu.nn
    exact terminal_net ha hd hv (horizon_mem j).1 H.hz.le (fun _ hw => hw.2)
  have he' : {_w : World | H.level i ≤ net u} = ∅ :=
    eq_empty_of_forall_notMem fun _ hw => he hw
  rw [he',empty_inter,measureReal_empty,zero_mul,mul_zero]
  exact mul_nonneg hu.nn hv.nn

theorem charge_requisite (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hu : Ordered u) (hv : Ordered v) (hj : 1 ≤ j) (hs : 0 ≤ s)
    (hr : grid i ≤ Selection.distance s (y-x)) (H : Target) :
    H.level i * ((base a).real (requisite H a d x y s j i u v) * H.floor) ≤
      4 * exp 1 * (net u * net v) := by
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (floor_le H)
    measureReal_nonneg) (H.level_pos i).le).trans ?_
  have hn := mul_nonneg hu.nn hv.nn
  rcases le_or_gt (H.pause i) s with hc|hc
  · exact (charge_long ha hd hu hv hc x y j).trans
      (le_mul_of_one_le_left hn (by linarith only [Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1)]))
  have ht := close_means_apart hr hs hc
  have hh := charge_short ha hd hu hv hj hc ht
  have hh' := (short_budget ha hd hu hv H ht).le
  linarith only [hh,hh',mul_nonneg (exp_pos 1).le hn]

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.charge_short
#print axioms StableHeat.Cut.Concentration.charge_long
#print axioms StableHeat.Cut.Concentration.charge_requisite

