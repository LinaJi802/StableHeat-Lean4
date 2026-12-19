import checks.ClockIntensity

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {ι : Type*} {F : ℝ → ℝ → ℝ} {p : ι → ℝ} {E : Finset ι}

def splitSum (F : ℝ → ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ
  := Nat.rec (motive := fun _ => ℝ → ℝ → ℝ) F
       (fun _ prev s t => prev s ((s+t)/2) + prev ((s+t)/2) t)

lemma split_zero : splitSum F 0 s t = F s t := rfl

lemma split_succ : splitSum F (n+1) s t =
    splitSum F n s ((s+t)/2) + splitSum F n ((s+t)/2) t := rfl

lemma cell_left (hr : r ∈ Ioc s t) (n : ℕ) : (cell n s t r).1 < r := by
  induction n generalizing s t with
  | zero => exact hr.1
  | succ n ih =>
    rw [cell]
    split
    next h => exact ih ⟨hr.1,h⟩
    next h => exact ih ⟨lt_of_not_ge h,hr.2⟩

lemma cell_before (hr : r ∈ Ioc s t) :
    Tendsto (fun n => (cell n s t r).1) atTop (𝓝[<] r) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨(converges hr).1.mono_right nhdsWithin_le_nhds,.of_forall (cell_left hr)⟩

lemma isolate (hE : ∀ i ∈ E, p i ∈ Ioc s t) (hp : Set.InjOn p (↑E : Set ι)) :
    ∀ᶠ n in atTop, Set.InjOn (fun i => cell n s t (p i)) (↑E : Set ι) := by
  suffices he : ∀ᶠ n in atTop, ∀ i ∈ E, ∀ j ∈ E,
      cell n s t (p i) = cell n s t (p j) → i = j by
    exact he.mono fun _ hn _ hi _ hj => hn _ hi _ hj
  refine E.eventually_all.mpr fun i hi => E.eventually_all.mpr fun j hj => ?_
  by_cases h : i = j
  · exact .of_forall fun _ _ => h
  have hne := fun he => h (hp hi hj he)
  have hu := (converges (hE i hi)).1.mono_right nhdsWithin_le_nhds
  have hv := (converges (hE j hj)).1.mono_right nhdsWithin_le_nhds
  filter_upwards [(hu.sub hv).eventually_ne (sub_ne_zero.mpr hne)] with n hn he
  exact (hn (sub_eq_zero.mpr (congrArg Prod.fst he))).elim

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.cell_before
#print axioms StableHeat.Growth.Sampling.Quadratic.isolate

