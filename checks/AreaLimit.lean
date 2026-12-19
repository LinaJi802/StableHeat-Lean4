import checks.CutoffGap

noncomputable section
namespace StableHeat.Cut.Concentration
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w : World}
  {u v : States} {X Y : ℝ → States} {i j n : ℕ} {H : Target}

open Selection Selection.Randomized
open Function (uncurry)
variable {U : Rule} {c : Coins} {p q : Mark} {ω : World} {S : Finset Mark}
  {E : Type*} [MeasurableSpace E] {W : E → World} {g : E → Coins} {P : E → Mark}

open Joint Loeb Poisson

lemma closed_limit {D E : ℕ → ℝ} (R : Run a μ D) (S : Run a μ E)
    (he : ∀ n, ξ < (base a).real (Area.apart a μ (D n) (E n) ξ)) :
    ξ ≤ (Q a).real {w | ξ ≤ |Area.area R.state w - Area.area S.state w|} := by
  let A := fun n => Area.apart a μ (D n) (E n) ξ
  have hm n : MeasurableSet (A n) := Area.mapart ..
  have hh : MeasurePreserving (back a) (Q a) (Joint.dist a) := completion_preserves _
  have hv : ξ ≤ (Joint.dist a).real (ev A) :=
    ge_of_tendsto' (event_real (base a) hm) (fun n => (he n).le)
  rw [← hh.measureReal_preimage (mev hm).nullMeasurableSet] at hv
  refine hv.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
  filter_upwards [Area.track R,Area.track S] with w hx hy hw
  exact ge_of_tendsto (hx.sub hy).abs (show ∀ᶠ n in Loeb.L,
    ξ ≤ |Area.cutoff a μ (D n) ((back a w).get n) - Area.cutoff a μ (E n) ((back a w).get n)|
      from (show ∀ᶠ n in Loeb.L, (back a w).get n ∈ A n from hw).mono fun _ hn =>
        (show ξ < _ from hn).le)

theorem gap_runs (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (hμ : μ ≠ 0) :
    ∃ (D E : ℕ → ℝ) (R : Run a μ D) (S : Run a μ E), ∃ ξ > 0,
      (∀ n, ξ < (base a).real (Area.apart a μ (D n) (E n) ξ)) ∧
      ξ ≤ (Q a).real {w | ξ ≤ |Area.area R.state w - Area.area S.state w|} := by
  obtain ⟨ξ,hξ,D,E,hD,hE,hD',hE',he⟩ := cutoff_gap ha hl hμ
  exact ⟨D,E,Run.build ha μ hD hD',Run.build ha μ hE hE',ξ,hξ,he,closed_limit _ _ he⟩

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.closed_limit
#print axioms StableHeat.Cut.Concentration.gap_runs

