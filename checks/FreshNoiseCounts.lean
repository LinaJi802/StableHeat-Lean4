import checks.AfterOfferCounts

noncomputable section
namespace StableHeat.Selection.Randomized
open Real Set MeasureTheory Filter Topology Heat SPDE Cloud Mix
open scoped ENNReal NNReal

open Function (uncurry)
variable {a t x y z d L : ℝ} {i j k n : ℕ} {ω : World} {p q : Mark}
  {I : Finset ℕ} {B : Set ℝ} {F : World → ℝ≥0∞}

variable {μ : State} {U : Rule} {C K v b : ℝ} {u : Coins} {H : Bounds}

variable {A : Set Record} {D : Set (World × Coins)} {W : Set World} {V : Set Coins}
  {F₁ : World → Coins → Mark → Prop}

lemma Seen.future_factor (h : Seen U a d μ F₁) (hW : MeasurableSet W) (p : Mark) :
    (∫⁻ ω, chanceOf F₁ (mark a ω p) p *
      flag (future a p.1 (mark a ω p) ∈ W) ∂base a) =
    (∫⁻ ω, chanceOf F₁ (mark a ω p) p ∂base a) * base a W := by
  by_cases he : eligible a U.j p
  · have ht : 0 ≤ p.1 := zero_le_one.trans he.1.1.1
    have hh (ω : World) : future a p.1 (mark a ω p) = future a p.1 ω := by
      rw [future,future,mark,add_N,recent_add,ite_eq_right (lt_irrefl p.1)]
    have hm : Measurable (uncurry (fun _ : ℝ => fun w : World => flag (w ∈ W))) :=
      mflag (measurable_snd hW)
    simp_rw [hh]
    refine (future_weight ht (h.chance_past p)
      (measurable_const (a := (0:ℝ))) hm).trans ?_
    simp_rw [flag_integral (base a) (I := fun ω => ω ∈ W) hW]
    exact lintegral_mul_const' _ _ (measure_ne_top _ _)
  simp only [h.unsupported he, zero_mul, lintegral_zero]

lemma number_fresh (h : Seen U a d μ F₁)
    (hrank : ∀ ω u p, F₁ ω u p → atRank a U.j i ω p) (hW : MeasurableSet W)
    (hV : MeasurableSet V) :
    number a (freshEvent i a W V F₁) =
      number a F₁ * base a W * coins V := by
  have hm := fresh_meas i h hW hV
  have hc : Measurable (uncurry (chanceOf (freshEvent i a W V F₁))) :=
    (mflag (((measurable_fst.fst.prodMk measurable_snd).prodMk
      measurable_fst.snd) hm)).lintegral_prod_right'
  rw [event_number a hm,h.number_eq_counts,counts_eq _ hc,counts_eq _ h.chance_meas,
    ← lintegral_mul_const' _ _ (measure_ne_top _ _),← lintegral_mul_const' _ _ (measure_ne_top _ _)]
  refine lintegral_congr fun p => ?_
  simp_rw [fresh_chance h hrank W hV]
  rw [lintegral_mul_const' _ _ (measure_ne_top _ _),h.future_factor hW]

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.Seen.future_factor
#print axioms StableHeat.Selection.Randomized.number_fresh

