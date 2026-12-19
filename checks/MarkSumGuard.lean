import checks.CountEnergy
import checks.CompensatedIsometry
import checks.Shield

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {ρ : Ω × Mark → ℝ≥0∞}
  {G H : Ω × Mark → ℝ} {W W' : Ω → ℝ} {A : Set Ω}
variable {X Y L : Track Ω} {F F' : Edges Ω} {D J J' : Fee Ω} {c d : ℝ}
variable {X₀ Y₀ L₀ : Track Ω} {I K : Fee Ω}

variable {E : Fee Ω} {δ : ℝ} {w₀ : Ω} {p : Mark} {σ τ : Ω → ℝ}


open Joint

def sumGuard (N : Noise a P ℱ) (T : ℝ) (K : Fee Ω) (n : ℕ) :=
  guardCut T (-(n:ℝ)) (fun t w => -collected N K t w)

lemma sumGuard_cut (hT : 0 ≤ T) (hK : MarkReal ℱ K) (n : ℕ) :
    Cutoff ℱ T (sumGuard N T K n) := by
  let _ := N.usual
  exact guard_stop hT _ fun r _ => (collected_adapted N hK r).neg

lemma sumGuard_full (hT : 0 ≤ T) (hK : FiniteTotal N K T w₀) :
    ∀ᶠ n in atTop, sumGuard N T K n w₀ = T := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (collected N K T w₀))] with n hn
  refine guard_full hT fun t ht => neg_le_neg ?_
  exact (hK.increasing ht ⟨hT,le_rfl⟩ ht.2).trans hn

lemma FiniteTotal.smaller (hK : FiniteTotal N K T w₀) (hm : MarkReal ℱ J)
    (hn : ∀ q, 0 ≤ J q) (h : ∀ q, J q ≤ K q) :
    FiniteTotal N J T w₀ := by
  apply FiniteTotal.of_le N hm hn
  refine lt_of_le_of_lt ?_ (lt_top_iff_ne_top.mpr hK.finite)
  exact lintegral_mono fun _ => ENNReal.ofReal_le_ofReal (h _)

lemma FiniteTotal.mono_read (hK : FiniteTotal N K T w₀) (h : ∀ q, J q ≤ K q)
    (ht : t ≤ T) :
    collected N J t w₀ ≤ collected N K t w₀ := by
  exact ENNReal.toReal_mono (hK.sub le_rfl ht) (lintegral_mono fun _ =>
    ENNReal.ofReal_le_ofReal (h _))

lemma FiniteTotal.last_mark (hJ : FiniteTotal N J T w₀) (hs : SimpleMarks (N.N w₀))
    (ht : t ∈ Ioc 0 T) (hn : 0 ≤ B) (hb : ∀ q, J q ≤ B) :
    collected N J t w₀ ≤ oldCollected N J t w₀ + B := by
  by_cases hc : ∀ p : Mark, p.1 = t → N.N w₀ {p} = 0
  · rw [hJ.noPoint ht (hs.empty hc)]
    exact le_add_of_nonneg_right hn
  push Not at hc
  obtain ⟨p,rfl,hp⟩ := hc
  rw [add_comm,←sub_le_iff_le_add,hJ.single hs ht hp]
  exact hb _

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.sumGuard_cut
#print axioms StableHeat.Growth.Sampling.Quadratic.sumGuard_full
#print axioms StableHeat.Growth.Sampling.Quadratic.FiniteTotal.smaller
#print axioms StableHeat.Growth.Sampling.Quadratic.FiniteTotal.mono_read
#print axioms StableHeat.Growth.Sampling.Quadratic.FiniteTotal.last_mark

