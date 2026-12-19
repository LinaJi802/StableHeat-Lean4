import checks.LeadingProduct

noncomputable section
namespace StableHeat.Gap
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open Form Shooting Mix
variable {a l h b c d s t T r ε k D C R x y z : ℝ} {f g : ℝ → ℝ}
  {I : Window h l} {μ : SPDE.State} {U : GaussianSpace} {M : Model a}

namespace Separated
variable (E : Separated ε T I)

lemma product_distance {X Y P Q A B m : ℝ} (hx : |X-P| ≤ m) (hy : |Y-Q| ≤ m)
    (hY : Y ∈ Icc 0 A) (hP : |P| ≤ B) :
    |X*Y-P*Q| ≤ m*(A+B) := by
  have hm := (abs_nonneg _).trans hx
  rw [show X*Y-P*Q = (X-P)*Y + (Y-Q)*P by ring,mul_add]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hY.1]
  exact add_le_add (mul_le_mul hx hY.2 hY.1 hm)
    (mul_le_mul hy hP (abs_nonneg _) hm)

theorem pair_error (M : Model a) (hR : 1 ≤ R) (μ : SPDE.State) :
    ∃ C > 0, ∀ {h l ε T : ℝ} {I : Window h l} (E : Separated ε T I)
      {f g j k : ℝ → ℝ} (_J : Local a R 1 h f) (K : Local a R 1 l g)
      (_J' : Local a R 1 h j) (K' : Local a R 1 l k) (x : ℝ),
      |terminal μ a ε T x (fun y => f y+g y)*terminal μ a ε T x (fun y => j y+k y) -
        (leftFactor M ε I.s f * E.rightFactor M μ x K.hg) *
        (leftFactor M ε I.s j * E.rightFactor M μ x K'.hg)| ≤ C * I.scaleError a := by
  obtain ⟨A,hA,ha⟩ := factor_error M hR μ
  obtain ⟨B,hB,hb⟩ := product_bound M μ
  have hm := SPDE.mass_nn μ
  have he := M.edge_pos
  refine ⟨A*(M.edge*SPDE.mass μ+B),by positivity,?_⟩
  intro h l ε T I E f g j k J K J' K' x
  have ht := E.finish.trans (I.tl.trans E.hl)
  exact (product_distance (ha E J K x) (ha E J' K' x)
    (M.terminal_upper E.he ht (J'.hg.add K'.hg) μ x) (hb E J.hg K.hg x)).trans_eq (by ring)

end Separated

end StableHeat.Gap

#print axioms StableHeat.Gap.Separated.product_distance
#print axioms StableHeat.Gap.Separated.pair_error

