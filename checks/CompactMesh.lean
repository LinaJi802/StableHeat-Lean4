import checks.MeshProbabilities

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open SPDE Counting Joint
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d T s t x y h ε C c : ℝ} {μ : SPDE.State} {u : SPDE.Density Ω} {R : Rain a P ℱ}
  {L D : Set (ℝ × ℝ)} {e z q : ℝ × ℝ} {f g : ℝ × ℝ → ℝ}
  {U : Ω → ℝ × ℝ → ℝ}
variable {i j : ℤ × ℤ} {k b : ℤ} {l n : ℕ} {S : Finset (ℤ × ℤ)}
  {r : ℝ × ℝ} {v : ℝ}
variable {X Y : Joint.Lone T}

variable {modes : ℕ → ℕ}
def compactSet (T C : ℝ) (modes : ℕ → ℕ) : Set (Lone T) :=
  {X | ‖X‖ ≤ C} ∩ ⋂ n : ℕ,
    {X | ‖X - operator T (modes (n+1)) 0 X‖ ≤ step (n+1)}

lemma compactSet_closed (T C modes) : IsClosed (compactSet T C modes) :=
  (isClosed_le continuous_norm continuous_const).inter (isClosed_iInter fun n =>
    isClosed_le (continuous_id'.sub (operator T (modes (n+1)) 0).continuous).norm continuous_const)

lemma packed_image (T C : ℝ) (l : ℕ) :
    ∃ K : Set (Lone T), IsCompact K ∧ ∀ X : Lone T, ‖X‖ ≤ C → operator T l 0 X ∈ K := by
  let E := LinearMap.range (operator T l 0).toLinearMap
  have : FiniteDimensional ℝ E := operator_finite T l 0
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  refine ⟨E.subtypeL '' Metric.closedBall 0 C,
    (isCompact_closedBall _ _).image E.subtypeL.continuous,fun X hx => ?_⟩
  let Z : E := ⟨operator T l 0 X, X, rfl⟩
  refine ⟨Z,?_,rfl⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (blockLinear_bound X l 0).trans hx

lemma compactSet_net (T C modes n) :
    ∃ F : Set (Lone T), F.Finite ∧ compactSet T C modes ⊆
      ⋃ y ∈ F, Metric.ball y (2*step (n+1)) := by
  obtain ⟨K,hK,h⟩ := packed_image T C (modes (n+1))
  obtain ⟨F,hF,hf⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded _ (step_pos (n+1))
  refine ⟨F,hF,fun X hx => ?_⟩
  obtain ⟨y,hy,he⟩ := mem_iUnion₂.mp (hf (h X hx.1))
  refine mem_iUnion₂.mpr ⟨y,hy,?_⟩
  have hd : dist X (operator T (modes (n+1)) 0 X) ≤ step (n+1) := by
    rw [dist_eq_norm]
    exact mem_iInter.mp hx.2 n
  rw [Metric.mem_ball,two_mul]
  exact (dist_triangle _ _ _).trans_lt (add_lt_add_of_le_of_lt hd (Metric.mem_ball.mp he))

theorem compactSet_compact (T C modes) : IsCompact (compactSet T C modes) := by
  refine isCompact_iff_totallyBounded_isComplete.mpr ⟨?_,(compactSet_closed _ _ _).isComplete⟩
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨n,hn⟩ := ((tendsto_add_atTop_nat 1).eventually
    (step_limit.eventually (gt_mem_nhds (half_pos hε)))).exists
  obtain ⟨F,hF,hf⟩ := compactSet_net T C modes n
  refine ⟨F,hF,fun x hx => ?_⟩
  obtain ⟨y,hy,he⟩ := mem_iUnion₂.mp (hf hx)
  exact mem_iUnion₂.mpr ⟨y,hy,Metric.ball_subset_ball (by linarith) he⟩

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.compactSet_closed
#print axioms Manuscript.Mesh.packed_image
#print axioms Manuscript.Mesh.compactSet_net
#print axioms Manuscript.Mesh.compactSet_compact

