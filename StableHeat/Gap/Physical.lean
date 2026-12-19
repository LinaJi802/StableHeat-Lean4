import StableHeat.Gap.Second
import StableHeat.Spectral
import StableHeat.Mixing.Gap

/-! Variational spectral gap of the canonical killing potential. -/
noncomputable section
namespace StableHeat.Gap
open Set Filter Topology Real MeasureTheory Shooting Form
variable {a l b c d s t x y z h q r ε k B D C R : ℝ} {f v g w V : ℝ → ℝ}


/-- Difference between the next weak eigenvalue and the ground eigenvalue. -/
def delta (a : ℝ) : ℝ := sInf (spectrum (StableHeat.W a) ∩ Ioi (Lambda a)) - Lambda a

theorem next_eigenvalue (ha : a ∈ Ioo (1:ℝ) 2) :
    IsLeast (spectrum (StableHeat.W a) ∩ Ioi (Lambda a)) (p a) := by
  rw [W_eq ha]
  have h := Lambda_ground ha
  rw [W_eq ha] at h
  exact second (canonical a ha) h.some (canonical_even ha)

theorem delta_eq (ha : a ∈ Ioo (1:ℝ) 2) : delta a = p a - Lambda a := by
  rw [delta,(next_eigenvalue ha).csInf_eq]

theorem delta_bounds (ha : a ∈ Ioo (1:ℝ) 2) : delta a ∈ Ioo (0:ℝ) (1/2) := by
  rw [delta_eq ha]
  have h := Lambda_bounds ha
  unfold γ at h
  exact ⟨sub_pos.mpr h.2,by linarith [h.1]⟩

theorem variational (ha : a ∈ Ioo (1:ℝ) 2) (G : Ground (StableHeat.W a) (Lambda a)) :
    IsLeast (nextValues (StableHeat.W a) G.unit) (p a) ∧
    ∀ f v, H1 f v → p a * normSq f ≤ cost (StableHeat.W a) f v + (p a-Lambda a)*(dot f G.unit)^2 := by
  revert G
  rw [W_eq ha]
  intro G
  exact ⟨next_least _ G (canonical_even ha),fun _ _ => inequality _ G (canonical_even ha)⟩

end StableHeat.Gap
