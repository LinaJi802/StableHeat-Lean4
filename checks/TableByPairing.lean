import checks.PolynomialTailSign
import checks.ShootingTable

noncomputable section
namespace Manuscript.Enclosure
open Real Set Filter Topology MeasureTheory Function StableHeat StableHeat.Form
open scoped ENNReal NNReal
variable {a b c x t l : ℝ} {f g u v V W : ℝ → ℝ}

open StableHeat.Cert StableHeat.Shooting

def shoot {y : ℝ → Vec} (hy : ShootingEquation a b y) : Shot a b where
  w t := y t 0
  u t := y t 1
  g t := y t 2
  v t := y t 3
  init_w := by rw [hy.1]; rfl
  init_u := by rw [hy.1]; rfl
  init_g := by rw [hy.1]; rfl
  init_v := by rw [hy.1]; rfl
  dw t ht := (hy.2 t ht).1.hasDerivWithinAt
  du t ht := (hy.2 t ht).2.1.hasDerivWithinAt
  ode := ⟨fun t ht => (hy.2 t ht).2.2.1.hasDerivWithinAt,
    fun t ht => (hy.2 t ht).2.2.2.hasDerivWithinAt⟩

lemma eigen_profile (ha : a ∈ Ioo (1:ℝ) 2) :
    Nonempty (Ground (canonical a ha).W (Lambda a)) := by
  rw [← W_eq ha]
  exact Lambda_ground ha

/-- From the two checked Taylor traces through the two variational
tests, with the true and the trial potentials compared by variation of constants. -/
theorem signs_by_pairing :
    1 < Lambda 1.91668358684080516 ∧ Lambda 1.91668358684080517 < 1 := by
  obtain ⟨⟨y,hy,_,hl,_,_,hg,hv⟩,⟨z,hz,_,hr,hg',_⟩⟩ := table_and_interiors
  have ha : (1.91668358684080516:ℝ) ∈ Ioo (1:ℝ) 2 := by constructor <;> norm_num
  have hb : (1.91668358684080517:ℝ) ∈ Ioo (1:ℝ) 2 := by constructor <;> norm_num
  obtain ⟨G⟩ := eigen_profile ha
  obtain ⟨H⟩ := eigen_profile hb
  refine ⟨left_sign (shoot hy) _ G (canonical_even ha) (by norm_num) ?_,
    right_sign (shoot hz) _ H (canonical_even hb) (by norm_num) (by norm_num) ?_⟩
  · exact ⟨hl.2.trans_lt (by norm_num),fun t ht => lt_trans (by norm_num) (hg t ht),hv⟩
  · exact ⟨lt_of_lt_of_le (by norm_num) hr.1,hg'.2.trans_lt (by norm_num)⟩

end Manuscript.Enclosure

#print axioms Manuscript.Enclosure.shoot
#print axioms Manuscript.Enclosure.eigen_profile
#print axioms Manuscript.Enclosure.signs_by_pairing
