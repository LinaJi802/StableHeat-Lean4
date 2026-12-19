import StableHeat.Statement.Heat
import StableHeat.Spectral

/-!
# The time-one limit and the variational formula (lambda)

This version does not choose a particular construction of the nonlinear
evolution, the limiting profile or an eigenfunction. The two integrations
in the weak derivative are with respect to Lebesgue measure.
-/
noncomputable section
namespace StableHeat.Statement
open Set Real MeasureTheory ProbabilityTheory Filter Topology
open scoped ContDiff
variable {a : ℝ} {f : ℝ → ℝ}

/-- Time-one profile obtained by letting the initial point mass increase. -/
def IsProfile (a : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ V : ℝ → ℝ → ℝ → ℝ, (∀ L > 0, PointSource a L (V L)) ∧
    ∀ x : ℝ, Tendsto (fun L => V L 1 x) atTop (𝓝 (f x))

def Energies (a : ℝ) : Set ℝ :=
  {r | ∃ f g v : ℝ → ℝ, IsProfile a f ∧
    MemLp g 2 (gaussianReal 0 1) ∧ MemLp v 2 (gaussianReal 0 1) ∧
    (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, deriv φ x * g x) = -(∫ x, φ x * v x)) ∧
    (∫ x, g x ^ 2 ∂gaussianReal 0 1) = 1 ∧
    (∫ x, 1/2 * |v x| ^ 2 + a * f x ^ (a-1) * g x ^ 2 ∂gaussianReal 0 1) = r}

def eigenvalue (a : ℝ) := sInf (Energies a)

theorem isProfile_iff (ha : a ∈ Ioo (1:ℝ) 2) : IsProfile a f ↔ f = F a := by
  have hd := (spectral.1 a ha).from_dirac
  constructor
  · rintro ⟨V,hV,hf⟩
    ext x
    apply tendsto_nhds_unique (hf x)
    apply (hd x).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
    exact congrFun ((pointSource_exists ha hL.le).unique (hV L hL) ha hL.le one_pos) x
  · rintro rfl
    exact ⟨fun L => Heat.measureV a (ENNReal.ofReal L • Measure.dirac (0:ℝ)),
      fun _ h => pointSource_exists ha h.le,hd⟩

theorem profile_unique (ha : a ∈ Ioo (1:ℝ) 2) : ∃! f, IsProfile a f :=
  ⟨F a,(isProfile_iff ha).mpr rfl,fun _ h => (isProfile_iff ha).mp h⟩

theorem finite_energy (ha : a ∈ Ioo (1:ℝ) 2) (hf : IsProfile a f)
    {g v} (hg : MemLp g 2 (gaussianReal 0 1)) (hv : MemLp v 2 (gaussianReal 0 1)) :
    Integrable (fun x => 1/2 * |v x| ^ 2 + a * f x ^ (a-1) * g x ^ 2)
      (gaussianReal 0 1) := by
  have hb : Form.Bounded (W a) := by
    rw [W_eq ha]
    exact Form.profile_bounded _ (Shooting.canonical_even ha)
  rw [(isProfile_iff ha).mp hf]
  simp only [sq_abs]
  exact Form.integrable_cost hb hg hv

theorem energies_eq (ha : a ∈ Ioo (1:ℝ) 2) : Energies a = Form.values (W a) := by
  ext r
  simp only [Energies,Form.values,mem_ofPred_eq,sq_abs]
  constructor
  · rintro ⟨f,g,v,hf,hg,hv,hd,hn,h⟩
    rw [(isProfile_iff ha).mp hf] at h
    exact ⟨g,v,⟨hg,hv,hd⟩,hn,h⟩
  · rintro ⟨g,v,h,hn,he⟩
    exact ⟨F a,g,v,(isProfile_iff ha).mpr rfl,h.f_mem,h.v_mem,h.weak,hn,he⟩

theorem eigenvalue_eq (ha : a ∈ Ioo (1:ℝ) 2) : eigenvalue a = Lambda a := by
  rw [eigenvalue,energies_eq ha]
  rfl

/-- In particular, the infimum is finite, nonempty and attained. -/
theorem attainment (ha : a ∈ Ioo (1:ℝ) 2) : IsLeast (Energies a) (eigenvalue a) := by
  rw [eigenvalue_eq ha,energies_eq ha]
  exact (ground_simple ha).1

end StableHeat.Statement
