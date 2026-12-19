import StableHeat.Form.Equality

/-!
# Identification with the Gaussian variational problem

All admissible pairs in the lower bound use Lebesgue weak derivatives.
The infimum is attained and its minimizing space has dimension one.
-/
noncomputable section
namespace StableHeat
open MeasureTheory Real Set Filter Topology

namespace Form
variable {V f v : ℝ → ℝ}

theorem norm_scale (f : ℝ → ℝ) (c : ℝ) :
    normSq (fun x => c*f x) = c^2 * normSq f := by
  simp only [normSq,mul_pow,integral_const_mul]

theorem cost_scale (V f v : ℝ → ℝ) (c : ℝ) :
    cost V (fun x => c*f x) (fun x => c*v x) = c^2 * cost V f v := by
  have e (x) : integrand V (fun y => c*f y) (fun y => c*v y) x = c^2 * integrand V f v x := by
    unfold integrand
    ring
  simp_rw [cost,e,integral_const_mul]

end Form
open Form
namespace Shooting.Ground
variable {V f v : ℝ → ℝ} {l : ℝ} (G : Ground V l)

theorem inequality (hV : Bounded V) (he : Function.Even V) (hf : H1 f v) :
    l * normSq f ≤ cost V f v ∧
    (cost V f v = l * normSq f → ∃ c : ℝ, f =ᵐ[m] (fun x => c*G.ψ x)) := by
  obtain ⟨g,hg,hd,heq⟩ := representative (local_of_mem hf.f_mem)
    (local_of_mem hf.v_mem) hf.weak
  have hae : excess V l f v =ᵐ[volume] excess V l g v := by
    filter_upwards [heq] with x hx
    simp only [excess,integrand,hx]
  have hi := (excess_int hV l hf.f_mem hf.v_mem).congr hae
  have hr := excess_eq hV l hf.f_mem hf.v_mem
  rw [integral_congr_ae hae] at hr
  constructor
  · apply sub_nonneg.mp
    rw [← hr]
    exact mul_nonneg Z_pos.le (G.lower_bound hV he hg hd hi)
  intro h
  rw [h,sub_self] at hr
  have hz := (mul_eq_zero.mp hr).resolve_left Z_pos.ne'
  have ha := G.equality_ae hV he hg hd hi hz
  have hprop := G.proportional hg (by
    filter_upwards [hd,ha] with x hx hy
    exact hy ▸ hx)
  refine ⟨g 0,Filter.Eventually.filter_mono
    (ProbabilityTheory.gaussianReal_absolutelyContinuous 0 (one_ne_zero : (1:NNReal) ≠ 0)).ae_le ?_⟩
  filter_upwards [heq] with x hx
  exact hx.trans (hprop x)

def unit (x : ℝ) := (√(normSq G.ψ))⁻¹ * G.ψ x
def dunit (x : ℝ) := (√(normSq G.ψ))⁻¹ * G.D x

lemma unit_pos (x) : 0 < G.unit x := mul_pos (inv_pos.mpr (sqrt_pos_of_pos G.mass_pos)) (G.ψ_pos _)
lemma unit_mem : H1 G.unit G.dunit := by
  let c := (√(normSq G.ψ))⁻¹
  have hd (x) : HasDerivAt G.unit (G.dunit x) x := (G.dψ x).const_mul c
  exact ⟨G.sobolev.f_mem.const_mul c,G.sobolev.v_mem.const_mul c,
    weak_of_ac (ac_C1 hd (continuous_const.mul G.D_cont)) (.of_forall hd)⟩

lemma unit_norm : normSq G.unit = 1 := by
  unfold unit
  rw [norm_scale,inv_pow,sq_sqrt G.mass_pos.le,inv_mul_cancel₀ G.mass_pos.ne']

lemma unit_cost (hV : Bounded V) (he : Function.Even V) : cost V G.unit G.dunit = l := by
  have e := excess_eq hV l G.sobolev.f_mem G.sobolev.v_mem
  rw [G.extremal hV he,mul_zero,eq_comm,sub_eq_zero] at e
  unfold unit dunit
  rw [cost_scale,e,inv_pow,sq_sqrt G.mass_pos.le]
  field_simp [G.mass_pos.ne']

lemma unit_classical (he : Function.Even V) (x : ℝ) :
    HasDerivAt G.unit (G.dunit x) x ∧
    HasDerivAt G.dunit (x*G.dunit x + 2*(V x-l)*G.unit x) x := by
  let c := (√(normSq G.ψ))⁻¹
  refine ⟨(G.dψ x).const_mul c,((G.dD he x).const_mul c).congr_deriv ?_⟩
  unfold unit dunit c
  ring

include G in
theorem least (hV : Bounded V) (he : Function.Even V) : IsLeast (values V) l := by
  refine ⟨⟨G.unit,G.dunit,G.unit_mem,G.unit_norm,G.unit_cost hV he⟩,?_⟩
  rintro r ⟨f,v,hf,h1,rfl⟩
  simpa only [h1,mul_one] using (G.inequality hV he hf).1

include G in
theorem identify (hV : Bounded V) (he : Function.Even V) : rayleigh V = l :=
  (G.least hV he).csInf_eq

theorem simple (hV : Bounded V) (he : Function.Even V) (hf : H1 f v)
    (h1 : normSq f = 1) (h : cost V f v = rayleigh V) :
    ∃ c : ℝ, f =ᵐ[m] (fun x => c * G.unit x) := by
  rw [G.identify hV he] at h
  obtain ⟨c,hc⟩ := (G.inequality hV he hf).2 (by rwa [h1,mul_one])
  refine ⟨c * √(normSq G.ψ),?_⟩
  filter_upwards [hc] with x hx
  rw [hx,unit,← mul_assoc, mul_assoc c,mul_inv_cancel₀ (sqrt_pos_of_pos G.mass_pos).ne',mul_one]

end Shooting.Ground

lemma Profile.W_even {a : ℝ} (P : Profile a) (he : Function.Even P.F) : Function.Even P.W :=
  fun x => by rw [Profile.W,Profile.w,he x]; rfl

/-- The infimum for the canonical stationary potential, with exactly the test
space of (eq:lambda). -/
def Λ (a : ℝ) : ℝ := rayleigh (Shooting.potential a)
open Shooting

theorem Λ_eq {a : ℝ} (ha : a ∈ Ioo (1:ℝ) 2) : Λ a = level a := by
  rw [Λ,potential_eq ha]
  exact (eigen ha).identify (profile_bounded _ (canonical_even ha))
    ((canonical a ha).W_even (canonical_even ha))

theorem Λ_continuous : ContinuousOn Λ (Ioo (1:ℝ) 2) :=
  level_continuous.congr (fun _ h => Λ_eq h)

theorem Λ_strict : StrictAntiOn Λ (Ioo (1:ℝ) 2) := by
  intro a ha b hb hab
  rw [Λ_eq ha,Λ_eq hb]
  exact level_strict ha hb hab

theorem Λ_mode {a : ℝ} (ha : a ∈ Ioo (1:ℝ) 2) :
    Nonempty (Mode (canonical a ha).W (Λ a)) := by
  rw [Λ_eq ha]
  exact ⟨(eigen ha).toMode⟩

end StableHeat
