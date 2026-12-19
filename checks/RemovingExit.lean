import checks.RayIdentity

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson Growth.Sampling.Quadratic
variable {Ω : Type*} {X Y : SPDE.Path Ω} {r s T : ℝ} {n : ℕ} {w : Ω}
variable [m : MeasurableSpace Ω] {P : Measure Ω}
  {a : ℝ} {μ η : State} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {u v : SPDE.Density Ω}

def stoppedRelation (T : ℝ) (X Y : SPDE.Path Ω) (M L : ℝ → Ω → ℝ) (n : ℕ) (w : Ω) :=
  ∀ t ∈ Icc (0:ℝ) T, let s := min t (capTime X Y T n w); M s w = M 0 w + L s w

theorem remove_exit (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N η Y v)
    {M L : ℝ → Ω → ℝ} (h : ∀ n, ∀ᵐ w ∂P, stoppedRelation T X Y M L n w) :
    ∀ᵐ w ∂P, ∀ t ∈ Icc (0:ℝ) T, M t w = M 0 w + L t w := by
  filter_upwards [ae_all_iff.mpr h,hx.cadlag,hy.cadlag] with w hw h₁ h₂ t ht
  obtain ⟨n,hn⟩ := (cap_eventually h₁ h₂ T).exists
  simpa only [hn,min_eq_left ht.2] using hw n t ht

variable [IsProbabilityMeasure P]

theorem stopped_identity (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N η Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) {ε : ℝ} (he : ε ∈ Ioo (0:ℝ) T)
    (x : ℝ) {Q : SPDE.Path Ω} (hq : Q = X ∨ Q = Y) :
    ∃ L : ℝ → Ω → ℝ, Martingale (fun j : Ico (0:ℝ) T => L j.val) (rayFiltration ℱ T) P ∧
    (∀ᵐ w ∂P, L 0 w = 0) ∧
    (∀ n, ∀ᵐ w ∂P, stoppedRelation (T-ε) X Y (rayM E T x Q) L n w) ∧
    (∀ᵐ w ∂P, ∀ t ∈ Icc (0:ℝ) (T-ε),
      rayM E T x Q t w = rayM E T x Q 0 w + L t w) := by
  have h : ∃ L : ℝ → Ω → ℝ, Martingale (fun j : Ico (0:ℝ) T => L j.val)
      (rayFiltration ℱ T) P ∧
      ∀ᵐ w ∂P, L 0 w = 0 ∧ ∀ t ∈ Ico (0:ℝ) T,
        rayM E T x Q t w = rayM E T x Q 0 w + L t w := by
    rcases hq with rfl|rfl
    · obtain ⟨L,hm,hd⟩ := ray_decomposition hx ha E T x
      exact ⟨L,hm,hd.mono fun _ hw => ⟨hw.1,fun _ ht => (hw.2 _ ht).2⟩⟩
    obtain ⟨L,hm,hd⟩ := ray_decomposition hy ha E T x
    exact ⟨L,hm,hd.mono fun _ hw => ⟨hw.1,fun _ ht => (hw.2 _ ht).2⟩⟩
  obtain ⟨L,hm,hl⟩ := h
  have hs (n) : ∀ᵐ w ∂P, stoppedRelation (T-ε) X Y (rayM E T x Q) L n w := by
    filter_upwards [hl] with w hw t ht
    exact hw.2 _ ⟨le_min ht.1 (cap_range (sub_nonneg.mpr he.2.le) X Y n w).1,
      (min_le_left _ _).trans_lt (ht.2.trans_lt (sub_lt_self _ he.1))⟩
  exact ⟨L,hm,hl.mono fun _ h' => h'.1,hs,remove_exit hx hy hs⟩

end Details

end Manuscript

#print axioms Manuscript.Details.remove_exit
#print axioms Manuscript.Details.stopped_identity

