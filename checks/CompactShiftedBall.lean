import checks.RellichEstimate

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Sobolev
open StableHeat StableHeat.Form StableHeat.SPDE
open scoped ContDiff InnerProductSpace
variable {f g h k u v w φ : ℝ → ℝ}
variable {V : ℝ → ℝ} {x y : Space} {p q : graph} {s t C : ℝ}

def formBall (hV : Form.Bounded V) : Set Space :=
  {x | ∃ p : graph, shifted hV p p ≤ 1 ∧ value p = x}

theorem compact_formBall (hV : Form.Bounded V) (hn : ∀ t, 0 ≤ V t) :
    IsCompact (formBall hV) := by
  rw [isCompact_iff_isSeqCompact]
  intro x hx
  unfold formBall at hx
  simp only [mem_ofPred_eq] at hx
  choose z hz hzx using hx
  obtain ⟨p,hp,k,hk,hw⟩ := ball_subsequence hV hn hz
  refine ⟨value p,⟨p,hp,rfl⟩,k,hk,?_⟩
  have hu := compact_limit hw
    (fun n => shifted_bound hV hn (hz (k n))) (shifted_bound hV hn hp)
  exact hu.congr (fun n => hzx (k n))

def oscillatorBall (V : ℝ → ℝ) : Set Flat :=
  {x | ∃ f v, ⇑x =ᵐ[volume] f ∧ Oscillator f v ∧
    (∫ t, oscillatorForm V f v f v t) + ‖x‖ ^ 2 ≤ 1}

theorem ball_equivalence (hV : Form.Bounded V) :
    oscillatorBall V = U '' (formBall hV) := by
  ext z
  obtain ⟨x,rfl⟩ := U.surjective z
  have em : U x ∈ U '' formBall hV ↔ x ∈ formBall hV := by
    constructor
    · rintro ⟨y,hy,ey⟩
      exact (U.injective ey) ▸ hy
    exact fun hx => ⟨x,hx,rfl⟩
  rw [em]
  constructor
  · rintro ⟨f,v,hx,hf,he⟩
    have h := ungauge_domain hf
    obtain ⟨p,hp,hv⟩ := value_slope h
    have hz : value p = x := Lp.ext (hp.trans (coordinates_ae hx).symm)
    have hc := (change_form hV h h).2
    rw [lifted_inverse,gauge_ungauge] at hc
    refine ⟨p,?_,hz⟩
    rw [shifted_eq,real_inner_self_eq_norm_sq,cross_ae hV hp hv hp hv,hz,← hc,← U.norm_map x]
    exact he
  rintro ⟨p,he,rfl⟩
  refine ⟨_,_,U_ae _,gauge_domain (form_domain p),?_⟩
  rw [(change_form hV (form_domain p) (form_domain p)).2,
    ← cross_ae hV (p := p) .rfl .rfl (q := p) .rfl .rfl,U.norm_map,← real_inner_self_eq_norm_sq]
  exact he

theorem compact_oscillatorBall (hV : Form.Bounded V) (hn : ∀ t, 0 ≤ V t) :
    IsCompact (oscillatorBall V) := by
  rw [ball_equivalence hV]
  exact (compact_formBall hV hn).image U.continuous

theorem K_compact {a : ℝ} (ha : a ∈ Ioo (1:ℝ) 2) :
    IsCompact (oscillatorBall (StableHeat.W a)) :=
  compact_oscillatorBall (potential_bound ha) (fun t => (potential_pos ha t).le)

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.formBall
#print axioms Manuscript.Sobolev.compact_formBall
#print axioms Manuscript.Sobolev.oscillatorBall
#print axioms Manuscript.Sobolev.ball_equivalence
#print axioms Manuscript.Sobolev.compact_oscillatorBall
#print axioms Manuscript.Sobolev.K_compact

