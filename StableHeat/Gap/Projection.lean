import StableHeat.Gap.Dini

/-! Projection on the normalized ground state at an arbitrary interior time. -/
noncomputable section
namespace StableHeat.Gap
open Set Filter Topology Real MeasureTheory Shooting Form
variable {a l b c d s t x y z h q r ε k B D C R : ℝ} {f v g w V : ℝ → ℝ}
open Heat Mix
variable {T L : ℝ} {u U F : SpaceTime}


def size (Q : Frame a) (t : ℝ) := t^(-Lambda a)*√(normSq Q.G.ψ)/Z

lemma size_pos (Q : Frame a) (ht : 0 < t) : 0 < size Q t := by
  have h := Q.G.mass_pos
  have hz := Z_pos
  unfold size
  positivity

def shift (Q : Frame a) (u : SpaceTime) (c : ℝ) (t x : ℝ) := u t x - c*Q.H t x

lemma shift_state (Q : Frame a) (u : SpaceTime) (c : ℝ) (ht : 0 < t) :
    state (shift Q u c) t = minus (state u t) (c * size Q t) Q.G.unit := by
  ext x
  have hz := Z_pos
  have hp := sqrt_pos_of_pos ht
  have hw := weight_pos x
  have hm := sqrt_pos_of_pos Q.G.mass_pos
  simp only [state,shift,minus,renorm,Frame.H,Ground.H,Ground.unit,K_gauss ht,amp_eq _ ht,
    mul_div_cancel_left₀ _ hp.ne',size]
  field_simp

def best (Q : Frame a) (u : SpaceTime) (r : ℝ) := dot (state u r) Q.G.unit / size Q r
def E (Q : Frame a) (u : SpaceTime) (r : ℝ) := residual Q.G.unit (state u r)

lemma best_eq (Q : Frame a) (u : SpaceTime) (hr : 0 < r) :
    state (shift Q u (best Q u r)) r = minus (state u r) (dot (state u r) Q.G.unit) Q.G.unit := by
  rw [shift_state Q u _ hr,best,div_mul_cancel₀ _ (size_pos Q hr).ne']

namespace Family
variable {Q : Frame a} (H : Family Q s T u D)
include H

lemma centered (hr : r ∈ Icc s T) :
    dot (state (shift Q u (best Q u r)) r) Q.G.unit = 0 := by
  rw [best_eq Q u (H.hs.trans_le hr.1)]
  exact (minus_dot (H.mem hr) Q.G.unit_mem.f_mem _).trans (by rw [Q.G.unit_norm,mul_one,state,sub_self])

lemma minimize (hr : r ∈ Icc s T) :
    E Q u r = normSq (state (shift Q u (best Q u r)) r) := by
  rw [best_eq Q u (H.hs.trans_le hr.1)]
  exact residual_eq (H.mem hr) Q.G.unit_mem.f_mem Q.G.unit_norm

lemma below (ht : t ∈ Icc s T) (c : ℝ) : E Q u t ≤ normSq (state (shift Q u c) t) := by
  rw [shift_state Q u c (H.hs.trans_le ht.1)]
  exact residual_min (H.mem ht) Q.G.unit_mem.f_mem Q.G.unit_norm _

lemma upper (hr : r ∈ Ioo s T) : Upper (E Q u) r (-(2*p a/r)*E Q u r) := by
  have he := Ioo_subset_Icc_self hr
  let c := best Q u r
  have hv : Family Q s T (shift Q u c) (D+|c| * Q.A) :=
    H.subtract c (he.1.trans he.2)
  have hh := H.minimize he
  refine ⟨boundStep Q (shift Q u c) r,?_,?_⟩
  · rw [hh]
    exact hv.step_limit hr (H.centered he)
  filter_upwards [nearby hr (H.hs.trans hr.1)] with t ht
  rw [hh]
  exact (div_le_div_of_nonneg_right (sub_le_sub_right (H.below ht.1 c) (normSq (state (shift Q u c) r)))
    (sub_nonneg.mpr ht.2.1.le)).trans (hv.norm_slope hr ⟨ht.2.1,ht.1.2⟩)

lemma E_cont : ContinuousOn (E Q u) (Ioc s T) := by
  intro r hr
  have h := H.state_limit hr (τ := id) (L := 𝓝[Ioc s T] r) nhdsWithin_le_nhds
    (eventually_mem_nhdsWithin.mono (fun _ ht => Ioc_subset_Icc_self ht))
  exact h.project Q.G.unit_mem.f_mem

theorem contraction (hr : r ∈ Ioc s T) :
    T^(2*p a) * E Q u T ≤ r^(2*p a) * E Q u r :=
  decay_of_upper (H.hs.trans hr.1) hr.2
    (H.E_cont.mono fun _ hb => ⟨hr.1.trans_le hb.1,hb.2⟩)
    (fun _ h => H.upper ⟨hr.1.trans_le h.1,h.2⟩)

end Family

end StableHeat.Gap

