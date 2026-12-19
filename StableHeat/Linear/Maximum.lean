import StableHeat.Calculus

/-!
# Parabolic maximum principle on unbounded spatial strips

We use a quadratic spatial penalty. Only the subsolution requires an upper
bound on each strip if the supersolution is nonnegative.
-/
noncomputable section
namespace StableHeat.Heat
open Set Real Filter Topology
variable {s t : ℝ} {u v K₀ : (ℝ → ℝ → ℝ)}

/-- Classical derivatives are required only after the initial time. -/
structure ClassicalHeat (s : ℝ) (u : (ℝ → ℝ → ℝ)) where
  X : (ℝ → ℝ → ℝ)
  XX : (ℝ → ℝ → ℝ)
  T : (ℝ → ℝ → ℝ)
  cont : ContinuousOn (Function.uncurry u) (Ici s ×ˢ univ)
  dx : ∀ r > s, ∀ x, HasDerivAt (u r) (X r x) x
  dxx : ∀ r > s, ∀ x, HasDerivAt (X r) (XX r x) x
  dt : ∀ r > s, ∀ x, HasDerivAt (fun z => u z x) (T r x) r

def UpperOnStrips (s : ℝ) (u : (ℝ → ℝ → ℝ)) : Prop :=
  ∀ t ≥ s, ∃ B, ∀ r ∈ Icc s t, ∀ y, u r y ≤ B

namespace ClassicalHeat

def residual (h : ClassicalHeat s u) (r x : ℝ) := h.T r x - 1/2 * h.XX r x

def sub (h : ClassicalHeat s u) (k : ClassicalHeat s v) :
    ClassicalHeat s (fun t x => u t x - v t x) where
  X t x := h.X t x - k.X t x
  XX t x := h.XX t x - k.XX t x
  T t x := h.T t x - k.T t x
  cont := h.cont.sub k.cont
  dx r hr x := (h.dx r hr x).sub (k.dx r hr x)
  dxx r hr x := (h.dxx r hr x).sub (k.dxx r hr x)
  dt r hr x := (h.dt r hr x).sub (k.dt r hr x)

def penalty (s ε : ℝ) : (ℝ → ℝ → ℝ) := fun t x => ε * (1+2*(t-s)+x^2)

def penaltyHeat (s ε : ℝ) : ClassicalHeat s (penalty s ε) where
  X _ x := ε*(2*x)
  XX _ _ := ε*2
  T _ _ := ε*2
  cont := (show Continuous (Function.uncurry (penalty s ε)) from
    by unfold penalty Function.uncurry; fun_prop).continuousOn
  dx r _ x := by
    apply ((((hasDerivAt_id' x).pow 2).const_add (1+2*(r-s))).const_mul ε).congr_deriv
    norm_num
  dxx _ _ x := by
    simpa only [mul_one] using! (((hasDerivAt_id' x).const_mul 2).const_mul ε)
  dt r _ x := by
    simpa only [mul_one] using!
      (((((hasDerivAt_id' r).sub_const s).const_mul 2).const_add 1).add_const (x^2)).const_mul ε

lemma tail_penalty {s t ε B R y : ℝ} (hε : 0 < ε)
    (ht : s ≤ t) (hBR : B < ε*R^2) (hR : 0 ≤ R) (hy : R ≤ |y|) :
    B < penalty s ε t y := by
  have hh := mul_le_mul_of_nonneg_left ((sq_le_sq₀ hR (abs_nonneg y)).mpr hy) hε.le
  rw [sq_abs] at hh
  have h₂ := mul_nonneg hε.le (show 0 ≤ 1+2*(t-s) by linarith)
  unfold penalty
  linarith only [hBR,h₂,hh]

lemma rect_max {R : ℝ} {f : ℝ → ℝ → ℝ}
    (hc : ContinuousOn (Function.uncurry f) (Icc s t ×ˢ Icc (-R) R))
    (ht : s ≤ t) {x : ℝ} (hx : |x| ≤ R) :
    ∃ r ∈ Icc s t, ∃ y ∈ Icc (-R) R, ∀ z ∈ Icc s t, ∀ w ∈ Icc (-R) R,
      f z w ≤ f r y := by
  have hx' : (t,x) ∈ Icc s t ×ˢ Icc (-R) R := ⟨right_mem_Icc.mpr ht,abs_le.mp hx⟩
  obtain ⟨⟨r,y⟩,⟨hr,hy⟩,hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨_,hx'⟩ hc
  exact ⟨r,hr,y,hy,fun z hz w hw =>
    hmax (show (z,w) ∈ Icc s t ×ˢ Icc (-R) R from ⟨hz,hw⟩)⟩

set_option maxHeartbeats 65000 in
lemma compact_max (h : ClassicalHeat s u) (hb : UpperOnStrips s u)
    (h₀ : ∀ y, u s y ≤ 0) (ht : s ≤ t) (x) {ε : ℝ} (hε : 0 < ε)
    (hg : 0 < u t x - penalty s ε t x) :
    ∃ r ∈ Ioc s t, ∃ y, 0 < u r y ∧
      (∀ v, u r v - penalty s ε r v ≤ u r y - penalty s ε r y) ∧
      (∀ z ∈ Icc s t, u z y - penalty s ε z y ≤ u r y - penalty s ε r y) := by
  let g := fun r y => u r y - penalty s ε r y
  obtain ⟨B,hB⟩ := hb _ ht
  obtain ⟨R,hR,hR'⟩ := ((eventually_ge_atTop |x|).and
    ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0) (α := ℝ)).eventually
      (eventually_gt_atTop (B/ε)))).exists
  have hr0 : 0 ≤ R := (abs_nonneg _).trans hR
  have hBR : B < ε*R^2 := (div_lt_iff₀' hε).mp hR'
  have hc : ContinuousOn (Function.uncurry g) (Icc s t ×ˢ Icc (-R) R) := by
    exact (h.sub (penaltyHeat s ε)).cont.mono (fun z hz => ⟨hz.1.1,trivial⟩)
  obtain ⟨r,hr,y,hy,hmax⟩ := rect_max hc ht hR
  have hgy : 0 < g r y := hg.trans_le (hmax t (right_mem_Icc.mpr ht) x (abs_le.mp hR))
  have hn' : 0 ≤ penalty s ε r y := by
    unfold penalty
    apply mul_nonneg hε.le
    linarith only [hr.1,sq_nonneg y]
  have hp : 0 < u r y := hn'.trans_lt (sub_pos.mp hgy)
  have hs : s < r := hr.1.lt_of_ne (fun e => hp.not_ge (e ▸ h₀ y))
  have hm (v) : g r v ≤ g r y := by
    by_cases hv : v ∈ Icc (-R) R
    · exact hmax r hr v hv
    have hv' : R ≤ |v| := le_of_not_ge fun e => hv (abs_le.mp e)
    exact (sub_nonpos.mpr ((hB r hr v).trans
      (tail_penalty hε hr.1 hBR hr0 hv').le)).trans hgy.le
  exact ⟨r,⟨hs,hr.2⟩,y,hp,hm,fun z hz =>
    hmax z hz y hy⟩

lemma maximum (h : ClassicalHeat s u) (hb : UpperOnStrips s u)
    (h₀ : ∀ y, u s y ≤ 0) (he : ∀ r > s, ∀ y, 0 < u r y → h.residual r y ≤ 0)
    (ht : s ≤ t) (x) : u t x ≤ 0 := by
  by_contra! hx
  let ε := u t x / (2*(1+2*(t-s)+x^2))
  have hn : 0 < 1+2*(t-s)+x^2 := by linarith [sq_nonneg x]
  have hε : 0 < ε := div_pos hx (by positivity)
  let g := fun r y => u r y - penalty s ε r y
  have hg : 0 < g t x := by
    have e : penalty s ε t x = u t x / 2 := by unfold penalty ε; field_simp
    unfold g
    rw [e]
    linarith
  obtain ⟨r,hr,y,hp,hm,hg'⟩ := h.compact_max hb h₀ ht x hε hg
  let k := h.sub (penaltyHeat s ε)
  have hxx : h.XX r y - ε*2 ≤ 0 :=
    (second_deriv_nonpos (f := g r) (v := k.X r) hm (k.dx r hr.1) (k.dxx r hr.1 y)).2
  have hc' : -(h.T r y - ε*2) ≤ 0 := min_deriv_nonpos (f := fun z => -g z y) hr.1 hr.2
    (fun z hz => neg_le_neg (hg' _ hz)) (k.dt r hr.1 y).neg.hasDerivWithinAt
  have hh := he r hr.1 y hp
  unfold residual at hh
  linarith only [hε,hxx,hc',hh]

theorem compare (h : ClassicalHeat s u) (k : ClassicalHeat s v) (hb : UpperOnStrips s u)
    (hv : ∀ r ≥ s, ∀ x, 0 ≤ v r x) (h₀ : ∀ y, u s y ≤ v s y)
    (hn : ∀ r > s, ∀ x, 0 ≤ K₀ r x)
    (hu : ∀ r > s, ∀ x, h.residual r x ≤ -(K₀ r x * u r x))
    (hw : ∀ r > s, ∀ x, -(K₀ r x * v r x) ≤ k.residual r x)
    (ht : s ≤ t) (x) : u t x ≤ v t x := by
  apply sub_nonpos.mp
  apply (h.sub k).maximum ?_ (fun y => sub_nonpos.mpr (h₀ y)) ?_ ht x
  · intro T hT
    obtain ⟨B,hB⟩ := hb T hT
    exact ⟨B,fun r hr y => (sub_le_self _ (hv _ hr.1 y)).trans (hB r hr y)⟩
  · intro r hr y hp
    have a := hu r hr y
    have b := hw r hr y
    simp only [residual,sub] at a b ⊢
    linarith [mul_nonneg (hn r hr y) hp.le]

end ClassicalHeat
end StableHeat.Heat
