import StableHeat.Physical.Marks

/-! Heat tests transported along the characteristics of the two
time variables. The extension to negative parameters keeps the family
globally bounded and continuous. -/
noncomputable section
namespace StableHeat.Physical
open Real Set Filter Topology MeasureTheory SPDE Heat Jump Bands
open SPDE.Dynkin (Flow)
open Jet (Vec)
variable {a t h s : ℝ} {Ω : Type*}

def lag (t h r : ℝ) := max (t-r) 0+h
lemma lag_ge (t h r) : h ≤ lag t h r := le_add_of_nonneg_left (le_max_right _ _)
lemma lag_pos (hh : 0 < h) (t r) : 0 < lag t h r := hh.trans_le (lag_ge t _ r)
lemma lag_eq {r : ℝ} (hr : r ≤ t) (h) : lag t h r = t+h-r := by
  rw [lag,max_eq_left (sub_nonneg.mpr hr)]; ring
@[simp] lemma lag_end (t h) : lag t h t = h := by simp [lag]

def tube (h x : ℝ) : Surface := fun r => heatTest (max r 0+h) x
def side (b : Bool) (h x : ℝ) (i : Bool) : Surface := if i = b then tube h x else Ito.zero
def nil (_ : Bool) := Ito.zero
def branch (b : Bool) (t h x : ℝ) := Ito.turn t (side b h x)
def probe (X Y : Path Ω) (r h x : ℝ) (ω : Ω) : Vec Bool :=
  fun i => if i then heat Y r h x ω else heat X r h x ω

lemma heat_cap (hh : 0 < h) {r : ℝ} (hr : h ≤ r) (x y) :
    |heatTest r x y| ≤ Form.Z/√h := by
  have hp := hh.trans_le hr
  rw [abs_of_pos (heat_pos hp _ _)]
  exact (K_bound hp _).trans (div_le_div_of_nonneg_left Form.Z_pos.le (sqrt_pos.mpr hh)
    (sqrt_le_sqrt hr))

lemma tube_field (hh : 0 < h) (x : ℝ) : Field (tube h x) := by
  have hu r : h ≤ max r 0+h := le_add_of_nonneg_left (le_max_right _ _)
  have hp r := hh.trans_le (hu r)
  refine ⟨?_,?_,?_,Form.Z/√h,div_nonneg Form.Z_pos.le (sqrt_nonneg _),
    fun r y => heat_cap hh (hu r) x y⟩
  · unfold Function.uncurry tube heatTest K; fun_prop
  · intro r
    unfold tube heatTest K
    fun_prop
  · intro y
    unfold tube heatTest K
    have hk : Continuous (fun p : ℝ => max p 0+h) := by fun_prop
    have h₁ : ∀ p : ℝ, √(max p 0+h) ≠ 0 := fun p => (sqrt_pos.mpr (hp p)).ne'
    have h₂ : ∀ p : ℝ, 2*(max p 0+h) ≠ 0 := fun p => (mul_pos (by norm_num) (hp p)).ne'
    exact ((continuous_const (y := Form.Z)).div hk.sqrt h₁).mul
      (((continuous_const (y := -((y-x)^2))).div (hk.const_mul 2) h₂).rexp)

lemma tube_flow (hh : 0 < h) (x : ℝ) : Flow (tube h x) Ito.zero := by
  have hp r : 0 < max r 0+h := add_pos_of_nonneg_of_pos (le_max_right _ _) hh
  refine ⟨tube_field hh x, Ito.zero_field,fun r y => (heat_pos (hp r) _ _).le,?_⟩
  intro r hr y
  have hz : J Ito.zero r y = 0 := by simp [J,back,Ito.zero,Heat.P]
  rw [hz,sub_zero,tube,max_eq_left hr,tube,max_self,zero_add]
  change Heat.K (r+h) (y-x) = Heat.P r (fun z => Heat.K h (z-x)) y
  rw [P_K hr hh]

lemma side_flow (b) (hh : 0 < h) (x i) : Flow (side b h x i) (nil i) := by
  rw [side,nil]; split
  · exact tube_flow hh x
  · exact Ito.zero_flow

lemma ends (X Y : Path Ω) (t h x r ω) :
    Ito.endpoint (branch false t h x) (branch true t h x) X Y r ω =
      probe X Y r (lag t h r) x ω := by
  funext i
  cases i <;> simp [Ito.endpoint,branch,Ito.turn,SPDE.reverse,side,tube,Ito.zero,eval,
    probe,heat,M,lag]
lemma no_drift (u v : Density Ω) (t w) :
    Ito.observe (Ito.turn t nil) (Ito.turn t nil) u v w = 0 := by
  ext i; simp [Ito.observe,Ito.values,Ito.turn,SPDE.reverse,nil,Ito.zero,pair]

lemma obs_total (u v : Density Ω) (t h x w) :
    total (Ito.observe (branch false t h x) (branch true t h x) u v w) =
      A (lag t h w.2) x (u w.2 w.1) (v w.2 w.1) := by
  simp [total,Ito.observe,Ito.values,branch,Ito.turn,SPDE.reverse,side,tube,Ito.zero,pair,A,av,lag]
lemma obs_signed (u v : Density Ω) (t h x w) :
    signed (Ito.observe (branch false t h x) (branch true t h x) u v w) =
      D (lag t h w.2) x (u w.2 w.1) (v w.2 w.1) := by
  simp [signed,Ito.observe,Ito.values,branch,Ito.turn,SPDE.reverse,side,tube,Ito.zero,pair,D,av,lag]
lemma jump_total (u v : Density Ω) (a t h x p) :
    total (Ito.jump a (branch false t h x) (branch true t h x) u v p) =
      plus a (lag t h p.1.2) x (u p.1.2 p.1.1) (v p.1.2 p.1.1) p.2.1 * p.2.2 := by
  simp [total,Ito.jump,Ito.increments,branch,Ito.turn,SPDE.reverse,side,tube,Ito.zero,Dynkin.amp,
    plus,lag,mul_add,add_mul]
lemma jump_signed (u v : Density Ω) (a t h x p) :
    signed (Ito.jump a (branch false t h x) (branch true t h x) u v p) =
      minus a (lag t h p.1.2) x (u p.1.2 p.1.1) (v p.1.2 p.1.1) p.2.1 * p.2.2 := by
  simp [signed,Ito.jump,Ito.increments,branch,Ito.turn,SPDE.reverse,side,tube,Ito.zero,Dynkin.amp,
    minus,lag,mul_sub,sub_mul]

end StableHeat.Physical
