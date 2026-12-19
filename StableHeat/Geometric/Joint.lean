import StableHeat.Geometric.Limit

/-! The four coordinates for the two equations driven by the same noise.
Only one jump variable is used at each space-time point. -/
noncomputable section
namespace StableHeat.Geometric
open Set Real Filter Topology MeasureTheory Heat SPDE
open SPDE.Dynkin (Flow)
open Jet (Vec)
variable {a T δ : ℝ} {f g d e : Surface} {Ω : Type*}

def leg (b : Bool) (f g : Surface) (i : Slots) : Surface :=
  if i.1 = b then (if i.2 then g else f) else Ito.zero

def drift₁ (a : ℝ) (f : Surface) : Surface := fun r => raise a (f r)
def drift₂ (a : ℝ) (f g : Surface) : Surface := fun r => linear a (f r) (g r)
structure Inputs (a : ℝ) (f g : Surface) : Prop where
  fst : Flow f (drift₁ a f)
  snd : Flow g (drift₂ a f g)

def coords (φ ψ b c : ℝ → ℝ) : Vec Slots := fun i =>
  pair (if i.1 then c else b) (if i.2 then ψ else φ)
def spike (a : ℝ) (φ ψ b c : ℝ → ℝ) (z : ℝ × ℝ) : Vec Slots := fun i =>
  hit a (if i.2 then ψ else φ) (if i.1 then c else b) z
def toll (a : ℝ) (φ ψ b c : ℝ → ℝ) (z : ℝ × ℝ) :=
  defect (coords φ ψ b c) (spike a φ ψ b c z)

lemma toll_nn (a φ ψ b c z) : 0 ≤ toll a φ ψ b c z := defect_nn _ _

lemma leg_flow (b : Bool) (h : Inputs a f g) (i) :
    Flow (leg b f g i) (leg b (drift₁ a f) (drift₂ a f g) i) := by
  simp only [leg]
  split_ifs
  · exact h.snd
  · exact h.fst
  · exact Ito.zero_flow

def turned (T : ℝ) (b : Bool) (f g : Surface) := Ito.turn T (leg b f g)

lemma obs (T f g) (u v : Density Ω) (w) :
    Ito.observe (turned T false f g) (turned T true f g) u v w =
      coords (f (T-w.2)) (g (T-w.2)) (u w.2 w.1) (v w.2 w.1) := by
  funext ⟨i,k⟩
  cases i <;> cases k <;> simp [Ito.observe,Ito.values,turned,Ito.turn,SPDE.reverse,leg,
    coords,Ito.zero,pair]

lemma impact (a T f g) (u v : Density Ω) (p) :
    Ito.jump a (turned T false f g) (turned T true f g) u v p =
      spike a (f (T-p.1.2)) (g (T-p.1.2)) (u p.1.2 p.1.1) (v p.1.2 p.1.1) p.2 := by
  funext ⟨i,k⟩
  cases i <;> cases k <;> simp [Ito.jump,Ito.increments,turned,Ito.turn,SPDE.reverse,leg,
    spike,Ito.zero,Dynkin.amp,hit]

lemma initial_value (hd : 0 < δ) (h : Inputs a f g) {X Y : Path Ω} {ω : Ω} {μ : State}
    (hx : X 0 ω = μ) (hy : Y 0 ω = μ) (T) :
    (geom (ztest δ false) (ztest δ true)).val
      (Ito.endpoint (turned T false f g) (turned T true f g) X Y 0 ω) ≤ δ + eval μ (g T) := by
  have hh := eval_nn μ (h.snd.nn T)
  simp [geom_val,ztest,test_val,Ito.endpoint,turned,Ito.turn,SPDE.reverse,leg,Ito.zero,hx,hy,
    eval]
  rw [Real.mul_self_sqrt (hd.le.trans (mval_pos hd _ (show 0 ≤ ∫ y, g T y ∂(μ : Measure ℝ) from hh)))]
  exact mval_le hd (eval_nn μ (h.fst.nn T)) hh

lemma local_super (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < δ) (h : Inputs a f g)
    (r : ℝ) {b c : ℝ → ℝ} (hb : Slice b) (hc : Slice c) (i : Bool) (x) :
    Super (spatial a) (ztest δ i) x (coords (drift₁ a f r) (drift₂ a f g r) b c)
      (spike a (f r) (g r) b c) :=
  quotient_super ha hd (b := if i then c else b) (by split <;> assumption)
    (φ := f r) (ψ := g r) ⟨h.fst.base.bb _,h.fst.nn _⟩ ⟨h.snd.base.bb _,h.snd.nn _⟩
    rfl rfl (fun _ => rfl) (fun _ => rfl)
end StableHeat.Geometric
