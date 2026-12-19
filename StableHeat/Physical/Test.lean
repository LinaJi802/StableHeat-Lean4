import StableHeat.High.Source
import StableHeat.Low.Limit

/-! A smooth two-coordinate functional. The regularized value
and its first variation lie in the algebra of exponential tests after
replacing each input by a bounded exponential difference. -/
noncomputable section
namespace StableHeat.Physical
open Real Set Filter Topology MeasureTheory SPDE Jump Jet
variable (q : Tune) {ι : Type*} {F G : Test ι} {ε : ℝ}

def width (G : Test ι) : Test ι :=
  ⟨fun x => q.σ (G.val x),fun x j => q.slope (G.val x)*G.dir x j⟩

def convex (F G : Test ι) : Test ι :=
  ⟨fun x => q.φ (F.val x) (G.val x),fun x j => q.grad (F.val x) (G.val x) (F.dir x j) (G.dir x j)⟩

lemma width_gen [Fintype ι] (hg : Generated G) (hn : ∀ x, 0 ≤ x → 0 ≤ G.val x) :
    Generated (width q G) := by
  have h := ((Generated.const q.B).add hg).inv q.B_pos
    (fun x hx => le_add_of_nonneg_right (hn x hx))
  refine ((hg.mul h).scale q.δ).congr (fun x hx => ?_) (fun x hx j => ?_)
  · simp only [Test.smul_val,Test.mul_val,inverse,Test.add_val,Test.const_val,width,Tune.σ]
    ring
  · have hp := q.den (hn x hx)
    simp only [Test.smul_dir,Test.mul_dir,inverse,Test.add_val,Test.const_val,
      Test.add_dir,Test.const_dir,width,Tune.slope]
    field_simp; ring

lemma convex_gen [Fintype ι] (hf : Generated F) (hg : Generated G) (he : 0 < ε)
    (hn : ∀ x, 0 ≤ x → ε ≤ G.val x) : Generated (convex q F G) := by
  have hw := width_gen q hg (fun x hx => he.le.trans (hn x hx))
  have hr := ((hf.mul hf).add (hw.mul hw)).sqrt (sq_pos_of_pos (q.σ_pos he))
    (fun x hx => le_add_of_nonneg_of_le (mul_self_nonneg _) (by
      rw [Test.mul_val,← sq]
      exact pow_le_pow_left₀ (q.σ_nn he.le) (q.σ_mono he.le (hn x hx)) _))
  refine (hr.sub hw).congr (fun x hx => ?_) (fun x hx j => ?_)
  · simp only [Test.sub_val,radical,Test.add_val,Test.mul_val,width,convex,Tune.φ,N,sq]
  · have hp := N_pos (F.val x) (q.σ_pos (he.trans_le (hn x hx)))
    simp only [Test.sub_dir,radical,Test.add_val,Test.mul_val,Test.add_dir,Test.mul_dir,
      width,convex,Tune.grad,nx,ny,← sq]
    change _ / (2*N (F.val x) (q.σ (G.val x))) - _ = _
    field_simp; ring

def diffTest (F G : Test ι) (ε : ℝ) : Test ι := convex q (F-G) (F+G+Test.const ε)
lemma diff_val (F G : Test ι) (ε x) :
    (diffTest q F G ε).val x = q.φ (F.val x-G.val x) (F.val x+G.val x+ε) := by
  simp [diffTest,convex]
lemma diff_dir (F G : Test ι) (ε x j) :
    (diffTest q F G ε).dir x j = q.grad (F.val x-G.val x) (F.val x+G.val x+ε)
      (F.dir x j-G.dir x j) (F.dir x j+G.dir x j) := by
  simp [diffTest,convex]

def axis (i : Bool) : Test Bool := ⟨fun x => x i,fun _ j => j i⟩
def cutoff (d : ℝ) (i : Bool) : Test Bool := d⁻¹ • (Test.const 1 - coordinate i d)
def bounded (d ε : ℝ) := diffTest q (cutoff d false) (cutoff d true) ε
def shifted (ε : ℝ) := diffTest q (axis false) (axis true) ε

lemma shifted_val (ε x) :
    (shifted q ε).val x = q.φ (x false-x true) (x false+x true+ε) := diff_val q _ _ _ _
lemma shifted_dir (ε x j) :
    (shifted q ε).dir x j = q.grad (x false-x true) (x false+x true+ε)
      (j false-j true) (j false+j true) := diff_dir q _ _ _ _ _
lemma shifted_rem (ε x j) :
    (shifted q ε).rem x j = q.rem (x false-x true) (x false+x true+ε)
      (x false-x true+(j false-j true)) (x false+x true+ε+(j false+j true)) := by
  simp only [Test.rem,Test.diff,shifted_val,shifted_dir,Pi.add_apply,Tune.rem,add_sub_cancel_left]
  congr 2
  congr 1 <;> ring

end StableHeat.Physical
