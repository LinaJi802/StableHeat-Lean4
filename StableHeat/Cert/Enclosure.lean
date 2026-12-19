import StableHeat.Cert.Intervals

/-! Propagate outward enclosures through the recurrence, then through one
Taylor step, using a separate intermediate point for each component. -/
noncomputable section
namespace StableHeat.Cert
open Set

namespace Box

def Holds (e : Box) (v : Vec) := ∀ i, (e.get i).Holds (v i)
def Inner (e : Box) (v : Vec) := ∀ i, (e.get i).Inner (v i)

variable {e d : Box} {u v : Vec}

lemma get_zip (f : I → I → I) (e d : Box) (i : Coord) :
    (zip f e d).get i = f (e.get i) (d.get i) := by fin_cases i <;> rfl

lemma get_map (f : I → I) (e : Box) (i : Coord) : (map f e).get i = f (e.get i) := by
  fin_cases i <;> rfl

lemma get_collect (b : ℕ → Box) (n : ℕ) (i : Coord) :
    (collect b n).get i = I.sum (fun j => (b j).get i) n := by fin_cases i <;> rfl

lemma holds_mk {j k l m : I} {w x y z : ℝ} (hw : j.Holds w) (hx : k.Holds x)
    (hy : l.Holds y) (hz : m.Holds z) :
    (Box.mk j k l m).Holds ![w,x,y,z] := by
  intro i
  fin_cases i
  · exact hw
  · exact hx
  · exact hy
  · exact hz

lemma init_holds {k : ℤ} {w : ℝ} (h : (k:ℝ) = w * scale) :
    (Box.init k).Holds (start w) := holds_mk (I.pt_holds h) I.zero_holds I.one_holds I.zero_holds

lemma Inner.holds (h : e.Inner v) : e.Holds v := fun i => (h i).holds

lemma Holds.inner (h : e.Holds v) (hfit : e.fits d = true) : d.Inner v := by
  simp only [Box.fits,Bool.and_eq_true] at hfit
  intro i
  apply (h i).inner
  fin_cases i
  · exact hfit.1.1.1
  · exact hfit.1.1.2
  · exact hfit.1.2
  · exact hfit.2

lemma Holds.norm_lt (h : e.Holds v) (hc : e.cap = true) : ‖v‖ < cutoff := by
  simp only [Box.cap,Bool.and_eq_true] at hc
  rw [pi_norm_lt_iff (by norm_num [cutoff] : 0 < cutoff)]
  intro i
  apply (h i).bound
  fin_cases i
  · exact hc.1.1.1
  · exact hc.1.1.2
  · exact hc.1.2
  · exact hc.2

end Box

def Represents (A : ℤ) (a : ℝ) := (A:ℝ) = a * scale ∧ 1 < a

variable {A : ℤ} {a w x : ℝ} {X : I}

lemma Represents.offset (ha : Represents A a) : (Cert.offset A).Holds (1 - 2/(a-1)) := by
  have h := scale_pos_real
  have hp : 0 < A-scale := by
    have e : (scale:ℝ) < A := by rw [ha.1]; nlinarith [ha.2]
    exact sub_pos.mpr (Int.cast_lt.mp e)
  apply I.one_holds.sub
  have e : ((2*scale*scale:ℤ):ℝ) = (2*(scale:ℝ)) * scale := by push_cast; rfl
  have v := (I.pt_holds e).quo hp
  have e' : (2*(scale:ℝ)) / ((A-scale:ℤ):ℝ) = 2/(a-1) := by
    rw [Int.cast_sub,ha.1,← sub_one_mul]
    have := ha.2
    field_simp
  rwa [e'] at v

lemma rhsBox_holds (ha : Represents A a) (hx : X.Holds x)
    {b : ℕ → Box} {z : ℕ → Vec} {n : ℕ}
    (h : ∀ j ≤ n, (b j).Holds (z j)) :
    (rhsBox A X b n).Holds (rhsJ a x z n) := by
  have hA := I.pt_holds ha.1
  have hB : (I.pt (A-scale)).Holds (a-1) :=
    I.pt_holds (by rw [Int.cast_sub,ha.1,sub_one_mul])
  have hw (j) (hj : j ≤ n) : (b j).w.Holds (z j 0) := h j hj 0
  have hu (j) (hj : j ≤ n) : (b j).u.Holds (z j 1) := h j hj 1
  have hg (j) (hj : j ≤ n) : (b j).g.Holds (z j 2) := h j hj 2
  have hv (j) (hj : j ≤ n) : (b j).v.Holds (z j 3) := h j hj 3
  unfold rhsBox rhsJ
  apply Box.holds_mk
  · exact hB.mul (I.convolution_holds (fun j hj => (hu j hj).sub (hx.time j)) hw)
  · exact ((ha.offset.constant n).add (hw n le_rfl).twice).add
      (I.convolution_holds (fun j hj => (hx.time j).sub (hu j hj)) hu)
  · exact hv n le_rfl
  · exact (I.convolution_holds (fun j _ => hx.time j) hv).add
      (I.convolution_holds (fun j hj => (hA.mul (hw j hj)).sub (I.one_holds.constant j)) hg).twice

namespace Curve

variable (P : Curve a w)

lemma nextCoeff_holds (ha : Represents A a) (hx : X.Holds x) (ht : x ∈ window)
    (hn : ‖P.y x‖ < cutoff) {b : ℕ → Box} {n : ℕ}
    (h : ∀ j ≤ n, (b j).Holds (P.coeff x j)) :
    (nextCoeff A X b n).Holds (P.coeff x (n+1)) := by
  intro i
  rw [nextCoeff, Box.get_map, P.recurrence ht hn n i]
  have ht' := (rhsBox_holds ha hx h i).quo (n := 50*((n:ℤ)+1)) (by omega)
  push_cast at ht'
  exact ht'

lemma coeffs_holds (ha : Represents A a) (hx : X.Holds x) (ht : x ∈ window)
    (hn : ‖P.y x‖ < cutoff) {d : Box} (hd : d.Holds (P.y x)) (n : ℕ) :
    (coeffs A X d n).size = n+1 ∧
    ∀ j ≤ n, (lookup (coeffs A X d n) j).Holds (P.coeff x j) := by
  induction n with
  | zero =>
    refine ⟨rfl, ?_⟩
    intro j hj
    obtain rfl : j = 0 := by omega
    rw [coeff_zero]
    exact hd
  | succ n ih =>
    obtain ⟨hs,ih⟩ := ih
    rw [coeffs]
    refine ⟨by rw [Array.size_push,hs], ?_⟩
    intro j hj
    rcases hj.eq_or_lt with hj | hj
    · subst j
      rw [lookup,Array.getElem?_push,hs,ite_eq_left rfl, Option.getD_some]
      exact P.nextCoeff_holds ha hx ht hn ih
    · rw [lookup,Array.getElem?_push,hs,ite_eq_right hj.ne]
      exact ih j (by omega)

end Curve

def timeAt (k : ℕ) : ℝ := k*step
lemma time_succ (k : ℕ) : timeAt (k+1) = timeAt k + step := by
  unfold timeAt
  push_cast
  ring

lemma point_holds (k : ℕ) : (pointX k).Holds (timeAt k) := by
  apply I.pt_holds
  simp only [Int.cast_mul,Int.cast_natCast,stride_eq,timeAt,mul_assoc]

lemma slab_holds {k : ℕ} {t : ℝ} (ht : t ∈ Icc (timeAt k) (timeAt (k+1))) :
    (slab k).Holds t := by
  simp only [I.Holds,I.Brackets,slab,Int.cast_mul,Int.cast_add,Int.cast_natCast,
    Int.cast_one,stride_eq]
  have h : timeAt k * scale ≤ t * scale ∧ t * scale ≤ timeAt (k+1)*scale :=
    ⟨mul_le_mul_of_nonneg_right ht.1 scale_pos_real.le,
     mul_le_mul_of_nonneg_right ht.2 scale_pos_real.le⟩
  simpa only [timeAt, Nat.cast_add, Nat.cast_one,mul_assoc] using h

namespace Curve
variable (P : Curve a w)

/-- An actual Taylor endpoint belongs to the computed box. -/
lemma nextBox_holds (ha : Represents A a) {k : ℕ} {y d : Box} (n : ℕ)
    (ht : Icc (timeAt k) (timeAt (k+1)) ⊆ window) (hy : y.Holds (P.y (timeAt k)))
    (hd : ∀ t ∈ Icc (timeAt k) (timeAt (k+1)), d.Holds (P.y t))
    (hc : d.cap = true) :
    (nextBox A k y d n).Holds (P.y (timeAt (k+1))) := by
  have hs := lt_add_of_pos_right (timeAt k) step_pos
  have hx : timeAt k ∈ Icc (timeAt k) (timeAt (k+1)) :=
    ⟨le_rfl,by rw [time_succ]; exact hs.le⟩
  have coeff := (P.coeffs_holds ha (point_holds k) (ht hx)
    ((hd _ hx).norm_lt hc) hy n).2
  intro i
  obtain ⟨z,hz,e⟩ := P.taylor (x := timeAt k) (by rwa [← time_succ]) n i
  rw [← time_succ] at hz e
  have rem := (P.coeffs_holds ha (slab_holds hz) (ht hz)
    ((hd z hz).norm_lt hc) (hd z hz) (n+1)).2 (n+1) le_rfl i
  rw [e, nextBox, Box.get_zip, Box.get_collect]
  exact (I.Holds.sum _ (fun j hj => coeff j (by omega) i)).add rem

end Curve
end StableHeat.Cert
