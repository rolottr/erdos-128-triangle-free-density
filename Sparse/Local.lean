import Sparse.Mean

namespace Sparse

open Finset SimpleGraph
open scoped Classical
noncomputable section

def Penalized (a x m v : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t*(x-m) ≤ 1/2-x → 1/2-x+t*m ≤ a →
    1/50 < (1/2-x)*m-t*v

lemma local_bound {a x m v k D h : ℝ} (ha : 1/3 ≤ a)
    (hx : x ≤ 1/2) (hm : 0 ≤ m) (hm' : m ≤ x) (hv : 0 ≤ v) (hv' : v ≤ m*(x-m))
    (hk : 0 ≤ k) (hk' : k ≤ 2) (hh : 0 ≤ h) (_hh' : h ≤ D)
    (hD : 21/100 ≤ D) (hD' : D ≤ 1/2)
    (left : k*(D-h) ≤ 1/2-D) (right : 1/2-D+k*h ≤ a)
    (bad : Penalized a x m v) :
    1/50 + k*v ≤ (1/2-D)*h + 2*|x-D| + 2*|m-h| := by
  by_cases hu : a < 1/2-x
  · have hl : x < 1/6 := by linarith
    have hg : v ≤ 1/36 := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_right hk' hv, hg, neg_le_abs (x-D), hD, hl,
      abs_nonneg (m-h), mul_nonneg (sub_nonneg.mpr hD') hh]
  have z := bad 0 le_rfl (by linarith) (by linarith)
  have ex := le_abs_self (x-D)
  have ex' := neg_le_abs (x-D)
  have ey := le_abs_self (m-h)
  have ey' := neg_le_abs (m-h)
  have est : (1/2-x)*m ≤ (1/2-D)*h + |x-D|/2 + |m-h|/2 := by
    linarith only [mul_le_mul_of_nonneg_right ex' hm,
      mul_le_mul_of_nonneg_left ey (sub_nonneg.mpr hD'),
      mul_le_mul_of_nonneg_right (hm'.trans hx) (abs_nonneg (x-D)),
      mul_le_mul_of_nonneg_right (show 1/2-D ≤ 1/2 by linarith) (abs_nonneg (m-h))]
  by_cases pos : 0 < v
  · let t := ((1/2-x)*m-1/50)/v
    have ht : 0 ≤ t := div_nonneg (by linarith) pos.le
    have he : t*v = (1/2-x)*m-1/50 := div_mul_cancel₀ _ pos.ne'
    have viol : 1/2-x < t*(x-m) ∨ a < 1/2-x+t*m := by
      by_contra! h
      linarith only [bad t ht h.1 h.2,he]
    by_cases kt : k ≤ t
    · linarith [mul_le_mul_of_nonneg_right kt hv, abs_nonneg (x-D),abs_nonneg (m-h)]
    have hk₁ := mul_le_mul_of_nonneg_left ex hk
    have hk₂ := mul_le_mul_of_nonneg_left ey hk
    have hk₃ := mul_le_mul_of_nonneg_left ey' hk
    have hk₄ := mul_le_mul_of_nonneg_right hk' (abs_nonneg (x-D))
    have hk₅ := mul_le_mul_of_nonneg_right hk' (abs_nonneg (m-h))
    have he' := mul_le_mul_of_nonneg_left hv' (sub_nonneg.mpr (le_of_not_ge kt))
    rcases viol with g|g
    · have diff : (k-t)*(x-m) ≤ 3*|x-D|+2*|m-h| := by
        linarith only [g,left,hk₁,hk₃,hk₄,hk₅,ex]
      have f := mul_le_mul_of_nonneg_left diff hm
      linarith only [f,he,he',est,mul_le_mul_of_nonneg_right (hm'.trans hx)
        (show 0 ≤ 3*|x-D|+2*|m-h| by positivity),abs_nonneg (m-h)]
    · have diff : (k-t)*m ≤ |x-D|+2*|m-h| := by
        linarith only [g,right,hk₂,hk₅,ex']
      have f := mul_le_mul_of_nonneg_left diff (sub_nonneg.mpr hm')
      linarith only [f,he,he',est,mul_le_mul_of_nonneg_right (show x-m ≤ 1/2 by linarith)
        (show 0 ≤ |x-D|+2*|m-h| by positivity),abs_nonneg (x-D),abs_nonneg (m-h)]
  linarith [mul_nonpos_of_nonneg_of_nonpos hk (le_of_not_gt pos), abs_nonneg (x-D),abs_nonneg (m-h)]

variable {X : Type} [Fintype X] [Nonempty X]

lemma local_second {a x k D h : ℝ} (p : X → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) x)
    (ha : 1/3 ≤ a) (hx : x ≤ 1/2) (hk : 0 ≤ k) (hk' : k ≤ 2)
    (hh : 0 ≤ h) (hh' : h ≤ D) (hD : 21/100 ≤ D) (hD' : D ≤ 1/2)
    (left : k*(D-h) ≤ 1/2-D) (right : 1/2-D+k*h ≤ a)
    (bad : Penalized a x (E p) (E fun i => (p i-E p)^2)) :
    1/50 + k*(E (fun i => (p i)^2)-h^2) ≤ (1/2-D)*h + 2*|x-D| + 4*|E p-h| := by
  have hm := E_nonneg fun i => (hp i).1
  have hm' := E_le fun i => (hp i).2
  have hv := E_nonneg fun i => sq_nonneg (p i-E p)
  have eq : E (fun i => (p i-E p)^2) = E (fun i => p i^2) - (E p)^2 := by
    simp_rw [sub_sq, E_add, E_sub, E_const, E_mul' (fun i => 2 * p i), E_mul]
    ring
  have hi := E_mono fun i => (show (p i)^2 ≤ x*p i by nlinarith [(hp i).1,(hp i).2])
  rw [E_mul] at hi
  have bound := local_bound ha hx hm hm' hv (by linarith only [eq,hi]) hk hk' hh hh' hD hD'
    left right bad
  have hu : (E p)^2-h^2 ≤ |E p-h| := by
    linarith only [mul_le_mul_of_nonneg_right (le_abs_self (E p-h)) (add_nonneg hm hh),
      mul_le_mul_of_nonneg_right (show E p+h ≤ 1 by linarith) (abs_nonneg (E p-h))]
  linarith only [bound, congrArg (fun t => k*t) eq, mul_le_mul_of_nonneg_left hu hk,
    mul_le_mul_of_nonneg_right hk' (abs_nonneg (E p-h))]

end
end Sparse
