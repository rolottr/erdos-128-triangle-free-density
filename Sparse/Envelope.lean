import Sparse.Certificates
import Sparse.Affine

namespace Sparse

open SimpleGraph
open scoped Classical
noncomputable section

def Envelope (r l e h v : ℝ) : Prop :=
  ∃ z y : ℝ, 0 ≤ z ∧ 0 ≤ y ∧
  let U := (15+22*z)
  let A₀ := 5+9*z
  let K := U-2*A₀
  let W := U-A₀
  let F := 25*A₀*K*(1+y)
  let R := U^2*(1+y)
  let Y := (25*A₀*K-2*U^2+(1+z)^2)*y
  let X := A₀*Y
  let D := W*R+X
  let H := K*(W*R^2+2*R*X)+X^2
  let V := 8*A₀*K*R^2*(R+Y)^2
  let dD := U*F
  let dH := U*K*F^2
  let dV := F^4*(25*A₀*W-2*U^2)
  2*D-K*F = 2*dD*r ∧ dD-2*D = 2*dD*l ∧ W = 4*U*e ∧ H = dH*h ∧ V = dV*v

private lemma clear (U W I J H V dD dH dV r l e h v : ℝ)
    (hu : 0 < U) (hd : 0 < dD) (hh : 0 < dH) (hv : 0 < dV)
    (hi : I = 2*dD*r) (hj : J = 2*dD*l) (hw : W = 4*U*e)
    (hH : H = dH*h) (hV : V = dV*v)
    (p : 0 < 2000*I*V*dH^2-2*H*(1000*J*H-39*dD*dH)*dV)
    (q : 0 < 8000*U*J*V*dH-2*W*(1000*J*H-39*dD*dH)*dV) :
    h * (l*h-39/2000) < r*v ∧ e * (l*h-39/2000) < l*v := by
  rw [hi,hj,hH,hV] at p
  rw [hw,hj,hH,hV] at q
  constructor
  · apply lt_of_mul_lt_mul_left _ (show 0 ≤ 4000*dD*dH^2*dV by positivity)
    linarith only [p]
  · apply lt_of_mul_lt_mul_left _ (show 0 ≤ 16000*U*dD*dH*dV by positivity)
    linarith only [q]

theorem coefficients {r l e h v : ℝ} (hc : Envelope r l e h v) :
    h * (l*h-39/2000) < r*v ∧ e * (l*h-39/2000) < l*v := by
  obtain ⟨z,y,hz,hy,p⟩ := hc
  obtain ⟨a,b,c,d,f⟩ := p
  have K : 0 < (15+22*z)-2*(5+9*z) := by linarith
  have L : 0 < 25*(5+9*z)*((15+22*z)-(5+9*z))-2*((15+22*z))^2 := by nlinarith
  exact clear _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by positivity) (by positivity)
    (by positivity) (by positivity) a b c d f (positive1 z y hz hy) (positive2 z y hz hy)

theorem slope {r l e h v : ℝ} (hc : Envelope r l e h v)
    (hr : 0 ≤ r) (hl : 0 ≤ l) (he : 0 < e) (hh : 0 < h)
    (hs : r+l ≤ 2*(h+e)) :
    ∃ k : ℝ, 0 ≤ k ∧ k ≤ 2 ∧ k*h ≤ r ∧ k*e ≤ l ∧ l*h-k*v < 39/2000 := by
  obtain ⟨p,q⟩ := coefficients hc
  let k := min (r/h) (l/e)
  have a : k*h ≤ r := (le_div_iff₀ hh).mp (min_le_left _ _)
  have b : k*e ≤ l := (le_div_iff₀ he).mp (min_le_right _ _)
  refine ⟨k,le_min (div_nonneg hr hh.le) (div_nonneg hl he.le),
    le_of_mul_le_mul_right (by linarith only [a,b,hs] : k*(h+e) ≤ 2*(h+e)) (by positivity),a,b,?_⟩
  rcases min_choice (r/h) (l/e) with ha|hb
  · have eq : k*h = r := by rw [show k = r/h from ha,div_mul_cancel₀ _ hh.ne']
    apply lt_of_mul_lt_mul_left _ hh.le
    linarith only [p,congrArg (fun x => x*v) eq]
  · have eq : k*e = l := by rw [show k = l/e from hb,div_mul_cancel₀ _ he.ne']
    apply lt_of_mul_lt_mul_left _ he.le
    linarith only [q,congrArg (fun x => x*v) eq]

def eps : ℝ := 1/15000

theorem perturb {r l e h v d u m w : ℝ} (hc : Envelope r l e h v)
    (hr : eps ≤ r) (hl : eps ≤ l) (he : 1/12 ≤ e) (hh : 1/12 ≤ h)
    (hs : r+l ≤ 2*(h+e)) (hu : h+l ≤ 1) (hv : v ≤ 1/20)
    (hd : d ≤ e+eps) (hl' : l-eps ≤ u) (hu' : u ≤ l+eps)
    (hm : m ≤ h+eps) (hw : v-eps ≤ w) :
    ∃ k : ℝ, 0 ≤ k ∧ k*d ≤ u ∧ u+k*m ≤ r+l ∧ u*m-k*w < 1/50 := by
  unfold eps at *
  obtain ⟨k,hk,hk',a,b,c⟩ := slope hc (by linarith) (by linarith)
    (by linarith) (by linarith) hs
  let t := max 0 (k-3/1000)
  have ht : 0 ≤ t := le_max_left _ _
  have sub : k-3/1000 ≤ t := le_max_right _ _
  have tt : t ≤ k := max_le hk (by linarith)
  refine ⟨t,ht,?_,?_,?_⟩
  · rcases max_choice (0:ℝ) (k-3/1000) with z|z
    · rw [show t = 0 from z]; linarith
    have := mul_le_mul_of_nonneg_left hd ht
    rw [show t = k-3/1000 from z] at this ⊢
    linarith
  · rcases max_choice (0:ℝ) (k-3/1000) with z|z
    · rw [show t = 0 from z]; linarith
    have := mul_le_mul_of_nonneg_left hm ht
    rw [show t = k-3/1000 from z] at this ⊢
    linarith
  · have ha := mul_le_mul_of_nonneg_left hm (show 0 ≤ u by linarith)
    have hb := mul_le_mul_of_nonneg_right hu' (show 0 ≤ h+1/15000 by linarith)
    have hc' := mul_le_mul_of_nonneg_left hw ht
    have he' := mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr tt)
    linarith only [ha,hb,hc',he',hu,sub,tt,hk',c]

theorem moment_half {V : Type} [Fintype V] (G : SimpleGraph V)
    (s t : Set V) (hs : ∀ i ∈ s, ∀ j ∈ s, ¬ G.Adj i j)
    (ht : ∀ i ∈ t, ∀ j ∈ t, ¬ G.Adj i j) (dis : ∀ i ∈ s, i ∉ t)
    {r l e h v u m w n : ℝ} (hn : 0 < n) (hn' : n = Fintype.card V)
    (ha : n*(r+l) ≤ s.ncard) (ht' : (t.ncard : ℝ) = n*(1/2-u))
    (mom : Moments G s t (n*m) (n^2*w))
    (hc : Envelope r l e h v)
    (hr : eps ≤ r) (hl : eps ≤ l) (he : 1/12 ≤ e) (hh : 1/12 ≤ h)
    (hb : r+l ≤ 2*(h+e)) (hu : h+l ≤ 1) (hv : v ≤ 1/20)
    (hd : 1/2-u-m ≤ e+eps) (hl' : l-eps ≤ u) (hu' : u ≤ l+eps)
    (hm : m ≤ h+eps) (hw : v-eps ≤ w) :
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  by_contra! hbad
  obtain ⟨k,hk,h₁,h₂,h₃⟩ := perturb hc hr hl he hh hb hu hv hd hl' hu' hm hw
  have hp : 0 < (s.ncard : ℝ) := lt_of_lt_of_le (mul_pos hn (by unfold eps at hr hl; linarith)) ha
  have a : k * (t.ncard - n*m) ≤ n*u := by
    rw [ht']
    linarith only [mul_le_mul_of_nonneg_left h₁ hn.le]
  have b : n*u+k*(n*m) ≤ s.ncard := by linarith only [ha,mul_le_mul_of_nonneg_left h₂ hn.le]
  have bound := affine G hbad s t hs ht dis (n*m) (n^2*w) (n*u) k mom hp
    (by rw [ht', ← hn']; ring) hk a b
  rw [← hn'] at bound
  linarith only [bound,mul_lt_mul_of_pos_left h₃ (sq_pos_of_pos hn)]

theorem tensor_parameters : Envelope (1/12) (1/4) (1/6) (939/10000) (123201/25000000) := by
  refine ⟨0,75/629,le_rfl,by norm_num,?_⟩
  norm_num

end
end Sparse
