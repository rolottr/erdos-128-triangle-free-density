import Sparse.Param
import Sparse.Aggregate

namespace Sparse

lemma size_bounds {a b c p q : ℝ} (ha : 1/3 ≤ a) (ha' : a < 1/2)
    (hb : b ≤ a) (hc : c ≤ a) (abc : a+b+c = 1)
    (bp : 1 < 50*a*(1/2-a)*p) (cq : 1 < 50*a*(1/2-a)*q)
    (pq : p+q < 3001/3000) :
    a < 9/22 ∧ 0 < 25*a*(1-2*a) ∧ 25*a*(1-2*a) ≤ 25/9 ∧
    0 < 25*a*(1-a)-2 ∧ 1-2*a ≤ b ∧ 1-2*a ≤ c ∧
    a*(1-2*a) ≤ b*c ∧ b*c ≤ 1/8 := by
  have pos : 0 < 25*a*(1-2*a) := by
    have ap : 0 < a := by linarith
    have kp : 0 < 1-2*a := by linarith
    positivity
  have aa : a < 9/22 := by
    by_contra! h
    linarith only [mul_lt_mul_of_pos_left pq pos,bp,cq,
      mul_nonneg (show 0 ≤ a-9/22 by linarith) (show 0 ≤ a+9/22-1/2 by linarith)]
  refine ⟨aa,pos,?_,?_,by linarith,by linarith,?_,?_⟩
  · nlinarith
  · nlinarith
  · linarith only [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hc),
      congrArg (fun x => a*x) abc]
  · nlinarith [sq_nonneg (b-c),mul_nonneg (show 0 ≤ 2/3-b-c by linarith)
      (show 0 ≤ 2/3+b+c by linarith)]

private lemma variance_floor {a b c p q L s T V : ℝ}
    (ha : 1/3 ≤ a) (ha' : a < 1/2) (hb : b ≤ a) (hc : c ≤ a)
    (hbc : a*(1-2*a) ≤ b*c) (hp : L ≤ p) (hq : L ≤ q)
    (hl : 0 ≤ L) (hs : 0 ≤ s) (eq : a*s = b*(p-L)+c*(q-L))
    (ht : 25*a*(1-a)*T = 2) (ht' : T ≤ 1/2)
    (hv : (25*a*(1-a)-2)*V = 8*a*(1-2*a)*(L*(L+s))^2) :
    V ≤ 4*b*c*((p*q)^2/(1-T)-(p*q)^2) := by
  have ba : 0 ≤ a*(1-2*a) := mul_nonneg (by linarith) (by linarith)
  have st : s ≤ p-L+(q-L) := by
    apply le_of_mul_le_mul_left _ (show 0 < a by linarith)
    linarith only [eq,mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hp),
      mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hq)]
  have g : L*(L+s) ≤ p*q := by
    linarith only [mul_le_mul_of_nonneg_left st hl,mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hq)]
  have gp : (L*(L+s))^2 ≤ (p*q)^2 := by nlinarith [show 0 ≤ L*(L+s) by positivity]
  have gg := mul_le_mul hbc gp (sq_nonneg _) (ba.trans hbc)
  have hpos : 0 < 25*a*(1-a)-2 := by nlinarith
  have key : (25*a*(1-a)-2)*((p*q)^2/(1-T)-(p*q)^2) = 2*(p*q)^2 := by
    have H : 0 < 1-T := by linarith
    field_simp
    linarith only [congrArg (fun t => (p*q)^2*t) ht]
  apply le_of_mul_le_mul_left _ hpos
  linarith only [hv,gg,congrArg (fun x => 4*b*c*x) key]

private lemma upper_h {a b c p q L s H : ℝ} (ha : a < 1/2)
    (hb : 1-2*a ≤ b) (hc : 1-2*a ≤ c) (abc : a+b+c = 1)
    (hp : L ≤ p) (hq : L ≤ q) (eq : a*s = b*(p-L)+c*(q-L))
    (hh : (1-2*a)*H = (1-2*a)*((1-a)*L^2+2*L*a*s)+(a*s)^2) :
    b*p^2+c*q^2 ≤ H := by
  have bp := mul_nonneg (show 0 ≤ b by linarith) (sub_nonneg.mpr hp)
  have cq := mul_nonneg (show 0 ≤ c by linarith) (sub_nonneg.mpr hq)
  have e : (1-2*a)*(b*(p-L)^2+c*(q-L)^2) ≤ (a*s)^2 := by
    rw [eq]
    linarith only [mul_nonneg bp cq, mul_le_mul_of_nonneg_right hb
      (mul_nonneg bp (sub_nonneg.mpr hp)), mul_le_mul_of_nonneg_right hc
      (mul_nonneg cq (sub_nonneg.mpr hq))]
  apply le_of_mul_le_mul_left _ (show 0 < 1-2*a by linarith)
  linarith only [e,hh,congrArg (fun x => (1-2*a)*2*L*x) eq,
    congrArg (fun x => (1-2*a)*L^2*x) abc]

lemma choose_slope {a b c p q T : ℝ} (ha : 1/3 ≤ a) (ha' : a < 1/2)
    (hb : b ≤ a) (hc : c ≤ a) (abc : a+b+c = 1)
    (bp : 1 < 50*a*(1/2-a)*p) (cq : 1 < 50*a*(1/2-a)*q)
    (pq : p+q < 3001/3000) (ht : 25*a*(1-a)*T = 2) (ht' : T ≤ 1/2) :
    21/100 ≤ b*p+c*q ∧ b*p+c*q ≤ 1/2 ∧
    ∃ k : ℝ, 0 ≤ k ∧ k ≤ 2 ∧
    k*((b*p+c*q)-(b*p^2+c*q^2)) ≤ 1/2-(b*p+c*q) ∧
    1/2-(b*p+c*q)+k*(b*p^2+c*q^2) ≤ a ∧
    (1/2-(b*p+c*q))*(b*p^2+c*q^2) - k*(4*b*c*((p*q)^2/(1-T)-(p*q)^2)) < 39/2000 := by
  obtain ⟨aa,pos,hi,vp,hb',hc',bc,_⟩ := size_bounds ha ha' hb hc abc bp cq pq
  have ap : 0 < a := by linarith
  let L := 1/(25*a*(1-2*a))
  have hl : 25*a*(1-2*a)*L = 1 := mul_div_cancel₀ _ pos.ne'
  have hl' : 9/25 ≤ L := (le_div_iff₀ pos).mpr (by linarith)
  have lp : L ≤ p := (div_le_iff₀ pos).mpr (by linarith only [bp])
  have lq : L ≤ q := (div_le_iff₀ pos).mpr (by linarith only [cq])
  let s := (b*(p-L)+c*(q-L))/a
  have eq : a*s = b*(p-L)+c*(q-L) := mul_div_cancel₀ _ ap.ne'
  have bs : 0 ≤ b := by linarith
  have cs : 0 ≤ c := by linarith
  have hs : 0 ≤ s := div_nonneg (add_nonneg (mul_nonneg bs (sub_nonneg.mpr lp))
    (mul_nonneg cs (sub_nonneg.mpr lq))) ap.le
  have hs' : s < 3001/3000-2*L := by
    apply lt_of_mul_lt_mul_left _ ap.le
    linarith only [eq,mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr lp),
      mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr lq),mul_lt_mul_of_pos_left pq ap]
  have hD : b*p+c*q = (1-a)*L+a*s := by
    linarith only [eq,congrArg (fun x => x*L) abc]
  have hD₁ : 21/100 ≤ b*p+c*q := by
    rw [hD]
    nlinarith [mul_nonneg ap.le hs]
  have hD₂ : b*p+c*q ≤ 1/2 := by
    linarith only [aa, mul_le_mul_of_nonneg_right hb (by linarith : 0 ≤ p),
      mul_le_mul_of_nonneg_right hc (by linarith : 0 ≤ q), mul_lt_mul_of_pos_left pq ap]
  let H := ((1-2*a)*((1-a)*L^2+2*L*a*s)+(a*s)^2)/(1-2*a)
  let V := 8*a*(1-2*a)*(L*(L+s))^2/(25*a*(1-a)-2)
  have hH : (1-2*a)*H = (1-2*a)*((1-a)*L^2+2*L*a*s)+(a*s)^2 :=
    mul_div_cancel₀ _ (by linarith)
  have hV : (25*a*(1-a)-2)*V = 8*a*(1-2*a)*(L*(L+s))^2 := mul_div_cancel₀ _ vp.ne'
  have eh := upper_h ha' hb' hc' abc lp lq eq hH
  have ev := variance_floor ha ha' hb hc bc lp lq (by linarith) hs eq ht ht' hV
  have eg : (b*p+c*q)-(b*p^2+c*q^2) ≤ (1-a)/4 := by
    linarith only [abc,mul_nonneg bs (sq_nonneg (p-1/2)),mul_nonneg cs (sq_nonneg (q-1/2))]
  have ep := parameter ha aa hl hs hs' hD hH hV
  obtain ⟨k,hk,hk',g,f,d⟩ := slope ep (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
  refine ⟨hD₁,hD₂,k,hk,hk', (mul_le_mul_of_nonneg_left eg hk).trans f,?_,?_⟩
  · linarith only [g,mul_le_mul_of_nonneg_left eh hk]
  linarith only [d,mul_le_mul_of_nonneg_left ev hk,
    mul_le_mul_of_nonneg_left eh (sub_nonneg.mpr hD₂)]

end Sparse
