import Sparse.Envelope

namespace Sparse

private lemma parametrized (U A K F R Y a L s y z : ℝ)
    (hu : A = U*a) (hk : K = U-2*A)
    (hf : F = 25*A*K*(1+y)) (hr : R = U^2*(1+y))
    (hy : Y = (25*A*K-2*U^2+(1+z)^2)*y)
    (hl : 25*a*(1-2*a)*L = 1) (hs : 25*A*K*s*(1+y) = (25*A*K-2*U^2+(1+z)^2)*y) :
    R = F*L ∧ Y = F*s := by
  subst K A
  constructor
  · rw [hf,hr]
    linarith only [congrArg (fun x => U^2*(1+y)*x) hl]
  rw [hf,hy]
  linarith only [hs]

private lemma raw (U A K W F R Y a L s D H V : ℝ)
    (hu : A = U*a) (hw : W = U-A) (hk : K = U-2*A)
    (hr : R = F*L) (hy : Y = F*s)
    (hD : D = (1-a)*L+a*s)
    (hH : (1-2*a)*H = (1-2*a)*((1-a)*L^2+2*L*a*s)+(a*s)^2)
    (hV : (25*a*(1-a)-2)*V = 8*a*(1-2*a)*(L*(L+s))^2) :
    2*(W*R+A*Y)-K*F = 2*(U*F)*(a+D-1/2) ∧
    U*F-2*(W*R+A*Y) = 2*(U*F)*(1/2-D) ∧
    W = 4*U*((1-a)/4) ∧
    K*(W*R^2+2*R*(A*Y))+(A*Y)^2 = U*K*F^2*H ∧
    8*A*K*R^2*(R+Y)^2 = F^4*(25*A*W-2*U^2)*V := by
  subst W K A R Y D
  refine ⟨by ring, by ring, by ring, ?_, ?_⟩
  · linarith only [congrArg (fun x => U^2*F^2*x) hH]
  · linarith only [congrArg (fun x => U^2*F^4*x) hV]

theorem parameter {a L s D H V : ℝ}
    (ha : 1/3 ≤ a) (ha' : a < 9/22)
    (hl : 25*a*(1-2*a)*L = 1) (hs : 0 ≤ s) (hs' : s < 3001/3000-2*L)
    (hD : D = (1-a)*L+a*s)
    (hH : (1-2*a)*H = (1-2*a)*((1-a)*L^2+2*L*a*s)+(a*s)^2)
    (hV : (25*a*(1-a)-2)*V = 8*a*(1-2*a)*(L*(L+s))^2) :
    Envelope (a+D-1/2) (1/2-D) ((1-a)/4) H V := by
  let z := (15*a-5)/(9-22*a)
  have hz : 0 ≤ z := div_nonneg (by linarith) (by linarith)
  let A := 5+9*z
  let U := 15+22*z
  let K := U-2*A
  have aeq : A = U*a := by
    have e : z*(9-22*a) = 15*a-5 := div_mul_cancel₀ _ (by linarith)
    unfold A U
    linarith
  have keq : K = U*(1-2*a) := by unfold K; rw [aeq]; ring
  have key : 25*A*K*L = U^2 := by
    rw [keq,aeq]
    linarith only [congrArg (fun x => U^2*x) hl]
  have pos : 0 < 25*A*K := by
    have : 0 < K := by unfold K U A; linarith
    unfold A
    positivity
  have aux : 25*A*K ≤ 3000*(1+z)^2 := by
    unfold K U A
    nlinarith
  let Y := 25*A*K-2*U^2+(1+z)^2
  have ep : 0 < Y-25*A*K*s := by
    unfold Y
    linarith only [key,aux,mul_lt_mul_of_pos_left hs' pos]
  let y := 25*A*K*s/(Y-25*A*K*s)
  have hy : 0 ≤ y := div_nonneg (mul_nonneg pos.le hs) ep.le
  have yeq : 25*A*K*s*(1+y) = Y*y := by
    have e : y*(Y-25*A*K*s) = 25*A*K*s := div_mul_cancel₀ _ ep.ne'
    linarith
  obtain ⟨er,ey⟩ := parametrized U A K _ _ _ a L s y z aeq rfl rfl rfl rfl hl yeq
  exact ⟨z,y,hz,hy, raw U A K _ _ _ _ _ _ _ _ _ _ aeq rfl rfl er ey hD hH hV⟩

end Sparse
