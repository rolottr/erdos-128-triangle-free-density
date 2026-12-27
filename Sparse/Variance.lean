import Sparse.Local

namespace Sparse

noncomputable section
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable [Nonempty X] [Nonempty Y] [Nonempty Z]
variable {M : X → Y → ℝ} {N : X → Z → ℝ} {J : Y → Z → ℝ}
variable {p q b c T k : ℝ}

def density (F : X → Y → ℝ) := E fun x => E (F x)

omit [Nonempty X] [Nonempty Y] in
lemma err_nn (F : X → Y → ℝ) (u : ℝ) : 0 ≤ err F u :=
  add_nonneg (E_nonneg fun _ => abs_nonneg _) (E_nonneg fun _ => abs_nonneg _)

omit [Nonempty X] [Nonempty Y] in
lemma row_le_err (F : X → Y → ℝ) (u : ℝ) : rowErr F u ≤ err F u :=
  le_add_of_nonneg_right (E_nonneg fun _ => abs_nonneg _)

omit [Nonempty Z] in
lemma mixed_low (hm : UnitMatrix M) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (er : err M p + err N q ≤ eps) :
    p*q-eps ≤ density (mixed M N) := by
  have eq : density (mixed M N) = E (fun x => E (M x)*E (N x)) := by
    unfold density mixed
    have row (j : Y) : E (fun u => E fun x => M x j * N x u) =
        E (fun x => M x j * E (N x)) := by
      rw [E_swap (fun u x => M x j * N x u)]
      simp_rw [E_mul]
    simp_rw [row]
    rw [E_swap (fun j x => M x j * E (N x))]
    simp_rw [E_mul']
  rw [eq]
  have h := E_mono (fun x => (neg_le_abs _).trans (product_diff (p := p) (y := E (N x))
    (row_unit hm x) hq))
  have g : rowErr M p + rowErr N q ≤ eps :=
    (add_le_add (row_le_err M p) (row_le_err N q)).trans er
  unfold rowErr at g
  simp only [neg_sub,E_sub,E_add,E_const] at h
  linarith

lemma cauchy (hm : UnitMatrix M) (hp : p ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (er : err M p + err N q ≤ eps)
    (ht : T ≤ density J) (ht' : T ≤ 1/2)
    (zero : ∀ j u, J j u = 0 ∨ J j u = 1 ∧ mixed M N j u = 0) :
    (p*q)^2 / (1-T) - 4*eps ≤ E (fun j => E fun u => mixed M N j u ^ 2) := by
  let r := p*q/(1-T)
  have he : 0 < 1-T := by linarith
  have hr : 0 ≤ r := div_nonneg (mul_nonneg hp.1 hq.1) he.le
  have hr' : r ≤ 2 := (div_le_iff₀ he).mpr (by nlinarith [hp.2,hq.2,hq.1])
  have point (j : Y) (u : Z) :
      2*r*mixed M N j u - r^2*(1-J j u) ≤ mixed M N j u ^ 2 := by
    rcases zero j u with h|⟨h,h'⟩
    · rw [h]; nlinarith [sq_nonneg (mixed M N j u-r)]
    rw [h,h']; norm_num
  have h := E_mono fun j => E_mono (point j)
  simp only [E_sub,E_mul,E_const] at h
  have g := mixed_low hm hq er
  unfold density at g ht
  have id : r*(1-T) = p*q := div_mul_cancel₀ _ he.ne'
  have d : (p*q)^2/(1-T) = r*(p*q) := by unfold r; field_simp
  rw [d]
  have hh : 0 ≤ eps := by unfold eps; norm_num
  linarith only [h, mul_le_mul_of_nonneg_left g hr, mul_le_mul_of_nonneg_left ht (sq_nonneg r),
    mul_le_mul_of_nonneg_right hr' hh,congrArg (fun x => r*x) id]

def mix (b c : ℝ) (M : X → Y → ℝ) (N : X → Z → ℝ) (x : X) :=
  b * E (M x) + c * E (N x)

omit [Nonempty X] [Nonempty Y] [Nonempty Z] in
lemma mix_error (hb : b ∈ Set.Icc (0:ℝ) (41/100)) (hc : c ∈ Set.Icc (0:ℝ) (41/100))
    (er : rowErr M p + rowErr N q ≤ eps) :
    E (fun x => |mix b c M N x - (b*p+c*q)|) ≤ 41/100*eps := by
  have point (x : X) : |mix b c M N x - (b*p+c*q)| ≤
      b * |E (M x)-p| + c * |E (N x)-q| := by
    rw [show mix b c M N x - (b*p+c*q) = b*(E (M x)-p) + c*(E (N x)-q) by unfold mix; ring]
    simpa [abs_mul,abs_of_nonneg hb.1,abs_of_nonneg hc.1] using
      abs_add_le (b*(E (M x)-p)) (c*(E (N x)-q))
  have h := E_mono point
  rw [E_add,E_mul,E_mul] at h
  have a : 0 ≤ rowErr M p := E_nonneg fun _ => abs_nonneg _
  have d : 0 ≤ rowErr N q := E_nonneg fun _ => abs_nonneg _
  apply h.trans
  change b*rowErr M p+c*rowErr N q ≤ _
  linarith only [er,mul_le_mul_of_nonneg_right hb.2 a,mul_le_mul_of_nonneg_right hc.2 d]

def codeg (b c : ℝ) (M : X → Y → ℝ) (N : X → Z → ℝ) (x u : X) :=
  b*common M x u+c*common N x u

lemma second_low (hb : b ∈ Set.Icc (0:ℝ) (41/100)) (hc : c ∈ Set.Icc (0:ℝ) (41/100))
    (hm : UnitMatrix M) (hn : UnitMatrix N) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hq : q ∈ Set.Icc (0:ℝ) 1) (er : err M p + err N q ≤ eps) :
    4*b*c*E (fun j => E fun u => mixed M N j u ^ 2) + (b*p^2-c*q^2)^2 - 41/100*eps ≤
    E (fun x => E (fun u => codeg b c M N x u ^ 2)) := by
  let d := b*p^2-c*q^2
  have hd : |2*d| ≤ 1 := by
    have a := mul_le_mul_of_nonneg_left (show p^2 ≤ 1 by nlinarith [hp.1,hp.2]) hb.1
    have g := mul_le_mul_of_nonneg_left (show q^2 ≤ 1 by nlinarith [hq.1,hq.2]) hc.1
    unfold d
    rw [abs_le]
    constructor <;> linarith [hb.2,hc.2,mul_nonneg hb.1 (sq_nonneg p),mul_nonneg hc.1 (sq_nonneg q)]
  have point (x u : X) :
      4*b*c*(common M x u * common N x u) + d^2 +
      2*d*(b*(common M x u-p^2)-c*(common N x u-q^2)) ≤ codeg b c M N x u ^ 2 := by
    unfold codeg d
    linarith only [sq_nonneg (b*(common M x u-p^2)-c*(common N x u-q^2))]
  have bound (x : X) :
      4*b*c*E (fun u => common M x u * common N x u) + d^2 -
      (b*|E (common M x)-p^2|+c*|E (common N x)-q^2|) ≤ E (fun u => codeg b c M N x u ^ 2) := by
    have h := E_mono (point x)
    simp only [E_add,E_mul,E_sub,E_const] at h
    have g (a f : ℝ) : -(2*d*(b*a-c*f)) ≤ b*|a|+c*|f| := by
      apply (neg_le_abs _).trans
      rw [abs_mul]
      apply (mul_le_of_le_one_left (abs_nonneg _) hd).trans
      simpa [abs_mul,abs_of_nonneg hb.1,abs_of_nonneg hc.1] using abs_sub (b*a) (c*f)
    linarith only [h,g (E (common M x)-p^2) (E (common N x)-q^2)]
  have f := E_mono bound
  simp only [E_add,E_sub,E_mul,E_const] at f
  rw [gram] at f
  have a := (mul_le_mul_of_nonneg_left (row_common hm hp) hb.1).trans
    (mul_le_mul_of_nonneg_right hb.2 (err_nn M p))
  have g := (mul_le_mul_of_nonneg_left (row_common hn hq) hc.1).trans
    (mul_le_mul_of_nonneg_right hc.2 (err_nn N q))
  unfold rowErr at a g
  unfold d at f
  linarith only [f,a,g,er]

end
end Sparse
