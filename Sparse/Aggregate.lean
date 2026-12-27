import Sparse.Variance

namespace Sparse

noncomputable section
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable [Nonempty X] [Nonempty Y] [Nonempty Z]
variable {M : X → Y → ℝ} {N : X → Z → ℝ} {J : Y → Z → ℝ}
variable {p q a b c T k : ℝ}

lemma density_pair (hm : UnitMatrix M) (hn : UnitMatrix N)
    (er : err M p + err N q ≤ eps) (ht : 8/25 ≤ density J)
    (bz : ∀ j u, J j u = 0 ∨ J j u = 1 ∧ ∀ x, M x j = 0 ∨ N x u = 0) :
    p+q < 3001/3000 := by
  let f := fun j => E fun i => M i j
  let g := fun u => E fun i => N i u
  have point (j : Y) (u : Z) : (p+q-1)*J j u ≤ |f j-p| + |g u-q| := by
    rcases bz j u with h|⟨h,hh⟩
    · rw [h,mul_zero]; positivity
    have hu : f j + g u ≤ 1 := by
      unfold f g
      rw [← E_add]
      apply E_le
      intro i
      rcases hh i with e|e
      · rw [e,zero_add]; exact (hn i u).2
      rw [e,add_zero]; exact (hm i j).2
    rw [h,mul_one]
    linarith [neg_le_abs (f j-p),neg_le_abs (g u-q)]
  have he := E_mono fun j => E_mono (point j)
  simp only [E_mul,E_add,E_const] at he
  have h : (p+q-1)*density J ≤ eps := by
    apply he.trans
    have hf : 0 ≤ rowErr M p := E_nonneg fun _ => abs_nonneg _
    have hg : 0 ≤ rowErr N q := E_nonneg fun _ => abs_nonneg _
    unfold f g
    unfold err rowErr at er
    unfold rowErr at hf hg
    linarith only [hf,hg,er]
  by_contra! h'
  unfold eps at h
  nlinarith

lemma aggregate (ha : 1/3 ≤ a) (hb : b ∈ Set.Icc (0:ℝ) (41/100))
    (hc : c ∈ Set.Icc (0:ℝ) (41/100)) (hbc : b*c ≤ 1/8)
    (hm : UnitMatrix M) (hn : UnitMatrix N) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hq : q ∈ Set.Icc (0:ℝ) 1) (er : err M p + err N q ≤ eps)
    (ht : T ≤ density J) (ht' : T ≤ 1/2)
    (zero : ∀ j u, J j u = 0 ∨ J j u = 1 ∧ mixed M N j u = 0)
    (hk : 0 ≤ k) (hk' : k ≤ 2)
    (hD : 21/100 ≤ b*p+c*q) (hD' : b*p+c*q ≤ 1/2)
    (left : k*((b*p+c*q)-(b*p^2+c*q^2)) ≤ 1/2-(b*p+c*q))
    (right : 1/2-(b*p+c*q)+k*(b*p^2+c*q^2) ≤ a)
    (cost : (1/2-(b*p+c*q))*(b*p^2+c*q^2) - k*(4*b*c*((p*q)^2/(1-T)-(p*q)^2)) < 39/2000)
    (hx : ∀ x, mix b c M N x ≤ 1/2)
    (bad : ∀ x, Penalized a (mix b c M N x) (E (codeg b c M N x))
      (E fun i => (codeg b c M N x i-E (codeg b c M N x))^2)) : False := by
  have unit {I : Type} [Fintype I] (F : X → I → ℝ) (h : UnitMatrix F) (x i : X) :
      common F x i ∈ Set.Icc (0:ℝ) (E (F x)) := by
    exact ⟨E_nonneg fun j => mul_nonneg (h x j).1 (h i j).1,
      E_mono fun j => mul_le_of_le_one_right (h x j).1 (h i j).2⟩
  have hco (x i : X) : codeg b c M N x i ∈ Set.Icc (0:ℝ) (mix b c M N x) := by
    obtain ⟨f,g⟩ := unit M hm x i
    obtain ⟨r,s⟩ := unit N hn x i
    exact ⟨add_nonneg (mul_nonneg hb.1 f) (mul_nonneg hc.1 r),
      add_le_add (mul_le_mul_of_nonneg_left g hb.1) (mul_le_mul_of_nonneg_left s hc.1)⟩
  have h₀ : 0 ≤ b*p^2+c*q^2 := add_nonneg (mul_nonneg hb.1 (sq_nonneg _))
    (mul_nonneg hc.1 (sq_nonneg _))
  have h₁ : b*p^2+c*q^2 ≤ b*p+c*q := add_le_add
    (mul_le_mul_of_nonneg_left (by nlinarith [hp.1,hp.2]) hb.1)
    (mul_le_mul_of_nonneg_left (by nlinarith [hq.1,hq.2]) hc.1)
  have f := E_mono fun x => local_second _ (hco x) ha (hx x) hk hk' h₀ h₁ hD hD'
    left right (bad x)
  have eq (x : X) : E (codeg b c M N x) = mix b c (common M) (common N) x := by
    unfold codeg mix
    rw [E_add,E_mul,E_mul]
  simp only [eq,E_add,E_mul,E_sub,E_const] at f
  have e₁ := mix_error hb hc ((add_le_add (row_le_err M p) (row_le_err N q)).trans er)
  have e₂ := mix_error hb hc ((add_le_add (row_common hm hp) (row_common hn hq)).trans er)
  have l := second_low hb hc hm hn hp hq er
  have t := cauchy hm hp hq er ht ht' zero
  have lo : 4*b*c*((p*q)^2/(1-T)-(p*q)^2) - 241/100*eps ≤
      E (fun x => E (fun i => (codeg b c M N x i)^2)) - (b*p^2+c*q^2)^2 := by
    have bt := mul_le_mul_of_nonneg_left t (show 0 ≤ 4*b*c from
      mul_nonneg (mul_nonneg (by norm_num) hb.1) hc.1)
    have hbe := mul_le_mul_of_nonneg_right hbc (show 0 ≤ eps by unfold eps; norm_num)
    linarith only [bt,l,hbe]
  have low := mul_le_mul_of_nonneg_left lo hk
  unfold eps at low e₁ e₂
  linarith only [low,e₁,e₂,hk',cost,f]
end
end Sparse
