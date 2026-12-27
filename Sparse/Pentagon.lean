import Sparse.Rounding

namespace Sparse

def Fits (a b c d e r : ℝ) : Prop :=
  ∃ x y z u v : ℝ, x ∈ Set.Icc 0 a ∧ y ∈ Set.Icc 0 b ∧ z ∈ Set.Icc 0 c ∧
    u ∈ Set.Icc 0 d ∧ v ∈ Set.Icc 0 e ∧ x+y+z+u+v = 1/2 ∧
    x*y+y*z+z*u+u*v+v*x ≤ r

private lemma rotate {a b c d e r : ℝ} (h : Fits b c d e a r) : Fits a b c d e r := by
  obtain ⟨y,z,u,v,x,hy,hz,hu,hv,hx,hk,hc⟩ := h
  exact ⟨x,y,z,u,v,hx,hy,hz,hu,hv,by linarith,by linarith⟩

private lemma small {a b c d e r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hr : 0 ≤ r) (h : ¬ Fits a b c d e r) :
    a + c < 1/2 := by
  by_contra! h'
  apply h
  refine ⟨min a (1/2), 0, 1/2 - min a (1/2), 0, 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨le_min ha (by norm_num), min_le_left _ _⟩
  · exact ⟨le_rfl,hb⟩
  · exact ⟨sub_nonneg.mpr (min_le_right _ _), sub_le_comm.mpr
      (le_min (by linarith) (by linarith))⟩
  · exact ⟨le_rfl,hd⟩
  · exact ⟨le_rfl,he⟩
  · ring
  · simpa using hr

private lemma pair {a b c d e δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hδ : 0 ≤ δ)
    (ht : a+b+c+d+e = 1) (hs : a+c < 1/2) (h₁ : b+d < 1/2) (h₂ : b+e < 1/2)
    (h : ¬ Fits a b c d e (max 0 (1/50-δ/20-δ^2/18))) : a+c < 2/5+δ/3 := by
  by_contra! H
  have bound : (a+c)/2 * (1/2-(a+c)) ≤ 1/50-δ/20-δ^2/18 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr H)
      (show 0 ≤ a+c+(2/5+δ/3)-1/2 by linarith)]
  apply h
  rcases le_total a c with h' | h'
  · refine ⟨a,0,c,0,1/2-(a+c),⟨ha,le_rfl⟩,⟨le_rfl,hb⟩,⟨hc,le_rfl⟩,
      ⟨le_rfl,hd⟩,⟨by linarith,by linarith⟩,by linarith,le_max_of_le_right ?_⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr hs.le)]
  · refine ⟨a,0,c,1/2-(a+c),0,⟨ha,le_rfl⟩,⟨le_rfl,hb⟩,⟨hc,le_rfl⟩,
      ⟨by linarith,by linarith⟩,⟨le_rfl,he⟩,by linarith,le_max_of_le_right ?_⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr hs.le)]

theorem pentagon (a b c d e : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (ht : a+b+c+d+e = 1) :
    let δ := max a (max b (max c (max d e))) - 1/5
    Fits a b c d e (max 0 (1/50-δ/20-δ^2/18)) := by
  let δ := max a (max b (max c (max d e))) - 1/5
  have hδ : 0 ≤ δ := by
    unfold δ
    rw [sub_nonneg]
    by_contra! h
    simp only [max_lt_iff] at h
    linarith
  by_contra h
  have h' := mt rotate h
  have h'' := mt rotate h'
  have h₃ := mt rotate h''
  have h₄ := mt rotate h₃
  have ac := small ha hb hc hd he (le_max_left _ _) h
  have bd := small hb hc hd he ha (le_max_left _ _) h'
  have ce := small hc hd he ha hb (le_max_left _ _) h''
  have da := small hd he ha hb hc (le_max_left _ _) h₃
  have eb := small he ha hb hc hd (le_max_left _ _) h₄
  have p := pair ha hb hc hd he hδ ht ac bd (by linarith) h
  have q := pair hb hc hd he ha hδ (by linarith) bd ce (by linarith) h'
  have r := pair hc hd he ha hb hδ (by linarith) ce da (by linarith) h''
  have s := pair hd he ha hb hc hδ (by linarith) da eb (by linarith) h₃
  have t := pair he ha hb hc hd hδ (by linarith) eb ac (by linarith) h₄
  have bad : max a (max b (max c (max d e))) < δ + 1/5 := by
    simp only [max_lt_iff]
    repeat' constructor
    all_goals linarith only [p,q,r,s,t,ht]
  unfold δ at bad
  linarith
end Sparse
