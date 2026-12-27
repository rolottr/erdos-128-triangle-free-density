import Sparse.Rounding

namespace Sparse

open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] (G : SimpleGraph V)

lemma plus (x y z : V → ℝ) :
    B G (fun i => x i + y i) z = B G x z + B G y z := by
  simp only [B, mul_add, add_mul, sum_add_distrib]

lemma independent (s : Set V) (hs : ∀ i ∈ s, ∀ j ∈ s, ¬ G.Adj i j)
    (f : V → ℝ) : B G (fun i => ind s i * f i) (fun i => ind s i * f i) = 0 := by
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro j _
  by_cases hi : i ∈ s
  · by_cases hj : j ∈ s
    · simp [A,hs i hi j hj]
    simp [ind,hj]
  simp [ind,hi]

lemma cross (s t : Set V) (f : V → ℝ) :
    B G (fun i => ind s i * f i) (ind t) =
      ∑ i : s, f i * dotAt G (ind t) i := by
  rw [← sum_subtype (univ.filter (· ∈ s)) (by simp : ∀ i, i ∈ univ.filter (· ∈ s) ↔ i ∈ s) (fun i => f i * dotAt G (ind t) i),
    sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases h : i ∈ s
  · simp only [ind, h, ↓reduceIte, one_mul, dotAt, mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  simp [ind,h]

lemma fill (hd : Dense G) (s t : Set V) (hs : ∀ i ∈ s, ∀ j ∈ s, ¬ G.Adj i j)
    (ht : ∀ i ∈ t, ∀ j ∈ t, ¬ G.Adj i j) (dis : ∀ i ∈ s, i ∉ t)
    (f : V → ℝ) (hf : ∀ i ∈ s, f i ∈ Set.Icc (0:ℝ) 1)
    (hm : 2 * ((t.ncard : ℝ) + ∑ i : s, f i) = Fintype.card V) :
    (Fintype.card V : ℝ)^2 < 50 * ∑ i : s, f i * dotAt G (ind t) i := by
  let x := fun i => ind s i * f i
  have hx : ∑ i, x i = ∑ i : s, f i := by
    rw [← sum_subtype (univ.filter (· ∈ s)) (by simp : ∀ i, i ∈ univ.filter (· ∈ s) ↔ i ∈ s),
      sum_filter]
    simp [x,ind,ite_mul]
  have ok (i : V) : ind t i + x i ∈ Set.Icc (0:ℝ) 1 := by
    by_cases h : i ∈ s
    · simpa [x,ind,h,dis i h] using hf i h
    by_cases e : i ∈ t <;> simp [x,ind,h,e]
  have bound := lower G hd _ ok (by rw [sum_add_distrib, hx, mass]; exact hm)
  have no : B G (ind t) (ind t) = 0 := by simpa using independent G t ht (fun _ => 1)
  have xx : B G x x = 0 := independent G s hs f
  rw [plus, symB G (ind t), plus, symB G x (fun i => ind t i + x i), plus, no, xx, symB G (ind t) x] at bound
  have cx : B G x (ind t) = ∑ i : s, f i * dotAt G (ind t) i := cross G s t f
  linarith only [bound,cx]

def Moments (s t : Set V) (h v : ℝ) : Prop :=
  (∑ i : s, dotAt G (ind t) i) = s.ncard * h ∧
  (∑ i : s, (dotAt G (ind t) i - h)^2) = s.ncard * v

theorem affine (hd : Dense G) (s t : Set V) (hs : ∀ i ∈ s, ∀ j ∈ s, ¬ G.Adj i j)
    (ht : ∀ i ∈ t, ∀ j ∈ t, ¬ G.Adj i j) (dis : ∀ i ∈ s, i ∉ t)
    (h v l k : ℝ) (hm : Moments G s t h v) (ha : 0 < (s.ncard : ℝ))
    (hl : 2*(t.ncard+l) = Fintype.card V) (hk : 0 ≤ k)
    (left : k*(t.ncard-h) ≤ l) (right : l+k*h ≤ s.ncard) :
    (Fintype.card V : ℝ)^2 < 50 * (l*h-k*v) := by
  let p := dotAt G (ind t)
  let f := fun i => (l - k*(p i-h))/(s.ncard : ℝ)
  have hb (i : V) : p i ∈ Set.Icc (0:ℝ) (t.ncard : ℝ) := by
    rw [← mass]
    constructor
    · apply sum_nonneg
      intro j _
      unfold A ind
      split_ifs <;> norm_num
    apply sum_le_sum
    intro j _
    unfold A ind
    split_ifs <;> norm_num
  have hf (i : V) (_ : i ∈ s) : f i ∈ Set.Icc (0:ℝ) 1 := by
    exact ⟨div_nonneg (by linarith [mul_le_mul_of_nonneg_left (hb i).2 hk]) ha.le,
      (div_le_one ha).mpr (by linarith [mul_nonneg hk (hb i).1])⟩
  have sz : (Fintype.card s : ℝ) = s.ncard := by simp [Set.ncard_eq_toFinset_card']
  have center : ∑ i : s, (p i-h) = 0 := by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, sz]
    exact sub_eq_zero.mpr hm.1
  have sd (g : s → ℝ) (u : ℝ) : (∑ i, g i) / u = ∑ i, g i / u := by simp [div_eq_mul_inv, sum_mul]
  have fs : ∑ i : s, f i = l := by
    unfold f
    rw [← sd, sum_sub_distrib, ← mul_sum, center, sum_const, card_univ, nsmul_eq_mul, sz]
    field_simp
    ring
  have key (i : s) : f i * p i = (l * p i - k*((p i-h)^2 + h*(p i-h))) / s.ncard := by
    unfold f
    ring
  have cost : ∑ i : s, f i * p i = l*h-k*v := by
    simp_rw [key]
    rw [← sd, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, ← mul_sum, center,
      show ∑ i : s, p i = s.ncard * h from hm.1,
      show ∑ i : s, (p i-h)^2 = s.ncard * v from hm.2]
    field_simp
    ring
  rw [← cost]
  exact fill G hd s t hs ht dis f hf (by rw [fs]; exact hl)

end
end Sparse
