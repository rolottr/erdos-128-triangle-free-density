import Sparse.Campaign28.Pentagon

/-!
Extending a partial C5 coloring from an induced subgraph. Every defect
gets charged either to a core vertex with many missing neighbors or to
an exceptional vertex with few wrongly placed neighbors in the core.
-/
open Finset SimpleGraph
noncomputable section
namespace SparseHalf.Penta
open scoped Classical
variable {V : Type} [Fintype V] (G : SimpleGraph V) (R : Set V) (g : V → I)

lemma flip : ∀ a b, near a b ↔ near b a := by decide
lemma share : ∀ a b, ¬near a b → ∃ j, near a j ∧ near b j := by decide
lemma other : ∀ a b, ¬near a b → b = a ∨ b = a+2 ∨ b = a+3 := by decide
lemma extend : ∀ p : I → Bool, (∀ a b, p a = true → p b = true → ¬ near a b) →
    ∃ i, ∀ j, p j = true → near i j := by decide

def piece (i : I) := {x | x ∉ R ∧ g x = i}
def loss (x : V) := {y | y ∉ R ∧ near (g x) (g y) ∧ ¬G.Adj x y}
def live (x : V) := x ∉ R ∧ (loss G R g x).ncard < 24 * R.ncard
def seen (x : V) (i : I) := {y | live G R g y ∧ g y = i ∧ G.Adj x y}

variable (tf : G.CliqueFree 3)
omit [Fintype V] in
include tf in
lemma avoid {x y z : V} (h : G.Adj x y) (k : G.Adj x z) : ¬ G.Adj y z :=
  fun hyz => G.isIndepSet_neighborSet_of_triangleFree tf x h k hyz.ne hyz

include tf in
lemma extend_one (x : V) : ∃ i, ∀ j, ¬near i j → (seen G R g x j).ncard ≤ 24 * R.ncard := by
  let p := fun i => decide (24 * R.ncard < (seen G R g x i).ncard)
  have h (a b : I) (ha : p a = true) (hb : p b = true) (hab : near a b) : False := by
    have hu : 24 * R.ncard < (seen G R g x a).ncard := of_decide_eq_true ha
    have hv : 24 * R.ncard < (seen G R g x b).ncard := of_decide_eq_true hb
    obtain ⟨y,hy⟩ := Set.nonempty_of_ncard_ne_zero (show (seen G R g x a).ncard ≠ 0 by omega)
    have hsub : seen G R g x b ⊆ loss G R g y := by
      intro z hz
      exact ⟨hz.1.1,by rw [hy.2.1,hz.2.1]; exact hab,avoid G tf hy.2.2 hz.2.2⟩
    exact (Set.ncard_le_ncard hsub).not_gt (hy.1.2.trans hv)
  obtain ⟨i,hi⟩ := extend p h
  exact ⟨i,fun j hn => le_of_not_gt fun hj => hn (hi j (decide_eq_true hj))⟩

def Supported := ∀ x ∈ R, ∀ j, ¬near (g x) j → (seen G R g x j).ncard ≤ 24 * R.ncard

include tf in
theorem relabel : ∃ c : V → I, (∀ x ∉ R, c x = g x) ∧ Supported G R c := by
  choose q hq using extend_one G R g tf
  let c (x : V) := if x ∈ R then q x else g x
  have hc : ∀ x ∉ R, c x = g x := by intro x hx; simp [c,hx]
  have hl (x : V) (hx : x ∉ R) : loss G R c x = loss G R g x := by
    ext y
    by_cases hy : y ∈ R
    · simp [loss,hy]
    · simp [loss,hy,hc x hx,hc y hy]
  refine ⟨c,hc,?_⟩
  intro x hx j hn
  have hsub : seen G R c x j ⊆ seen G R g x j := by
    intro y hy
    exact ⟨⟨hy.1.1, by rw [← hl y hy.1.1]; exact hy.1.2⟩,
      (hc y hy.1.1).symm.trans hy.2.1,hy.2.2⟩
  exact (Set.ncard_le_ncard hsub).trans (hq x j (by simpa [c,hx] using hn))
def Clean := ∀ x ∉ R, ∀ y ∉ R, G.Adj x y → near (g x) (g y)

variable (clean : Clean G R g) (small : 10000 * R.ncard ≤ Fintype.card V)
    (wide : ∀ i, 19 * Fintype.card V ≤ 100 * (piece R g i).ncard)
    (support : Supported G R g)

include tf small wide in
lemma charge {x y : V} (he : G.Adj x y) (hn : ¬near (g x) (g y)) :
    1900 * R.ncard ≤ (loss G R g x).ncard + (loss G R g y).ncard := by
  obtain ⟨i,hi,hj⟩ := share _ _ hn
  have ha : piece R g i ⊆ loss G R g x ∪ loss G R g y := by
    intro z hz
    by_cases h : G.Adj x z
    · exact Or.inr ⟨hz.1,by rw [hz.2]; exact hj,avoid G tf he h⟩
    · exact Or.inl ⟨hz.1,by rw [hz.2]; exact hi,h⟩
  have := (Set.ncard_le_ncard ha).trans (Set.ncard_union_le _ _)
  have := wide i
  omega

def fee (x : V) := {y | G.Adj x y ∧ ¬near (g x) (g y) ∧
   ((y ∈ R ∧ 24 * R.ncard ≤ (loss G R g x).ncard) ∨ (x ∈ R ∧ live G R g y))}

include tf small wide clean in
lemma cover {x y : V} (he : G.Adj x y) (hn : ¬near (g x) (g y)) :
    y ∈ fee G R g x ∨ x ∈ fee G R g y := by
  have hc := charge G R g tf small wide he hn
  have hyx : ¬near (g y) (g x) := mt (flip _ _).mp hn
  by_cases hx : x ∈ R
  · by_cases hm : 24 * R.ncard ≤ (loss G R g y).ncard
    · exact Or.inr ⟨he.symm,hyx,Or.inl ⟨hx,hm⟩⟩
    by_cases hy : y ∈ R
    · exact Or.inl ⟨he,hn,Or.inl ⟨hy,by omega⟩⟩
    exact Or.inl ⟨he,hn,Or.inr ⟨hx,hy,by omega⟩⟩
  have hy : y ∈ R := by by_contra h; exact hn (clean x hx y h he)
  by_cases hm : 24 * R.ncard ≤ (loss G R g x).ncard
  · exact Or.inl ⟨he,hn,Or.inl ⟨hy,hm⟩⟩
  exact Or.inr ⟨he.symm,hyx,Or.inr ⟨hy,hx,by omega⟩⟩

include tf small wide support in
lemma price_fee (x : V) : 24 * (fee G R g x).ncard ≤ (loss G R g x).ncard := by
  by_cases h : (fee G R g x) ⊆ R
  · by_cases hh : 24 * R.ncard ≤ (loss G R g x).ncard
    · exact (Nat.mul_le_mul_left 24 (Set.ncard_le_ncard h)).trans hh
    have hz : fee G R g x = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro y hy
      rcases hy.2.2 with hm|hm
      · exact hh hm.2
      · exact hm.2.1 (h hy)
    simp [hz]
  obtain ⟨y,hy,hyr⟩ := Set.not_subset.mp h
  have hh := charge G R g tf small wide hy.1 hy.2.1
  obtain ⟨hx,hl⟩ := hy.2.2.resolve_left (fun h => hyr h.1)
  have hy' := hl.2
  let i := g x
  let A := seen G R g x i
  let B := seen G R g x (i+2)
  let C := seen G R g x (i+3)
  have hsub : fee G R g x ⊆ R ∪ (A ∪ (B ∪ C)) := by
    intro z hz
    rcases hz.2.2 with h|h
    · exact Or.inl h.1
    right
    rcases other _ _ hz.2.1 with h'|h'|h'
    · exact Or.inl ⟨h.2,h',hz.1⟩
    · exact Or.inr (Or.inl ⟨h.2,h',hz.1⟩)
    · exact Or.inr (Or.inr ⟨h.2,h',hz.1⟩)
  have ha : A.ncard ≤ 24 * R.ncard := support x hx i (by
    exact (show ∀ j, ¬near j j by decide) i)
  have hb : B.ncard ≤ 24 * R.ncard := support x hx (i+2) (by
    exact (show ∀ j, ¬near j (j+2) by decide) i)
  have hc : C.ncard ≤ 24 * R.ncard := support x hx (i+3) (by
    exact (show ∀ j, ¬near j (j+3) by decide) i)
  have := Set.ncard_le_ncard hsub
  have := Set.ncard_union_le R (A ∪ (B ∪ C))
  have := Set.ncard_union_le A (B ∪ C)
  have := Set.ncard_union_le B C
  omega

lemma sum_ind (p : V → Prop) [DecidablePred p] :
    (∑ x, if p x then 1 else 0 : ℕ) = {x | p x}.ncard := by
  rw [sum_boole, Set.ncard_eq_toFinset_card', Nat.cast_id]
  apply congrArg Finset.card
  ext
  simp

include tf small wide clean support in
lemma pay : 12 * (∑ x, ∑ y, bad G g x y) ≤ ∑ x, ∑ y, lost G g x y := by
  let f (x y : V) : ℕ := if y ∈ fee G R g x then 1 else 0
  have hfee (x : V) : ∑ y, f x y = (fee G R g x).ncard := sum_ind (fun y => y ∈ fee G R g x)
  have hp (x y : V) : bad G g x y ≤ f x y + f y x := by
    unfold bad f
    split
    · rename_i h
      rcases cover G R g tf clean small wide h.1 h.2 with he|he <;> simp [he]
    · omega
  have h₀ := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun y _ => hp x y
  simp only [sum_add_distrib] at h₀
  rw [sum_comm (f := fun x y => f y x)] at h₀
  simp only [hfee] at h₀
  have h₁ : 24 * (∑ x, (fee G R g x).ncard) ≤ ∑ x, ∑ y, lost G g x y := by
    rw [mul_sum]
    refine sum_le_sum fun x _ => (price_fee G R g tf small wide support x).trans ?_
    unfold lost
    rw [sum_ind]
    exact Set.ncard_le_ncard fun _ hy => hy.2
  omega

include tf clean small in
lemma sizes (hn : ¬Good G) (i : I) :
    19 * Fintype.card V ≤ 100 * (piece R g i).ncard ∧
      100 * {x | g x = i}.ncard ≤ 21 * Fintype.card V := by
  let t (j : I) := (piece R g j).ncard
  let n := Fintype.card V
  have pair (a b : I) (h : ¬near a b) (he : a ≠ b) : 5 * (t a + t b) < 2 * n := by
    have hu : G.IsIndepSet (piece R g a ∪ piece R g b) := by
      intro x hx y hy _ hxy
      have irr : ∀ j, ¬near j j := by decide
      have h' := mt (flip _ _).mp h
      rcases hx with hx|hx <;> rcases hy with hy|hy <;>
        have hh := clean x hx.1 y hy.1 hxy <;> rw [hx.2,hy.2] at hh
      · exact irr _ hh
      · exact h hh
      · exact h' hh
      · exact irr _ hh
    have hd : Disjoint (piece R g a) (piece R g b) :=
      Set.disjoint_left.mpr fun _ h₁ h₂ => he (h₁.2.symm.trans h₂.2)
    have hh : 5 * (piece R g a ∪ piece R g b).ncard < 2 * n :=
      lt_of_not_ge fun hge => hn (large_independent G tf _ hu hge)
    rwa [Set.ncard_union_eq hd] at hh
  have sumall : (∑ j, t j) + R.ncard = n := by
    have hm (j : I) : t j = ∑ x, if x ∉ R ∧ g x = j then 1 else 0 := (sum_ind _).symm
    simp_rw [hm]
    rw [sum_comm]
    have hh (x : V) : (∑ j : I, if x ∉ R ∧ g x = j then 1 else 0 : ℕ) =
        if x ∈ Rᶜ then 1 else 0 := by
      by_cases hx : x ∈ R <;> simp [hx]
    simp_rw [hh]
    rw [sum_ind]
    change Rᶜ.ncard + R.ncard = n
    rw [add_comm,Set.ncard_add_ncard_compl,Nat.card_eq_fintype_card]
  have low (j : I) : n ≤ 5 * t j + 5 * R.ncard := by
    have hh : (∑ k, t (j+k)) = ∑ k, t k := Equiv.sum_comp (Equiv.addLeft j) t
    rw [Fin.sum_univ_five,add_zero] at hh
    have := pair (j+1) (j+3) ((by decide : ∀ k : I, ¬near (k+1) (k+3)) j)
      ((by decide : ∀ k : I, k+1 ≠ k+3) j)
    have := pair (j+2) (j+4) ((by decide : ∀ k : I, ¬near (k+2) (k+4)) j)
      ((by decide : ∀ k : I, k+2 ≠ k+4) j)
    omega
  have hh : {x | g x = i} ⊆ piece R g i ∪ R := by
    intro x hx
    by_cases h : x ∈ R
    · exact Or.inr h
    · exact Or.inl ⟨h,hx⟩
  have hu : {x | g x = i}.ncard ≤ t i + R.ncard :=
    (Set.ncard_le_ncard hh).trans (Set.ncard_union_le _ _)
  have := pair i (i+2) ((by decide : ∀ k : I, ¬near k (k+2)) i)
    ((by decide : ∀ k : I, k ≠ k+2) i)
  have := low i
  have := low (i+2)
  change 19 * n ≤ 100 * t i ∧ 100 * {x | g x = i}.ncard ≤ 21 * n
  change 10000 * R.ncard ≤ n at small
  omega

include tf clean small in
theorem pentagon_core : Good G := by
  by_contra hn
  obtain ⟨c,hc,hs⟩ := relabel G R g tf
  have hclean : Clean G R c := by
    intro x hx y hy he
    rw [hc _ hx,hc _ hy]
    exact clean x hx y hy he
  have h := sizes G R c tf hclean small hn
  apply hn
  apply stability G c _ (pay G R c tf hclean small (fun i => (h i).1) hs)
  intro i
  rw [size_eq]
  have hsub : piece R c i ⊆ {x | c x = i} := fun _ hx => hx.2
  have hh := ((h i).1).trans (Nat.mul_le_mul_left 100 (Set.ncard_le_ncard hsub))
  exact ⟨by exact_mod_cast hh,by exact_mod_cast (h i).2⟩

end SparseHalf.Penta
