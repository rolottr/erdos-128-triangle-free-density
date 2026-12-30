import Sparse.Campaign28.Rigidity

/-!
Directed differences strictly below one fifth. The parity classes in
the Clebsch graph induce matchings. A short integral certificate bounds
the combined size of the two cells incident to any matching edge.
-/
open Finset SimpleGraph
noncomputable section
namespace SparseHalf.Threshold
open Dark Dark.Cycle SparseHalf.Dual
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} (h : Info G) (Q : Copy G)

def paired : List Row :=
  [(4,0,6),(4,0,14),(1,1,6),(1,1,7),(3,1,10),(1,2,11),
   (1,4,7),(3,4,10),(4,8,13),(3,10,6),(3,12,11)]

lemma pair_ok : paired.all check = true := by decide
lemma pair_mass : (paired.map Prod.fst).sum = 28 := by decide
lemma pair_score : ∀ s, score diff paired s =
    4 + 10 * (if s = 0 then 1 else 0) + 10 * (if s = 8 then 1 else 0) := by decide

lemma plus_eight : ∀ i j, plus i j = 8 ↔ j = plus 8 i := by decide

include h Q in
lemma pair_size (c : V → Site) (hc : ∀ x, G.Adj x = G.Adj (Q.f (c x))) (i : Site) :
    25 * ((cell c i).ncard + (cell c (plus 8 i)).ncard) ≤ 4 * Fintype.card V := by
  have hu := Q.observation h.tf c hc i diff (fun p q => p ∧ ¬q) (26 * Fintype.card V / 5) (by
    intro a b t
    unfold diff bit
    cases link a t <;> cases link b t <;> simp) (by
      intro x y _ hn
      rw [wt_card]
      change 26 * (G.neighborSet x \ G.neighborSet y).ncard ≤ _
      have := h.gap x y hn
      omega)
  have hb := score_sum diff (fun x => plus i (c x)) _ hu paired pair_ok
  simp only [pair_score, plus_zero, plus_eight, pair_mass, ← mul_sum, sum_add_distrib,
    sum_const,card_univ, smul_eq_mul] at hb
  unfold cell
  rw [← size_sum,← size_sum]
  omega

lemma degree_pair (s : Set V)
    (hs : 2 * s.ncard ≤ Fintype.card V)
    (hd : ∀ x ∈ s, ∀ y ∈ s, G.Adj x y →
      25 * ((G.neighborSet x ∩ s).ncard + (G.neighborSet y ∩ s).ncard) ≤ 4 * Fintype.card V) :
    50 * (G.induce s).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  let d := deg G (mark s)
  let m := mark s
  let n : ℝ := Fintype.card V
  let k := 2 * n / 25
  let z := fun x => m x * d x
  have hh : form G z m + form G m z ≤ 2*k * form G m m := by
    simp only [form_eq, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    by_cases hx : x ∈ s
    · by_cases hy : y ∈ s
      · by_cases he : G.Adj x y
        · have hb : 25 * (d x + d y) ≤ 4 * n := by
            unfold d n
            rw [mark_deg,mark_deg,mass_mark,mass_mark]
            exact_mod_cast hd x hx y hy he
          simp [z,m,mark,adj,hx,hy,he]
          unfold k
          linarith
        · simp [adj,he]
      · simp [z,m,mark,hy]
    · simp [z,m,mark,hx]
  rw [form_swap G m z] at hh
  have ha : 0 ≤ form G z m - 2*k*form G m m + k^2*mass m := by
    simp only [form, mass, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_nonneg
    intro x _
    change 0 ≤ m x * d x * d x - 2*k * (m x * d x) + k^2 * m x
    linarith only [mul_nonneg (show 0 ≤ m x from (mark_range s x).1) (sq_nonneg (d x - k))]
  have hh' : form G m m ≤ k * mass m := by
    by_cases hk : 0 < k
    · exact le_of_mul_le_mul_left (by linarith) hk
    have hn : n = 0 := by unfold k at hk; linarith [show 0 ≤ n from Nat.cast_nonneg _]
    have hz : Fintype.card V = 0 := by unfold n at hn; exact_mod_cast hn
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp hz
    simp [form,mass]
  unfold m at hh'
  rw [mark_form,mass_mark] at hh'
  have hs' : 2 * (s.ncard : ℝ) ≤ n := by unfold n; exact_mod_cast hs
  have htarget : 50 * ((G.induce s).edgeSet.ncard : ℝ) ≤ n^2 := by
    unfold k at hh'
    linarith [mul_le_mul_of_nonneg_right hs' (show 0 ≤ n from Nat.cast_nonneg _)]
  unfold n at htarget
  exact_mod_cast htarget

include h Q in
lemma balanced_cut : Good G := by
  choose c hc using complete h Q
  let side := fun b => {x | keep (c x) = b}
  have large : ∃ b, Fintype.card V / 2 ≤ (side b).ncard := by
    have hh := Set.ncard_add_ncard_compl (side true)
    have hflip : (side true)ᶜ = side false := by ext x; simp [side]
    rw [hflip,Nat.card_eq_fintype_card] at hh
    by_cases h₀ : Fintype.card V / 2 ≤ (side true).ncard
    · exact ⟨true,h₀⟩
    · exact ⟨false,by omega⟩
  obtain ⟨b,hb⟩ := large
  rw [Set.ncard_eq_toFinset_card'] at hb
  obtain ⟨t,ht,htc⟩ := Finset.exists_subset_card_eq hb
  let s : Set V := t
  have hs : s.ncard = Fintype.card V / 2 := by
    rw [show s = ↑t by rfl, Set.ncard_coe_finset, htc]
  have hs' (i : V) (hi : i ∈ s) : keep (c i) = b := by
    exact (Set.mem_toFinset.mp (ht hi) : i ∈ side b)

  refine ⟨s,by omega,degree_pair s (by omega) ?_⟩
  have adj_cell (x : V) (hx : x ∈ s) (y : V) (hy : y ∈ s) (he : G.Adj x y) :
      c y = plus 8 (c x) := by
    rw [hc x, G.adj_comm, hc y, G.adj_comm, Q.exact_link h.tf] at he
    exact matched _ _ ((hs' x hx).trans (hs' y hy).symm) he
  have sub (x : V) (hx : x ∈ s) : G.neighborSet x ∩ s ⊆ cell c (plus 8 (c x)) :=
    fun y hy => adj_cell x hx y hy.2 hy.1
  intro x hx y hy he
  have h₁ := Set.ncard_le_ncard (sub x hx)
  have h₂ := Set.ncard_le_ncard (sub y hy)
  rw [adj_cell x hx y hy he,cancel] at h₂
  have := pair_size h Q c hc (c x)
  omega

/-- Trading a deficit below Petersen degree against smaller differences.
It suffices that every directed difference g between nonneighbors satisfies
5g < n and 4g + n < 6δ, with δ the minimum degree. -/
theorem tradeoff (tf : G.CliqueFree 3) (δ : ℕ)
    (hd : ∀ x, δ ≤ (G.neighborSet x).ncard)
    (hu : ∀ x y, ¬G.Adj x y →
      let g := (G.neighborSet x \ G.neighborSet y).ncard
      5*g < Fintype.card V ∧ 4*g + Fintype.card V < 6*δ) : Good G := by
  have hi : Info G := by
    refine ⟨tf,3 * Fintype.card V - 10 * δ,fun x => ?_,fun x y hn => ?_⟩
    · have := hd x
      omega
    · obtain ⟨h₁,h₂⟩ := hu x y hn
      omega
  by_cases hc : Nonempty (Cycle G)
  · obtain ⟨Q⟩ := extract hi hc.some
    exact balanced_cut hi Q
  · obtain ⟨s,hs,he⟩ := bipartite tf (fun x y hn => by have := (common hi x y hn).1; omega) hc
    exact ⟨s,by omega,by omega⟩

theorem directed (tf : G.CliqueFree 3)
    (hu : ∀ x y, x ≠ y → ¬G.Adj x y →
      5 * (G.neighborSet x \ G.neighborSet y).ncard < Fintype.card V)
    (hd : ∀ x, 3 * Fintype.card V < 10 * (G.neighborSet x).ncard) :
    ∃ s : Set V, 2 * s.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce s).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  have hi : Info G := by
    refine Info.of_bound tf hd (fun x y hn => ?_)
    by_cases he : x = y
    · subst y
      simpa using Fintype.card_pos_iff.mpr (Nonempty.intro x)
    exact hu _ _ he hn
  by_cases hc : Nonempty (Cycle G)
  · obtain ⟨Q⟩ := extract hi hc.some
    exact balanced_cut hi Q
  · obtain ⟨s,hs,he⟩ := bipartite tf (fun x y hn => by have := (common hi x y hn).1; omega) hc
    exact ⟨s,by omega,by omega⟩

end SparseHalf.Threshold
