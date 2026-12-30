import Sparse.Campaign28.Balance

/-!
Directed differences of nonadjacent neighborhoods allow unions above
half the graph order.
-/
open Finset SimpleGraph
noncomputable section
namespace SparseHalf.Dark
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} (h : Regime G) (Q : Copy G)

def oriented : List Row :=
  [(1,0,3),(1,0,5),(1,0,6),(1,0,7),(1,0,9),
   (1,0,10),(1,0,11),(1,0,12),(1,0,13),(1,0,14),
   (1,1,6),(1,1,7),(1,1,10),(1,1,11),(1,1,12),
   (1,1,13),(1,2,5),(1,2,7),(1,2,9),(1,2,11),
   (1,2,12),(1,2,14),(1,4,3),(1,8,3),(1,15,3),
   (1,4,7),(1,4,9),(1,4,10),(1,4,13),(1,4,14),
   (1,8,5),(1,15,5),(1,8,6),(1,15,6),(1,8,11),
   (1,8,13),(1,8,14),(1,15,9),(1,15,10),(1,15,12)]

def diff (a b s : Site) := (link a s && !link b s).toNat
lemma oriented_ok : oriented.all check = true := by decide
lemma oriented_mass : (oriented.map Prod.fst).sum = 40 := by decide
set_option maxHeartbeats 2000000 in
lemma oriented_score : ∀ s, score diff oriented s = 6 + 24 * (if s = 0 then 1 else 0) := by decide

lemma diff_eq (p q : V → Prop) :
    wt (fun v => p v ∨ q v) = wt p + wt (fun v => q v ∧ ¬ p v) := by
  simp only [wt, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hp : p i <;> by_cases hq : q i <;> simp [bit,hp,hq]

include h Q in
lemma Copy.small (c : V → Site) (hc : ∀ x, G.Adj x = G.Adj (Q.f (c x))) (i : Site) :
    156 * (cell c i).ncard ≤ 11 * Fintype.card V := by
  have hu := Q.observation h.tf c hc i diff (fun p q => p ∧ ¬q) (5 * Fintype.card V) (by
    intro a b t
    unfold diff bit
    cases link a t <;> cases link b t <;> simp) (by
      intro x y he hn
      have hh := h.gap y x he.symm (mt Adj.symm hn)
      rw [diff_eq] at hh
      omega)
  have hb := score_sum diff (fun x => plus i (c x)) _ hu oriented oriented_ok
  simp only [oriented_score, plus_zero, oriented_mass, ← mul_sum, sum_add_distrib, sum_const,
    card_univ, smul_eq_mul] at hb
  unfold cell
  rw [← size_sum]
  omega

lemma matched : ∀ i j, keep i = keep j → link i j = true → j = plus 8 i := by decide

include h Q in
theorem Copy.sparse :
    ∃ s : Set V, 2 * s.ncard + 1 ≥ Fintype.card V ∧
      624 * (G.induce s).edgeSet.ncard ≤ 11 * Fintype.card V ^ 2 := by
  choose c hc using (Q.complete h)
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
  have hd : ∀ x ∈ s, deg G (mark s) x ≤ 11 * (Fintype.card V : ℝ) / 156 := by
    intro x hx
    rw [mark_deg, mass_mark, le_div_iff₀ (by norm_num), mul_comm]
    have hsub : G.neighborSet x ∩ s ⊆ cell c (plus 8 (c x)) := by
      intro y hy
      have he : G.Adj x y := hy.1
      rw [hc x, G.adj_comm, hc y, G.adj_comm, Q.iff_link h] at he
      exact matched _ _ ((hs' x hx).trans (hs' y hy.2).symm) he
    have := (Nat.mul_le_mul_left 156 (Set.ncard_le_ncard hsub)).trans (Q.small h c hc _)
    exact_mod_cast this
  have hf := form_bound G s (mark s) _ hd
  rw [mark_form, mass_mark] at hf
  have hsize : 2 * (s.ncard : ℝ) ≤ Fintype.card V := by
    exact_mod_cast (show 2 * s.ncard ≤ Fintype.card V by omega)
  refine ⟨s,by omega,?_⟩
  have hh : 624 * ((G.induce s).edgeSet.ncard : ℝ) ≤ 11 * (Fintype.card V : ℝ)^2 := by
    linarith [mul_le_mul_of_nonneg_right hsize (Nat.cast_nonneg (α := ℝ) (Fintype.card V))]
  exact_mod_cast hh

theorem directed_gap (tf : G.CliqueFree 3)
    (gap : ∀ x y, x ≠ y → ¬G.Adj x y →
      26 * (G.neighborSet y \ G.neighborSet x).ncard < 5 * Fintype.card V)
    (mind : ∀ x, 4 * Fintype.card V < 13 * (G.neighborSet x).ncard) :
    ∃ s : Set V, 2 * s.ncard + 1 ≥ Fintype.card V ∧
      624 * (G.induce s).edgeSet.ncard ≤ 11 * Fintype.card V ^ 2 := by
  have h : Regime G := by
    refine ⟨tf,fun x => ?_,fun x y hxy hn => ?_⟩
    · rw [wt_card]
      change 8 * Fintype.card V < 26 * (G.neighborSet x).ncard
      have := mind x
      omega
    · rw [diff_eq, Nat.add_lt_add_iff_left, wt_card]
      exact gap x y hxy hn
  by_cases hn : Nonempty (Cycle G)
  · obtain ⟨Q⟩ := extract h hn.some
    exact Q.sparse h
  · obtain ⟨s,hs,he⟩ := no_cycle h hn
    exact ⟨s,by omega,by omega⟩

end SparseHalf.Dark
