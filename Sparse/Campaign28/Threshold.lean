import Sparse.Campaign28.Leaves
import Sparse.Campaign28.Gap

/-! Allow minimum degree below 3n/10 by charging 3/2 of the deficit to every directed difference. -/
open Finset SimpleGraph
noncomputable section
namespace SparseHalf.Threshold
open Dark Dark.Cycle SparseHalf.Dual
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} (h : Info G) (C : Cycle G)

include h in
lemma noTri {x y z : V} (hx : G.Adj x z) (hy : G.Adj y z) : ¬G.Adj x y :=
  fun he => G.isIndepSet_neighborSet_of_triangleFree h.tf z hx.symm hy.symm he.ne he

include h in
lemma mind (x : V) : 78 * Fintype.card V ≤ 10 * wt (G.Adj x) + 26 * h.slack := by
  rw [wt_card]
  change 78 * Fintype.card V ≤ 10 * (26 * (G.neighborSet x).ncard) + 26 * h.slack
  have := h.deg x
  omega

include h in
lemma gap (x y : V) (hne : ¬G.Adj x y) :
    20 * wt (fun v => G.Adj x v ∨ G.Adj y v) + 78 * h.slack <
    20 * wt (G.Adj x) + 104 * Fintype.card V := by
  rw [diff_eq, wt_card (fun v => G.Adj y v ∧ ¬G.Adj x v)]
  change 20 * (wt (G.Adj x) + 26 * (G.neighborSet y \ G.neighborSet x).ncard) + _ < _
  have := h.tilted y x (mt Adj.symm hne)
  omega

include h in
lemma common (x y : V) (hne : ¬G.Adj x y) :
    26 * Fintype.card V < 10 * cn G x y ∧
    20 * wt (G.Adj x) + 78 * h.slack < 20 * cn G x y + 104 * Fintype.card V := by
  unfold cn
  have := wt_union (G.Adj x) (G.Adj y)
  have := gap h x y hne
  have hh := gap h y x (mt Adj.symm hne)
  rw [show (fun v => G.Adj y v ∨ G.Adj x v) = (fun v => G.Adj x v ∨ G.Adj y v) by
        funext v; exact propext or_comm] at hh
  have := mind h x
  have := mind h y
  constructor <;> omega

include h in
lemma legal_pattern (x : V) : Dark.Cycle.legal (C.pattern x) := by
  intro i
  have hl : C.sees x i → ¬C.sees x (i+1) := fun hi hj => noTri h hi hj (C.edges i)
  simpa [pattern]

include h in
lemma many_dark : 0 < wt C.dark := by
  have hu := sum_lt_sum_of_nonempty (s := univ) univ_nonempty (fun i _ =>
    gap h _ _ (noTri h (C.edges i) (show G.Adj (C.v (i+2)) (C.v (i+1)) by
      rw [show i+2=i+1+1 from (show ∀ j : I, j+2=j+1+1 by decide) i]
      exact (C.edges (i+1)).symm)))
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul,smul_eq_mul,← mul_sum,← mul_sum] at hu
  have hb : (∑ _x : V, 26) + (∑ i, wt (G.Adj (C.v i))) ≤ wt C.dark +
      ∑ i, wt (fun v => G.Adj (C.v i) v ∨ G.Adj (C.v (i+2)) v) := by
    rw [wt_sum (fun i => G.Adj (C.v i)),
      wt_sum (fun i v => G.Adj (C.v i) v ∨ G.Adj (C.v (i+2)) v), wt,
      ← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro x _
    have ht := dark_bool _ (legal_pattern h C x)
    simp only [bit_pattern,bit_dark,bit_union] at ht
    omega
  rw [sum_const,card_univ,smul_eq_mul] at hb
  omega

include h in
lemma spill_bound (z : V) (hz : C.dark z) :
    20 * (wt (C.B z) + wt (C.Z z) + 3 * wt (G.Adj z)) + 390 * h.slack < 520 * Fintype.card V := by
  have hl : 5 * (20 * wt (G.Adj z) + 78 * h.slack) <
      20 * (∑ i, cn G z (C.v i)) + 520 * Fintype.card V := by
    have hh := sum_lt_sum_of_nonempty (s := univ) univ_nonempty
      (fun i _ => (common h z (C.v i) (fun he => hz i he.symm)).2)
    rw [sum_const,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
      smul_eq_mul,smul_eq_mul,← mul_sum] at hh
    omega
  have hu : (∑ i, cn G z (C.v i)) + wt (C.B z) + wt (C.Z z) ≤ 2 * wt (G.Adj z) := by
    unfold cn
    rw [wt_sum (fun i v => G.Adj z v ∧ G.Adj (C.v i) v), wt, wt, wt,
      ← sum_add_distrib, ← sum_add_distrib, mul_sum]
    apply sum_le_sum
    intro x _
    by_cases hx : G.Adj z x
    · have ht := spill_bool _ (legal_pattern h C x)
      simp only [bit_pattern, bit_spill, bit_dark] at ht
      simp only [B,Z,hx,true_and,show bit True = 1 by simp [bit]]
      omega
    · simp [hx,B,Z,bit]
  omega


include h in
lemma spill_small (z : V) (hz : C.dark z) : 10 * wt (C.B z) < 26 * Fintype.card V := by
  have := spill_bound h C z hz
  have := mind h z
  omega

include h in
lemma y_pos (z : V) (hz : C.dark z) (i : I) : 0 < wt (C.Y z i) := by
  have hc (j : I) := (common h z (C.v j) (fun he => hz j he.symm)).2
  have hm := mind h z
  have hh : cn G z (C.v (i+4)) + cn G z (C.v i) + cn G z (C.v (i+1)) ≤
      wt (G.Adj z) + wt (C.Y z i) := by
    unfold cn wt
    simp only [← sum_add_distrib]
    apply sum_le_sum
    intro x _
    by_cases hx : G.Adj (C.v i) x
    · have hl := noTri h (show G.Adj (C.v (i+4)) (C.v i) by simpa only [turn] using C.edges (i+4))
        hx.symm
      have hr := noTri h (C.edges i).symm hx.symm
      simp [bit,hl,hr,hx]
    · by_cases h1 : G.Adj (C.v (i+4)) x <;> by_cases h2 : G.Adj (C.v (i+1)) x <;>
        simp [Y,pair,Cycle.sees,bit,h1,h2,hx]
  have := hc (i+4)
  have := hc i
  have := hc (i+1)
  omega
include h in
lemma pair_adj {x y : V} {i j : I} (hx : C.pair x i) (hy : C.pair y j)
    (he : G.Adj x y) : j = i+1 ∨ j = i+4 := by
  have hidx : ∀ i j : I, j = i+1 ∨ j = i+4 ∨ j+1=i+1 ∨ j+4=i+1 ∨ j+1=i+4 := by decide
  rcases hidx i j with h1|h1|h1|h1|h1
  · exact Or.inl h1
  · exact Or.inr h1
  · exact (noTri h (show G.Adj (C.v (j+1)) x by rw [h1]; exact hx.2).symm hy.2.symm he).elim
  · exact (noTri h (show G.Adj (C.v (j+4)) x by rw [h1]; exact hx.2).symm hy.1.symm he).elim
  · exact (noTri h (show G.Adj (C.v (j+1)) x by rw [h1]; exact hx.1).symm hy.2.symm he).elim

include h in
lemma pair_only {x : V} {i : I} (hx : C.pair x i) {j : I} (hj : C.sees x j) :
    j = i+1 ∨ j = i+4 := by
  have he : ∀ i j : I, j=i+1 ∨ j=i+4 ∨ j=i ∨ j=i+1+1 ∨ j+1=i+4 := by decide
  rcases he i j with hh|hh|hh|hh|hh
  · exact Or.inl hh
  · exact Or.inr hh
  · subst j; exact (noTri h hj hx.2 (C.edges i)).elim
  · subst j; exact (noTri h hx.2 hj (C.edges (i+1))).elim
  · exact (noTri h hj hx.1 (by simpa only [hh] using C.edges j)).elim
include h in
set_option maxHeartbeats 1500000 in
lemma rigid_step {z z' x y : V} (hz : C.dark z) (hz' : C.dark z') (hne : ¬G.Adj z z')
    (hx : C.Y z 0 x) (hxn : ¬ G.Adj z' x)
    (hy : C.Y z' 1 y) (hyn : ¬ G.Adj z y) : False := by
  let f : J → V := ![C.v 0,C.v 1,C.v 2,C.v 3,C.v 4,z,z']
  have e0 : G.Adj (C.v 0) (C.v 1) := C.edges 0
  have a0 : ¬G.Adj (C.v 0) (C.v 2) :=
    noTri h (C.edges 0) (C.edges 1).symm
  have e1 : G.Adj (C.v 1) (C.v 2) := C.edges 1
  have a1 : ¬G.Adj (C.v 1) (C.v 3) :=
    noTri h (C.edges 1) (C.edges 2).symm
  have e2 : G.Adj (C.v 2) (C.v 3) := C.edges 2
  have a2 : ¬G.Adj (C.v 2) (C.v 4) :=
    noTri h (C.edges 2) (C.edges 3).symm
  have e3 : G.Adj (C.v 3) (C.v 4) := C.edges 3
  have a3 : ¬G.Adj (C.v 3) (C.v 0) :=
    noTri h (C.edges 3) (C.edges 4).symm
  have e4 : G.Adj (C.v 4) (C.v 0) := C.edges 4
  have a4 : ¬G.Adj (C.v 4) (C.v 1) :=
    noTri h (C.edges 4) (C.edges 0).symm
  have hf : Frame G f := by
    refine ⟨h,fun v => ?_,fun i j hn => ?_⟩
    · have hp (i j : J) (he : G.Adj (f i) (f j)) :
          (view G f v i && view G f v j) = false := by
        apply Bool.eq_false_iff.mpr
        intro ht
        rw [Bool.and_eq_true,SparseHalf.Dual.sees,SparseHalf.Dual.sees] at ht
        exact noTri h ht.1 ht.2 he
      simp only [SparseHalf.Dual.legal,hp 0 1 e0,hp 1 2 e1,hp 2 3 e2,hp 3 4 e3,hp 4 0 e4,
        Bool.false_or,Bool.not_false]
    fin_cases i <;> fin_cases j
    · exact G.loopless.irrefl _
    · exact False.elim <| (by decide : allowed 0 1 ≠ true) hn
    · exact a0
    · exact mt Adj.symm a3
    · exact False.elim <| (by decide : allowed 0 4 ≠ true) hn
    · exact hz 0
    · exact hz' 0
    · exact False.elim <| (by decide : allowed 1 0 ≠ true) hn
    · exact G.loopless.irrefl _
    · exact False.elim <| (by decide : allowed 1 2 ≠ true) hn
    · exact a1
    · exact mt Adj.symm a4
    · exact hz 1
    · exact hz' 1
    · exact mt Adj.symm a0
    · exact False.elim <| (by decide : allowed 2 1 ≠ true) hn
    · exact G.loopless.irrefl _
    · exact False.elim <| (by decide : allowed 2 3 ≠ true) hn
    · exact a2
    · exact hz 2
    · exact hz' 2
    · exact a3
    · exact mt Adj.symm a1
    · exact False.elim <| (by decide : allowed 3 2 ≠ true) hn
    · exact G.loopless.irrefl _
    · exact False.elim <| (by decide : allowed 3 4 ≠ true) hn
    · exact hz 3
    · exact hz' 3
    · exact False.elim <| (by decide : allowed 4 0 ≠ true) hn
    · exact a4
    · exact mt Adj.symm a2
    · exact False.elim <| (by decide : allowed 4 3 ≠ true) hn
    · exact G.loopless.irrefl _
    · exact hz 4
    · exact hz' 4
    · exact mt Adj.symm (hz 0)
    · exact mt Adj.symm (hz 1)
    · exact mt Adj.symm (hz 2)
    · exact mt Adj.symm (hz 3)
    · exact mt Adj.symm (hz 4)
    · exact G.loopless.irrefl _
    · exact hne
    · exact mt Adj.symm (hz' 0)
    · exact mt Adj.symm (hz' 1)
    · exact mt Adj.symm (hz' 2)
    · exact mt Adj.symm (hz' 3)
    · exact mt Adj.symm (hz' 4)
    · exact mt Adj.symm (hne)
    · exact G.loopless.irrefl _
  have xonly (i : I) (hn : i ≠ 1) (hm : i ≠ 4) : ¬G.Adj (C.v i) x := by
    intro he
    exact hm ((pair_only h C hx.2 he).resolve_left hn)
  have yonly (i : I) (hn : i ≠ 2) (hm : i ≠ 0) : ¬G.Adj (C.v i) y := by
    intro he
    exact hm ((pair_only h C hy.2 he).resolve_left hn)
  apply impossible hf
  · refine ⟨x,?_⟩
    funext j
    fin_cases j
    · exact Bool.eq_false_iff.mpr (mt (SparseHalf.Dual.sees G f x 0).mp (xonly 0 (by decide) (by decide)))
    · exact (SparseHalf.Dual.sees G f x 1).mpr (hx.2.2)
    · exact Bool.eq_false_iff.mpr (mt (SparseHalf.Dual.sees G f x 2).mp (xonly 2 (by decide) (by decide)))
    · exact Bool.eq_false_iff.mpr (mt (SparseHalf.Dual.sees G f x 3).mp (xonly 3 (by decide) (by decide)))
    · exact (SparseHalf.Dual.sees G f x 4).mpr (hx.2.1)
    · exact (SparseHalf.Dual.sees G f x 5).mpr (hx.1)
    · exact Bool.eq_false_iff.mpr (mt (SparseHalf.Dual.sees G f x 6).mp (hxn))
  · refine ⟨y,?_⟩
    funext j
    fin_cases j
    · exact (SparseHalf.Dual.sees G f y 0).mpr (hy.2.1)
    · exact Bool.eq_false_iff.mpr (mt (SparseHalf.Dual.sees G f y 1).mp (yonly 1 (by decide) (by decide)))
    · exact (SparseHalf.Dual.sees G f y 2).mpr (hy.2.2)
    · exact Bool.eq_false_iff.mpr (mt (SparseHalf.Dual.sees G f y 3).mp (yonly 3 (by decide) (by decide)))
    · exact Bool.eq_false_iff.mpr (mt (SparseHalf.Dual.sees G f y 4).mp (yonly 4 (by decide) (by decide)))
    · exact Bool.eq_false_iff.mpr (mt (SparseHalf.Dual.sees G f y 5).mp (hyn))
    · exact (SparseHalf.Dual.sees G f y 6).mpr (hy.1)

include h in
lemma rotated {z z' x y : V} (hz : C.dark z) (hz' : C.dark z') (hne : ¬G.Adj z z') (i : I)
    (hx : C.Y z i x) (hxn : ¬ G.Adj z' x)
    (hy : C.Y z' (i+1) y) (hyn : ¬ G.Adj z y) : False := by
  let D : Cycle G := ⟨fun j => C.v (i+j), fun j => by
    rw [← add_assoc]
    exact C.edges _⟩
  have hpx : D.Y z 0 x := by simpa [D,Y,pair,Cycle.sees,← add_assoc] using hx
  have hpy : D.Y z' 1 y := by
    simp only [D,Y,pair,Cycle.sees,← add_assoc] at hy ⊢
    exact hy
  exact rigid_step h D (fun j => hz _) (fun j => hz' _) hne hpx hxn hpy hyn

include h in
lemma shared {z z' : V} (hz : C.dark z) (hz' : C.dark z') (hne : ¬G.Adj z z') (i : I) (x : V)
    (hx : C.Y z' i x) : G.Adj z x := by
  by_contra hn
  have hh : cn G z x ≤ wt (C.B z) := by
    refine wt_mono fun y hy => ⟨hy.1,fun j hj => ?_⟩
    have hyn : ¬ G.Adj z' y := noTri h hx.1 hy.2.symm
    rcases pair_adj h C hx.2 hj hy.2 with he | he
    · exact rotated h C hz' hz (mt Adj.symm hne) i hx hn ⟨hy.1,he ▸ hj⟩ hyn
    · have he' : j+1=i := by rw [he,turn]
      exact rotated h C hz hz' hne j ⟨hy.1,hj⟩ hyn (by rw [he']; exact hx) hn
  have := spill_small h C z hz
  have := (common h z x hn).1
  omega

include h in
lemma shared_all {z z' : V} (hz : C.dark z) (hz' : C.dark z') (hne : ¬G.Adj z z') (x : V)
    (hx : G.Adj z' x) : G.Adj z x := by
  by_contra hn
  have hh : cn G z x ≤ wt (C.B z) := by
    refine wt_mono fun w hw => ⟨hw.1,fun i hi => ?_⟩
    exact noTri h hx hw.2.symm (shared h C hz' hz (mt Adj.symm hne) i w ⟨hw.1,hi⟩)
  have := spill_small h C z hz
  have := (common h z x hn).1
  omega

include h in
lemma twins_of_nonadj {z z' : V} (hz : C.dark z) (hz' : C.dark z') (hne : ¬G.Adj z z') :
    G.Adj z = G.Adj z' := by
  funext x
  exact propext ⟨shared_all h C hz' hz (mt Adj.symm hne) x, shared_all h C hz hz' hne x⟩


include h in
theorem twins {z z' : V} (hz : C.dark z) (hz' : C.dark z') :
    G.Adj z = G.Adj z' := by
  by_cases hn : ¬G.Adj z z'
  · exact twins_of_nonadj h C hz hz' hn
  have he := not_not.mp hn
  choose y hy using (fun j => wt_pos (y_pos h C z hz j))
  let p (i : I) := i = 1 ∨ i = 4
  let D := C.substitute y (fun j => (hy j).2) p (by unfold p; decide)
  have hy0 : D.dark (y 0) := by
    intro i hi
    simp only [Cycle.sees, D,substitute] at hi
    split at hi
    · exact noTri h (hy _).1.symm (hy _).1.symm hi
    · rename_i hnot
      exact hnot (pair_only h C (hy 0).2 hi)
  have hz0 : D.dark z' := by
    intro i hi
    simp only [Cycle.sees, D,substitute] at hi
    split at hi
    · exact noTri h (hy _).1.symm he.symm hi
    · exact hz' i hi
  have heq := twins_of_nonadj h D hy0 hz0 (noTri h (hy 0).1.symm he.symm)
  have hxy : G.Adj (y 0) (C.v 1) := (hy 0).2.2.symm
  rw [heq] at hxy
  exact (hz' 1 hxy.symm).elim

end SparseHalf.Threshold
