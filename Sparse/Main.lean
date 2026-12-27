import Sparse.Three
import Sparse.Envelope
import Sparse.Affine
import Sparse.Certificates
import Sparse.Tensor
import Sparse.Cuts
import Sparse.Pentagon

open SimpleGraph

namespace Sparse

def Restricted (P : ∀ {V : Type} [Fintype V], SimpleGraph V → Prop) : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), P G →
    (∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) → ¬ G.CliqueFree 3

def Region {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ f : V → Fin 4, (∀ i j, G.Adj i j → f i ≠ f j) ∧
    (75 * G.edgeSet.ncard ≤ 8 * Fintype.card V ^ 2 ∨
    (Balanced (c₁ ∘ f) ∧ Balanced (c₂ ∘ f) ∧ Balanced (c₃ ∘ f) ∧
      25 * G.edgeSet.ncard ≤ 3 * Fintype.card V ^ 2))

theorem restricted128 : Restricted (@Region) := by
  rintro V _ G ⟨f,hf,h|⟨a,b,c,h⟩⟩ hd _
  · exact (four G hd f hf).not_ge h
  · exact (balanced_four G hd f hf a b c).not_ge h

def Upstream128 : Prop :=
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      (∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
        50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) → ¬ G.CliqueFree 3

theorem reduction : Upstream128 ↔ Restricted (fun G => ¬ Region G) := by
  constructor
  · exact fun h V _ G _ => h V G
  intro h V _ G
  by_cases r : Region G
  · exact restricted128 V G r
  exact h V G r

theorem witness : Region (⊥ : SimpleGraph (Fin 4)) := by
  refine ⟨id, by simp, Or.inl ?_⟩
  simp


def Residual {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  ¬ Region G ∧ ∀ f : V → Bool,
    4 * (Fintype.card V : ℝ)^2 * crossing G f < 25 * (G.edgeSet.ncard : ℝ)^2

theorem cut_reduction : Upstream128 ↔ Restricted (@Residual) := by
  constructor
  · exact fun h V _ G _ => h V G
  intro h
  apply reduction.mpr
  intro V _ G hr hd
  exact h V G ⟨hr,max_cut G hd⟩ hd

def NearRegion {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ s t u : Set V, Three G s t u ∧ t.ncard ≤ s.ncard ∧ u.ncard ≤ t.ncard ∧ Near G s t u

theorem near128 : Restricted (@NearRegion) := by
  rintro V _ G ⟨s,t,u,h,ab,bc,er⟩
  exact near_three h ab bc er

theorem near_witness : NearRegion (⊥ : SimpleGraph (Fin 3)) := by
  refine ⟨{0},{1},{2},?_,by simp,by simp,?_⟩
  · constructor
    · simp [Free]
    · simp [Free]
    · simp [Free]
    · simp
    · simp
    · simp
    · intro i
      fin_cases i <;> simp
  · simp [Near,err,rowErr,density,E,rect,A,eps]

theorem remaining : Upstream128 ↔ Restricted (fun G => Residual G ∧ ¬ NearRegion G) := by
  constructor
  · exact fun h V _ G _ => h V G
  intro h
  apply cut_reduction.mpr
  intro V _ G hr
  by_cases hn : NearRegion G
  · exact near128 V G hn
  exact h V G ⟨hr,hn⟩

end Sparse
