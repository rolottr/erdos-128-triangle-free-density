import Sparse.Envelope

namespace Sparse

open Finset
noncomputable section
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

def E (f : X → ℝ) : ℝ := (∑ x, f x) * (Fintype.card X : ℝ)⁻¹

lemma E_mono {f g : X → ℝ} (h : ∀ i, f i ≤ g i) : E f ≤ E g :=
  mul_le_mul_of_nonneg_right (sum_le_sum (fun i _ => h i)) (by positivity)

lemma E_add (f g : X → ℝ) : E (fun x => f x + g x) = E f + E g := by
  simp [E,sum_add_distrib,add_mul]

lemma E_sub (f g : X → ℝ) : E (fun x => f x - g x) = E f - E g := by
  simp [E,sum_sub_distrib,sub_mul]

lemma E_mul (c : ℝ) (f : X → ℝ) : E (fun x => c * f x) = c * E f := by
  simp [E,← mul_sum,mul_assoc]

lemma E_mul' (f : X → ℝ) (c : ℝ) : E (fun x => f x * c) = E f * c := by
  simp [E,← sum_mul,mul_right_comm]

lemma E_swap (f : X → Y → ℝ) :
    E (fun i => E (f i)) = E (fun j => E (fun i => f i j)) := by
  unfold E
  simp only [← sum_mul]
  rw [sum_comm]
  ring

lemma E_sum [Nonempty X] (f : X → ℝ) : ∑ i, f i = Fintype.card X * E f := by
  have hp : (Fintype.card X : ℝ) ≠ 0 := by positivity
  unfold E
  field_simp

lemma E_const [Nonempty X] (c : ℝ) : E (fun _ : X => c) = c := by
  have hp : (Fintype.card X : ℝ) ≠ 0 := by positivity
  simp [E]
  field_simp

lemma E_nonneg {f : X → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ E f :=
  mul_nonneg (sum_nonneg (fun i _ => h i)) (by positivity)

lemma E_le [Nonempty X] {f : X → ℝ} {a : ℝ} (h : ∀ x, f x ≤ a) : E f ≤ a :=
  (E_mono h).trans_eq (E_const a)

lemma E_abs [Nonempty X] (f : X → ℝ) : |E f| ≤ E (fun x => |f x|) := by
  have h := E_mono (fun x => neg_le_abs (f x))
  simp only [show (fun x => -f x) = fun x => (0:ℝ)-f x by simp, E_sub,E_const,zero_sub] at h
  exact abs_le.mpr ⟨neg_le.mp h, E_mono (fun x => le_abs_self (f x))⟩

def rowErr (M : X → Y → ℝ) (p : ℝ) := E fun x => |E (M x)-p|
def err (M : X → Y → ℝ) (p : ℝ) := rowErr M p + rowErr (fun j i => M i j) p

def common (M : X → Y → ℝ) (x u : X) := E (fun j => M x j * M u j)
def mixed (M : X → Y → ℝ) (N : X → Z → ℝ) (j : Y) (k : Z) :=
  E (fun x => M x j * N x k)

lemma gram (M : X → Y → ℝ) (N : X → Z → ℝ) :
    E (fun x => E (fun u => common M x u * common N x u)) =
    E (fun j => E (fun k => (mixed M N j k)^2)) := by
  have prod {I J : Type} [Fintype I] [Fintype J] (f : I → ℝ) (g : J → ℝ) :
      E f * E g = E (fun i => E (fun j => f i * g j)) := by
    simp_rw [E_mul, E_mul']
  unfold common mixed
  have inter {I J : Type} [Fintype I] [Fintype J] (f : X → I → J → ℝ) :
      E (fun x => E (fun i => E (f x i))) = E (fun i => E (fun j => E (fun x => f x i j))) := by
    rw [E_swap (fun x i => E (f x i))]
    exact congrArg E (funext fun i => E_swap (fun x j => f x i j))
  simp_rw [sq, prod]
  rw [show (fun x => E fun u => E fun j => E fun k => M x j * M u j * (N x k * N u k)) =
    (fun x => E fun j => E fun k => E fun u => M x j * M u j * (N x k * N u k)) from
    funext fun x => inter (fun u j k => M x j * M u j * (N x k * N u k))]
  rw [inter (fun x j k => E fun u => M x j * M u j * (N x k * N u k))]
  simp only [mul_mul_mul_comm]

variable [Nonempty X] [Nonempty Y] [Nonempty Z]

def UnitMatrix (M : X → Y → ℝ) : Prop := ∀ i j, M i j ∈ Set.Icc (0:ℝ) 1

omit [Fintype X] [Nonempty X] in
lemma row_unit {M : X → Y → ℝ} (h : UnitMatrix M) (x : X) : E (M x) ∈ Set.Icc (0:ℝ) 1 :=
  ⟨E_nonneg fun j => (h x j).1,E_le fun j => (h x j).2⟩

lemma product_diff {x y p q : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1) :
    |x*y-p*q| ≤ |x-p|+|y-q| := by
  rw [show x*y-p*q = (x-p)*q + x*(y-q) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hx.1,abs_of_nonneg hq.1]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hq.2)
    (mul_le_of_le_one_left (abs_nonneg _) hx.2)

lemma row_common {M : X → Y → ℝ} {p : ℝ} (hm : UnitMatrix M)
    (hp : p ∈ Set.Icc (0:ℝ) 1) : rowErr (common M) (p^2) ≤ err M p := by
  let d := fun j => E (fun i => M i j)
  have point (x : X) : |E (common M x)-p^2| ≤ |E (M x)-p| + E (fun j => |d j-p|) := by
    have eq : E (common M x) = E (fun j => M x j * d j) := by
      unfold common d
      rw [E_swap (fun u j => M x j * M u j)]
      simp_rw [E_mul]
    rw [eq,show (fun j => M x j * d j) = fun j => M x j * (d j-p)+M x j*p from
      funext fun j => by ring, E_add, E_mul' (M x),
      show ∀ a b : ℝ, a+b*p-p^2=(b-p)*p+a by intros;ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_nonneg hp.1]
    apply add_le_add (mul_le_of_le_one_right (abs_nonneg _) hp.2)
    apply (E_abs _).trans
    apply E_mono
    intro j
    rw [abs_mul, abs_of_nonneg (hm x j).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (hm x j).2
  have := E_mono point
  rw [E_add,E_const] at this
  exact this

end
end Sparse
