import SigmaPowerShift

/-! A bound for families injective in five columns gives a power saving for the set of all fourth iterates. -/

namespace SigmaPowerStarts
noncomputable section
open Filter Finset
open scoped Classical
open SigmaSieve (Chain)
open SigmaPairTarget (unique_pair)
open SigmaPowerFamily (Family Bound)
variable {d m N X T b k i j L : ℕ} {a q r c : ℕ → ℕ}
variable {Q A : ℕ → ℕ → ℕ} {S : Finset ℕ}

def col (N d j : ℕ) : Finset ℕ := (Iic (N^5)).filter fun x =>
  ∃ a q : ℕ → ℕ,Chain N 6 a q ∧ (a 0*q 0^2)^(20*d)≤N^(3*(20*d)+1) ∧ a j*q j^2=x

lemma mem_col (p : Chain N 6 a q) (h : (a 0*q 0^2)^(20*d)≤N^(3*(20*d)+1))
    (e : j≤6) : a j*q j^2 ∈ col N d j :=
  mem_filter.mpr ⟨mem_Iic.mpr (p.1 _ e).2.2.2.2.2.2.2,a,q,p,h,rfl⟩

lemma shrink (s : m≤N) (h : 0< m) (b' : b≤ m) (p : Chain N 6 a q)
    (z : ∀ i≤6,a i*q i^2≤b*m^3) :
    Chain m 6 a q ∧ ∀ i≤5,q i≤b*m ∧ a i≤b*m := by
  refine ⟨⟨?_,p.2⟩,?_⟩
  · intro i hi
    obtain ⟨u,v,w,x,y,f,g,_⟩ := p.1 _ hi
    refine ⟨u,v,w,x,y,s.trans_lt f,s.trans_lt g,(z i hi).trans ?_⟩
    exact (Nat.mul_le_mul_right _ b').trans (by
      rw [←pow_succ'];exact Nat.pow_le_pow_right h (by decide))
  intro i hi
  obtain ⟨_,_,_,_,_,x,y,_⟩ := p.1 i (by omega)
  have l : m≤a i := s.trans x.le
  have e : m≤q i := s.trans y.le
  have u : a i*(q i*q i)≤b*m*(m*m) := by
    rw [←pow_two,show b*m*(m*m)=b*m^3 by ring]
    exact z _ (by omega)
  constructor <;> apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos h h)
  · apply le_trans _ u
    rw [show q i*(m*m)=m*(m*q i) by ring]
    exact Nat.mul_le_mul l (Nat.mul_le_mul_right _ e)
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul e e)).trans u

lemma fourth (p : 0<d) (t : ∀ m≥T, ∀ b, 0<b → b^d≤ m → Bound b 1 m) :
    ∀ᶠ N : ℕ in atTop, (col N d 4).card^(10*d+1)≤N^(10*d) := by
  filter_upwards [rescale p T,eventually_ge_atTop ((6^6)^(20*d))] with N s v
  obtain ⟨m,b,g,h,k,e,l,z,w⟩ := s
  have c (x : ℕ) (hx : x ∈ col N d 4) := (mem_filter.mp hx).2
  choose! A Q f a r using c
  have b' : b≤ m := (Nat.le_self_pow p.ne' _).trans l
  have bnd (x : ℕ) (hx : x ∈ col N d 4) :=
    shrink k h b' (f x hx) (fun j hj => z _ (height (f x hx) v (a x hx) hj))
  apply w
  rw [←one_mul (col N d 4).card]
  apply t m g b e l _ A Q
  refine ⟨fun x hx => (bnd x hx).1,fun x hx => (bnd x hx).2,?_⟩
  intro j hj x hx y hy o
  rw [←r x hx,←r y hy]
  apply propagate (f y hy) (f x hx) hj (by decide)
  exact congrArg (fun t : ℕ × ℕ => t.2*t.1^2) o

#print axioms mem_col
#print axioms shrink
#print axioms fourth
end
end SigmaPowerStarts
