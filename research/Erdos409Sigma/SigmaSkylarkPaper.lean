import SigmaFantailPaper
import SigmaTurnstonePaper

/-! Simultaneous bounded parts for every prefix over arbitrarily long intervals of scales. -/

/-! Cumulative products of cofactors and their divisor sums give the two labels of the finite graph. -/

namespace SigmaSkylark
noncomputable section
open Finset Filter SigmaExtension SigmaBlocks SigmaWarbler SigmaTurnstone
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaFantail (den)
variable {I E : Type} [Fintype E] [Fintype I]
variable {B J K L M m n k i j t d r a : ℕ}
variable {c x : ℕ → ℕ} {f : ℕ → E}
variable {D : E → ℕ} {X Y : E → I}

def priceOf (D : E → ℕ) (e : E) := σ 1 (D e)

def Packing (X Y : E → I) (D : E → ℕ) (f : ℕ → E) (K r b : ℕ) :=
  ∃ (l : List (E → ℕ)) (z : E → ℕ),l.sum+z=visits f r ∧ mass z ≤ b ∧
    ∀ u ∈ l,Part X Y D (priceOf D) K u

omit [Fintype E] in
lemma trace (e : ∀ i, D (f i)=c i) (r : ℕ) :
    (∏ i ∈ range r,D (f i))=bottom c 0 r ∧
      (∏ i ∈ range r,priceOf D (f i))=topCoeff c 0 r := by
  induction r with
  | zero => simp [bottom,topCoeff]
  | succ r ih =>
    rw [prod_range_succ,prod_range_succ,ih.1,ih.2,bottom,topCoeff,zero_add]
    simp only [priceOf,e,and_self]

theorem packets (X Y : E → I) (d : ∀ i,0 < D i) (b : ∀ i,D i ≤ B) :
    ∃ K,∀ {c : ℕ → ℕ} {f : ℕ → E},Large c → (∀ i,D (f i)=c i) →
      (∀ i,Y (f i)=X (f (i+1))) → ∀ r m,den c r ≤ 2^m → Packing X Y D f K r (K*(m+1)) := by
  have a (i) : 0 < priceOf D i := sigma_pos 1 _ (d i).ne'
  obtain ⟨K,g⟩ := SigmaTurnstone.walk X Y d a b
  refine ⟨K,fun {c f} p e q r m h => g f q r _ _ ?_ h ?_⟩
  · exact (SigmaFantail.control _ (integrals p 0 r).1).1
  rw [(trace e r).1,(trace e r).2,←SigmaFantail.reduced_dvd (integrals p 0 r).1]
  exact dvd_refl _

#print axioms priceOf
#print axioms Packing
#print axioms trace
#print axioms packets
end
end SigmaSkylark

/-! Failure of superlinear growth forces simultaneous bounds for every prefix out to an arbitrary fixed multiple. -/

namespace SigmaSkylark
noncomputable section
open Finset Filter SigmaExtension SigmaBlocks SigmaWarbler SigmaTurnstone
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaFantail (den)
variable {I E : Type} [Fintype E] [Fintype I]
variable {B J K L M m n k i j t d r a : ℕ}
variable {c x : ℕ → ℕ} {f : ℕ → E}
variable {D : E → ℕ} {X Y : E → I}

def Slow (c : ℕ → ℕ) :=
  ∀ H T : ℕ,∃ m > T, ∀ i ≤ H*m,den c i ≤ 2^m

lemma super (h : ∀ K : ℕ,∀ᶠ n in atTop,K*n < factors c n) : Superlinear c := by
  apply tendsto_atTop.mpr
  intro y
  obtain ⟨K,k⟩ := exists_nat_gt y
  filter_upwards [h K,eventually_gt_atTop 0] with n v t
  apply k.le.trans
  rw [le_div_iff₀ (by exact_mod_cast t : 0 < (n:ℝ))]
  exact_mod_cast v.le

theorem slow (p : Large c) (b : Bounded c B) (u : ∀ n,Rows x c n)
    (o : 0 < x 0) (z : ¬Superlinear c) : Slow c := by
  intro H T
  obtain ⟨K,h⟩ := not_forall.mp (mt super z)
  have a : ∃ᶠ n in atTop,factors c n ≤ K*n := by
    rw [Filter.Frequently]
    simpa only [not_le] using h
  obtain ⟨R,_,w⟩ := SigmaFantail.window B K 1 1 (fun k => H*k)
  obtain ⟨n,r,l,g,t⟩ := (a.and_eventually ((eventually_ge_atTop R).and
    ((eventually_ge_atTop (x 0)).and (eventually_gt_atTop T)))).exists
  obtain ⟨k,y,_,_,e⟩ := w l le_rfl p b (u (R*n)) o
    (by rw [pow_one];exact g.trans Nat.lt_two_pow_self.le)
    ((below (fun i => (b i).2) _ _).trans r)
  refine ⟨k*n,t.trans_le (Nat.le_mul_of_pos_left _ y),?_⟩
  rw [mul_assoc] at e
  rw [mul_comm k n, pow_mul]
  rw [mul_comm k n] at e
  exact e

#print axioms Slow
#print axioms super
#print axioms slow
end
end SigmaSkylark

/-! For every finite graph coding, almost all the edges of whole ranges of prefixes split into bounded parts. -/

namespace SigmaSkylark
noncomputable section
open Finset Filter SigmaExtension SigmaBlocks SigmaWarbler SigmaTurnstone
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaFantail (den)
variable {I E : Type} [Fintype E] [Fintype I]
variable {B J K L M m n k i j t d r a : ℕ}
variable {c x : ℕ → ℕ} {f : ℕ → E}
variable {D : E → ℕ} {X Y : E → I}

def Packed (X Y : E → I) (D : E → ℕ) (f : ℕ → E) (K : ℕ) :=
  ∀ r H T : ℕ,∃ m > T,∃ b,r*b ≤ m ∧ ∀ i ≤ H*m,Packing X Y D f K i b

theorem balance (X Y : E → I) (d : ∀ i,0 < D i) (b : ∀ i,D i ≤ B) :
    ∃ K,∀ {c : ℕ → ℕ} {f : ℕ → E},Large c → (∀ i,D (f i)=c i) →
      (∀ i,Y (f i)=X (f (i+1))) → Slow c → Packed X Y D f K := by
  obtain ⟨K,a⟩ := packets X Y d b
  refine ⟨K,fun {c f} p e q s r H T => ?_⟩
  let R := r*K*2+1
  obtain ⟨m,l,g⟩ := s (H*R) T
  have o : 0 < R := Nat.succ_pos _
  refine ⟨R*m,l.trans_le (Nat.le_mul_of_pos_left m o),K*(m+1),?_,?_⟩
  · calc
      r*(K*(m+1)) ≤ r*(K*(2*m)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = r*K*2*m := by ring
      _ ≤ R*m := Nat.mul_le_mul_right _ (Nat.le_succ _)
  rw [←mul_assoc]
  exact fun i h => a p e q i m (g i h)

theorem paths (X Y : E → I) (d : ∀ i,0 < D i) (b : ∀ i,D i ≤ B) :
    ∃ K,∀ {c x : ℕ → ℕ} {f : ℕ → E},Large c → (∀ i,D (f i)=c i) →
      (∀ i,Y (f i)=X (f (i+1))) → (∀ n,Rows x c n) → 0 < x 0 →
      Superlinear c ∨ Packed X Y D f K := by
  obtain ⟨K,h⟩ := balance X Y d b
  refine ⟨K,fun {c x f} p e q a o => or_iff_not_imp_left.mpr fun s => h p e q ?_⟩
  exact slow p (B:=B) (fun i => by rw [←e i];exact ⟨d _,b _⟩) a o s

#print axioms Packed
#print axioms balance
#print axioms paths
end
end SigmaSkylark

/-! Every edge of positive lower density occurs in one of the bounded balanced parts. -/

namespace SigmaSkylark
noncomputable section
open Finset Filter SigmaExtension SigmaBlocks SigmaWarbler SigmaTurnstone
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaFantail (den)
variable {I E : Type} [Fintype E] [Fintype I]
variable {B J K L M m n k i j t d r a : ℕ}
variable {c x : ℕ → ℕ} {f : ℕ → E}
variable {D : E → ℕ} {X Y : E → I}

def Common (f : ℕ → E) (e : E) :=
  ∃ q T : ℕ,∀ m > T,m ≤ q*visits f m e

omit [Fintype I] in
lemma Packed.common (h : Packed X Y D f K) {e : E} (g : Common f e) :
    ∃ w, SigmaTurnstone.Part X Y D (priceOf D) K w ∧ 0 < w e ∧ ∀ y,0 < w y → ∃ j,f j=y := by
  obtain ⟨q,T,u⟩ := g
  obtain ⟨m,p,b,x,a⟩ := h (q+1) 1 T
  obtain ⟨l,z,c,t,r⟩ := a m (by simp)
  have k := u m p
  have v : z e < visits f m e := by
    apply (amount z e).trans_lt
    apply t.trans_lt
    by_contra! y
    have s := Nat.mul_le_mul_left q y
    rw [Nat.add_mul,one_mul] at x
    by_cases j : b=0
    · rw [j,Nat.mul_zero] at s
      omega
    omega
  obtain ⟨w,j,d⟩ := covered c v
  refine ⟨w,r w j,d,fun i hi => ?_⟩
  obtain ⟨m,_,h⟩ := located c j hi
  exact ⟨m,h⟩

omit [Fintype I] in
lemma Packed.some (h : Packed X Y D f K) :
    ∃ w, SigmaTurnstone.Part X Y D (priceOf D) K w ∧ ∀ y,0 < w y → ∃ j,f j=y := by
  obtain ⟨m,p,b,x,a⟩ := h 2 1 0
  obtain ⟨l,z,c,t,r⟩ := a m (by simp)
  cases l with
  | nil =>
    simp only [List.sum_nil,zero_add] at c
    rw [c,visit_mass] at t
    omega
  | cons w l =>
    refine ⟨w,r w List.mem_cons_self,fun i hi => ?_⟩
    obtain ⟨m,_,h⟩ := located c List.mem_cons_self hi
    exact ⟨m,h⟩

#print axioms Common
#print axioms Packed.common
#print axioms Packed.some
end
end SigmaSkylark
