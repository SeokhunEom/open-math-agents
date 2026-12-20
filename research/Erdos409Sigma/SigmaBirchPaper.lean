import SigmaLatchPaper
import SigmaCorrespondenceRelation
import SigmaTableFactorRigidity
import SigmaKeyPaper

/-! At full quintic height the affine relations over table constants have infinitely many patterns at some fixed width. -/

/-! The affine span of a block includes one and both columns, and behaves monotonically on subintervals. -/

namespace SigmaBirch
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaChord (Slot)
open SigmaPipe (input)
open SigmaCorrespondence (Graph)
variable {L : Type} [Field L] {F : Subfield L} {A Q : ℕ → L}
variable {i j k m n s t r d : ℕ}

def block (F : Subfield L) (A Q : ℕ → L) (i r : ℕ) :=
  Submodule.span F (Set.range (input A Q i : Slot r → L))

def form (c : Slot r → F) (A Q : ℕ → L) (i : ℕ) :=
  ∑ j,(c j:L)*input A Q i j

lemma combo {x : L} (h : x∈block F A Q i r) :
    ∃ c : Slot r → F,form c A Q i=x := by
  obtain ⟨c,w⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp h
  exact ⟨c,w⟩

lemma inBlock (h : j< r) :
    A (i+j)∈block F A Q i r ∧ Q (i+j)∈block F A Q i r :=
  ⟨Submodule.subset_span ⟨some (⟨j,h⟩,true),rfl⟩,
   Submodule.subset_span ⟨some (⟨j,h⟩,false),rfl⟩⟩

lemma block_le {W : Submodule F L} (p : (1:L)∈W)
    (g : ∀ j< r,A (i+j)∈W ∧ Q (i+j)∈W) : block F A Q i r≤ W := by
  apply Submodule.span_le.mpr
  rintro _ ⟨_|⟨j,_|_⟩,rfl⟩
  · exact p
  · exact (g _ j.isLt).2
  exact (g _ j.isLt).1

lemma sub (e : i≤ j) (g : j+n≤ i+m) : block F A Q j n≤ block F A Q i m := by
  refine block_le ?_ ?_
  · exact Submodule.subset_span ⟨none,rfl⟩
  intro k h
  rw [show j+k=i+(j+k-i) by omega]
  exact inBlock (by omega)

lemma finite (F : Subfield L) (A Q : ℕ → L) (i r : ℕ) :
    FiniteDimensional F (block F A Q i r) :=
  FiniteDimensional.span_of_finite F (Set.finite_range _)

#print axioms combo
#print axioms inBlock
#print axioms block_le
#print axioms sub
#print axioms finite
end
end SigmaBirch

/-! On arbitrarily long intervals each row is spanned by a fixed number of its predecessors. -/

namespace SigmaBirch
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaChord (Slot)
open SigmaPipe (input)
open SigmaCorrespondence (Graph)
variable {L : Type} [Field L] {F : Subfield L} {A Q : ℕ → L}
variable {i j k m n s t r d : ℕ}

def Rich (F : Subfield L) (A Q : ℕ → L) (d : ℕ) :=
  ∀ m,∃ i,finrank F (block F A Q i m)≤ d

def Spans (F : Subfield L) (A Q : ℕ → L) (i r : ℕ) :=
  A (i+r)∈block F A Q i r ∧ Q (i+r)∈block F A Q i r

lemma flat (e : ∃ d,Rich F A Q d) :
    ∃ r,0< r ∧ ∀ m,∃ s,∀ i< m,Spans F A Q (s+i) r := by
  let d := Nat.find e
  have v : Rich F A Q d := Nat.find_spec e
  have low : ∃ r,0< r ∧ ∀ i,d≤ finrank F (block F A Q i r) := by
    by_contra! h
    obtain ⟨i,w⟩ := h 1 (by decide)
    apply Nat.find_min e (show d-1< d by omega)
    intro m
    obtain ⟨k,g⟩ := h (m+1) (by omega)
    have := finite F A Q k (m+1)
    exact ⟨k,(Submodule.finrank_mono (sub le_rfl (by omega : k+m≤ k+(m+1)))).trans (by omega)⟩
  obtain ⟨r,p,a⟩ := low
  refine ⟨r,p,fun m => ?_⟩
  obtain ⟨s,k⟩ := v (m+r)
  refine ⟨s,?_⟩
  intro i h
  have := finite F A Q s (m+r)
  have eq : block F A Q (s+i) r=block F A Q s (m+r) :=
    Submodule.eq_of_le_of_finrank_le (sub (by omega) (by omega)) (k.trans (a _))
  rw [Spans,eq,add_assoc]
  exact inBlock (by omega)

lemma rich {W : Submodule F L} [FiniteDimensional F W] (p : (1:L)∈W)
    (w : ∀ i,A i∈W ∧ Q i∈W) : ∃ d,Rich F A Q d :=
  ⟨finrank F W,fun _ => ⟨0,Submodule.finrank_mono (block_le p (fun _ _ => w _))⟩⟩

#print axioms flat
#print axioms rich
end
end SigmaBirch

/-! Only affine tests on each block and its final pair need to take finitely many patterns. -/

namespace SigmaBirch
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaChord (Slot)
open SigmaPipe (input)
open SigmaCorrespondence (Graph)
variable {L : Type} [Field L] {F : Subfield L} {A Q : ℕ → L}
variable {i j k m n s t r d : ℕ}

def Same (F : Subfield L) (A Q : ℕ → L) (r i j : ℕ) :=
  ∀ c : Slot r → F,
    (form c A Q i=A (i+r) ↔ form c A Q j=A (j+r)) ∧
    (form c A Q i=Q (i+r) ↔ form c A Q j=Q (j+r)) ∧
    (∀ x : F,form c A Q i=x.val ↔ form c A Q j=x.val) ∧
    (∀ x : F,Q (i+r)=x.val*form c A Q i ↔ Q (j+r)=x.val*form c A Q j)

def Types (F : Subfield L) (A Q : ℕ → L) :=
  ∀ r,∃ k,∃ tag : ℕ → Fin k,∀ i j,tag i=tag j → Same F A Q r i j

lemma same {G : Graph L} (f : G.Fixes F)
    (g : ∀ h≤ r,G (A (i+h)) (A (j+h)) ∧ G (Q (i+h)) (Q (j+h))) :
    Same F A Q r i j := by
  intro c
  have e : G (form c A Q i) (form c A Q j) := by
    apply G.sum
    intro u
    apply G.mul (f _ (c u).property)
    rcases u with _|⟨v,_|_⟩
    · exact G.one
    · exact (g _ v.isLt.le).2
    exact (g _ v.isLt.le).1
  obtain ⟨a,b⟩ := g _ le_rfl
  exact ⟨G.eq e a,G.eq e b,fun x => G.eq e (f _ x.property),
    fun x => G.eq b (G.mul (f _ x.property) e)⟩

lemma types (a : ∀ r,∃ J : Type,Finite J ∧ ∃ tag : ℕ → J,∀ i j,tag i=tag j →
    ∃ G : Graph L,G.Fixes F ∧ ∀ h< r,G (A (i+h)) (A (j+h)) ∧ G (Q (i+h)) (Q (j+h))) :
    Types F A Q := by
  intro r
  obtain ⟨J,w,t,g⟩ := a (r+1)
  let := Fintype.ofFinite J
  let e := Fintype.equivFin J
  refine ⟨_,e ∘ t,?_⟩
  intro i j b
  obtain ⟨G,f,u⟩ := g i j (e.injective b)
  exact same f (fun h p => u _ (by omega))

#print axioms same
#print axioms types
end
end SigmaBirch

/-! Each affine prediction and each pattern give at most one required base or ratio. -/

namespace SigmaBirch
noncomputable section
open Filter Finset Module
open scoped Classical
open SigmaChord (Slot)
open SigmaPipe (input)
open SigmaCorrespondence (Graph)
variable {L : Type} [Field L] {F : Subfield L} {A Q : ℕ → L}
variable {i j k m n s t r d : ℕ}
variable {tag : ℕ → Fin k}

def Fits (A Q : ℕ → L) (i : ℕ) (c b : Slot r → F) :=
  form c A Q i=A (i+r) ∧ form b A Q i=Q (i+r)

lemma select (e : ∀ i j,tag i=tag j → Same F A Q r i j) :
    ∃ Z Y : Fin k → Slot r → F,∀ i,Spans F A Q i r → Fits A Q i (Z (tag i)) (Y (tag i)) := by
  have t (j : Fin k) : ∃ c b : Slot r → F,∀ i,tag i=j → Spans F A Q i r → Fits A Q i c b := by
    by_cases y : ∃ i,tag i=j ∧ Spans F A Q i r
    · obtain ⟨i,rfl,a,q⟩ := y
      obtain ⟨c,u⟩ := combo a
      obtain ⟨b,v⟩ := combo q
      exact ⟨c,b,fun m h _ => ⟨(e i m h.symm c).1.mp u,(e i m h.symm b).2.1.mp v⟩⟩
    exact ⟨0,0,fun i f g => (y ⟨i,f,g⟩).elim⟩
  choose Z Y h using t
  exact ⟨Z,Y,fun i => h _ i rfl⟩

def Alternative (F : Subfield L) (q y : L) :=
  y∈F ∨ ∃ t : F,q=t.val*y

def Covered (q y : L) (x : F) :=
  q/y=x.val ∨ y=x.val

lemma entry (e : ∀ i j,tag i=tag j → Same F A Q r i j)
    (b : Slot r → F) (j : Fin k) :
    ∃ x : F,∀ i,tag i=j → form b A Q i≠0 →
      Alternative F (Q (i+r)) (form b A Q i) → Covered (Q (i+r)) (form b A Q i) x := by
  by_cases h : ∃ i,tag i=j ∧ Alternative F (Q (i+r)) (form b A Q i)
  · obtain ⟨i,rfl,t⟩ := h
    rcases t with t|⟨x,f⟩
    · exact ⟨⟨_,t⟩,fun m y _ _ => .inr ((e i m y.symm b).2.2.1 ⟨_,t⟩ |>.mp rfl)⟩
    exact ⟨x,fun m y g _ => .inl ((div_eq_iff g).mpr ((e i m y.symm b).2.2.2 x |>.mp f))⟩
  exact ⟨0,fun i g _ t => (h ⟨i,g,t⟩).elim⟩

#print axioms select
#print axioms entry
end
end SigmaBirch

/-! Listed denominators and prime factorization give a constant trial base or a constant ratio. -/

namespace SigmaBirch
noncomputable section
open Filter Finset Module OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open SigmaChord (Slot source)
open SigmaPipe (input Hit value)
open SigmaTables (constants ringAt)
open SigmaGenericPair (variableAt)
open SigmaSieve (Chain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {a q : ℕ → ℕ → ℕ} {i j k m n s t r d : ℕ}
variable {c b : Slot r → constants l}

def col (u : Ultrafilter ℕ) (a : ℕ → ℕ → ℕ) (i : ℕ) := variableAt u (a i)

def Run (u : Ultrafilter ℕ) (N : ℕ → ℕ) (a q : ℕ → ℕ → ℕ) :=
  ∀ k,∀ᶠ n in u,Chain (N n) k (fun i => a i n) (fun i => q i n)

lemma member (c : Slot r → constants l) (a q : ℕ → ℕ → ℕ) (i : ℕ) :
    form c (col u a) (col u q) i∈ringAt l := by
  apply Subalgebra.sum_mem
  intro j _
  apply mul_mem ((ringAt l).algebraMap_mem (c j))
  rcases j with _|⟨v,_|_⟩
  · exact one_mem _
  · exact SigmaTables.includes (SigmaDenominators.nat_mem l (q (i+v)))
  exact SigmaTables.includes (SigmaDenominators.nat_mem l (a (i+v)))

lemma trial (w : Run u N a q)
    (e : col u a (i+r)*col u q (i+r)^2=
      form c (col u a) (col u q) i*form b (col u a) (col u q) i^2) :
    form b (col u a) (col u q) i≠0 ∧
      Alternative (constants l) (col u q (i+r)) (form b (col u a) (col u q) i) := by
  have p := (w (i+r)).mono fun _ t => t.1 _ le_rfl
  have h : col u a (i+r)*col u q (i+r)^2≠0 := by
    unfold col variableAt
    rw [←map_pow,←map_mul]
    intro h₀
    obtain ⟨n,k,f⟩ := (p.and (mk_eq_zero.mp h₀)).exists
    exact (mul_ne_zero (Nat.cast_ne_zero.mpr k.1.ne_zero)
      (pow_ne_zero 2 (Nat.cast_ne_zero.mpr k.2.1.ne_zero))) f
  refine ⟨fun z => h (by rw [e,z,zero_pow (by decide),mul_zero]),?_⟩
  by_cases v : form b (col u a) (col u q) i∈constants l
  · exact .inl v
  obtain ⟨t,g,z,f⟩ := SigmaTableFactor.rigidity (member c a q i) (member b a q i)
    (p.mono fun _ h => h.1) (p.mono fun _ h => h.2.1) e.symm v
  right
  refine ⟨⟨t⁻¹,inv_mem g⟩,?_⟩
  change col u q (i+r)=t⁻¹*_
  rw [f,inv_mul_cancel_left₀ z]
  rfl

#print axioms member
#print axioms trial
end
end SigmaBirch

/-! A finite set of patterns for one width gives one list for all trials on every row. -/

namespace SigmaBirch
noncomputable section
open Filter Finset Module OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open SigmaChord (Slot source)
open SigmaPipe (input Hit value)
open SigmaTables (constants ringAt)
open SigmaGenericPair (variableAt)
open SigmaSieve (Chain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {a q : ℕ → ℕ → ℕ} {i j k m n s t r d : ℕ}
variable {c b : Slot r → constants l}

local notation "A" => col u a
local notation "Q" => col u q

def Checks (X R : ℕ → U u) (Z Y : Fin k → Slot r → constants l) (B : Fin j → constants l) :=
  ∀ i t,X (i+r)*R (i+r)^2=form (Z t) X R i*form (Y t) X R i^2 →
    ∃ p,Covered (R (i+r)) (form (Y t) X R i) (B p)

theorem lists (w : Run u N a q) (h : Types (constants l) A Q) (r : ℕ) :
    ∃ (k j : ℕ) (Z Y : Fin k → Slot r → constants l) (B : Fin j → constants l),
    (∀ i,Spans (constants l) A Q i r → ∃ t,Fits A Q i (Z t) (Y t)) ∧
    Checks A Q Z Y B := by
  obtain ⟨k,g,s⟩ := h r
  obtain ⟨Z,Y,p⟩ := select s
  choose V e using fun (z : Fin k × Fin k) => entry s (Y z.1) z.2
  let f := Fintype.equivFin (Fin k × Fin k)
  refine ⟨k,_,Z,Y,V ∘ f.symm,fun i v => ⟨_,p i v⟩,?_⟩
  intro i t eq
  obtain ⟨v,b⟩ := trial w eq
  refine ⟨f (t,g i),?_⟩
  rw [Function.comp_apply,f.symm_apply_apply]
  exact e (t,g i) i rfl v b

#print axioms lists
end
end SigmaBirch

/-! Linear predictions on shifted windows specialize to rational predictions. -/

namespace SigmaBirch
noncomputable section
open Filter Finset Module OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open SigmaChord (Slot source)
open SigmaPipe (input Hit value)
open SigmaTables (constants ringAt)
open SigmaGenericPair (variableAt)
open SigmaSieve (Chain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {a q : ℕ → ℕ → ℕ} {i j k m n s t r d : ℕ}
variable {c b : Slot r → constants l}
local notation "A" => col u a
local notation "Q" => col u q
variable {Z Y : Fin k → Slot r → constants l} {B : Fin j → constants l}

def tail (a : ℕ → ℕ → ℕ) (s n i : ℕ) := a (s+i) n

def read (c : Slot r → constants l) (n : ℕ) (j : Slot r) := (c j).val.rep n

def eval (a q : ℕ → ℕ → ℕ) (c : Slot r → constants l) (s i n : ℕ) :=
  value (read c n) (source (tail a s n) (tail q s n) i)

lemma read_col (a : ℕ → ℕ → ℕ) (i s : ℕ) :
    liftQ u (fun n => (tail a s n (i+r):ℚ))=col u a (s+i+r) := by
  rw [add_assoc]
  rfl

lemma evaluate (a q : ℕ → ℕ → ℕ) (c : Slot r → constants l) (s i : ℕ) :
    liftQ u (eval a q c s i)=form c (col u a) (col u q) (s+i) := by
  let w (j : Slot r) (n : ℕ) := (source (tail a s n) (tail q s n) i j:ℚ)
  have e (j : Slot r) : liftQ u (w j)=input (col u a) (col u q) (s+i) j := by
    rcases j with _|⟨j,_|_⟩
    · simp only [w,source,Nat.cast_one,input]
      exact map_one (liftQ u)
    · simp only [w,source,tail,input,add_assoc]
      rfl
    simp only [w,source,tail,input,add_assoc]
    rfl
  have z : eval a q c s i=∑ j,(c j).val.rep*w j := by
    funext n
    simp only [eval,value,SigmaHarp.dot,read,w,Finset.sum_apply,Pi.mul_apply]
  rw [z,map_sum,form]
  apply sum_congr rfl
  intro j _
  rw [map_mul,mk_rep,e]

lemma hit (h : Fits A Q (s+i) c b) :
    ∀ᶠ n in u,Hit (tail a s n) (tail q s n) (read c n) (read b n) i := by
  have g (p : Slot r → constants l) (x : ℕ → ℕ → ℕ)
      (v : form p A Q (s+i)=col u x (s+i+r)) :
      ∀ᶠ n in u,(tail x s n (i+r):ℚ)=eval a q p s i n := by
    have o : liftQ u (fun n => (tail x s n (i+r):ℚ))=liftQ u (eval a q p s i) := by
      rw [read_col,evaluate,v]
    exact mk_eq_mk.mp o
  exact (g c a h.1).and (g b q h.2)

#print axioms read_col
#print axioms evaluate
#print axioms hit
end
end SigmaBirch

/-! Every product test specializes with its trial base or its ratio intact. -/

namespace SigmaBirch
noncomputable section
open Filter Finset Module OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open SigmaChord (Slot source)
open SigmaPipe (input Hit value)
open SigmaTables (constants ringAt)
open SigmaGenericPair (variableAt)
open SigmaSieve (Chain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {a q : ℕ → ℕ → ℕ} {i j k m n s t r d : ℕ}
variable {c b : Slot r → constants l}
local notation "A" => col u a
local notation "Q" => col u q
variable {Z Y : Fin k → Slot r → constants l} {B : Fin j → constants l}

lemma check (g : Checks A Q Z Y B) (t : Fin k) (s i : ℕ) :
    ∀ᶠ n in u,SigmaLatch.test (tail a s n) (tail q s n)
      (read (Z t) n) (read (Y t) n) (fun j => (B j).val.rep n) i := by
  by_contra f
  have v := Ultrafilter.eventually_not.mpr f
  have e : liftQ u (fun n => (tail a s n (i+r):ℚ)) *
      liftQ u (fun n => (tail q s n (i+r):ℚ))^2=
      liftQ u (eval a q (Z t) s i)*liftQ u (eval a q (Y t) s i)^2 := by
    rw [←map_pow,←map_mul,←map_pow,←map_mul]
    apply mk_eq_mk.mpr
    filter_upwards [v] with n e
    exact of_not_not fun h => e fun y => (h y).elim
  rw [read_col,read_col,evaluate,evaluate] at e
  obtain ⟨p,h|h⟩ := g _ t e
  · have w : liftQ u ((fun n => (tail q s n (i+r):ℚ))/eval a q (Y t) s i)=(B p).val := by
      rw [mk_div,read_col,evaluate,h]
    obtain ⟨n,z,w⟩ := (v.and (mk_eq_iff.mp w)).exists
    exact z (fun _ => ⟨p,.inl w⟩)
  have w : liftQ u (eval a q (Y t) s i)=(B p).val := by rw [evaluate,h]
  obtain ⟨n,z,w⟩ := (v.and (mk_eq_iff.mp w)).exists
  exact z (fun _ => ⟨p,.inr w⟩)

#print axioms check
end
end SigmaBirch

/-! Long prime chains of bounded rank cannot have finite local affine types at every width. -/

namespace SigmaBirch
noncomputable section
open Filter Finset Module OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open SigmaChord (Slot source)
open SigmaPipe (input Hit value)
open SigmaTables (constants ringAt)
open SigmaGenericPair (variableAt)
open SigmaSieve (Chain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {a q : ℕ → ℕ → ℕ} {i j k m n s t r d : ℕ}
variable {c b : Slot r → constants l}
local notation "A" => col u a
local notation "Q" => col u q
variable {Z Y : Fin k → Slot r → constants l} {B : Fin j → constants l}

lemma length (w : Run u N a q) (g : Checks A Q Z Y B)
    (p : ∀ i,Spans (constants l) A Q i r → ∃ t,Fits A Q i (Z t) (Y t))
    (h : ∀ i< m+1,Spans (constants l) A Q (s+i) r) :
    ∃ M,SigmaLatch.Cover 5 r k j M (m+r) := by
  have o : ∀ᶠ n in u,∀ i∈range (m+1),
      (∃ t,Hit (tail a s n) (tail q s n) (read (Z t) n) (read (Y t) n) i) ∧
      ∀ t,SigmaLatch.test (tail a s n) (tail q s n)
        (read (Z t) n) (read (Y t) n) (fun j => (B j).val.rep n) i := by
    rw [eventually_all_finset]
    intro i t
    obtain ⟨z,e⟩ := p _ (h i (mem_range.mp t))
    exact ((hit e).mono fun _ y => ⟨z,y⟩).and (eventually_all.mpr fun _ => check g _ _ _)
  obtain ⟨n,v,c⟩ := (o.and (w (s+(m+r)))).exists
  refine ⟨N n,tail a s n,tail q s n,fun t => read (Z t) n,
    fun t => read (Y t) n,fun j => (B j).val.rep n,?_,?_,?_,?_,?_,?_⟩
  · intro i z
    obtain ⟨p,r,_,_,_,w,_,k⟩ := c.1 (s+i) (by omega)
    exact ⟨p,w,(Nat.le_mul_of_pos_right _ (pow_pos r.pos _)).trans k⟩
  · intro i z
    obtain ⟨p,r,_,_,_,_,w,k⟩ := c.1 (s+i) (by omega)
    exact ⟨r,w,(Nat.le_self_pow (by decide : 2≠0) _).trans ((Nat.le_mul_of_pos_left _ p.pos).trans k)⟩
  · intro i z
    simp only [SigmaTone.Pair,tail,←add_assoc]
    exact c.2 _ (by omega)
  · exact fun i z => (c.1 (s+i) (by omega)).2.2.2.2.1
  · exact fun i z => (v i (mem_range.mpr (by omega))).1
  exact fun i z => (v i (mem_range.mpr (by omega))).2

theorem impossible (w : Run u N a q) (e : ∃ d,Rich (constants l) A Q d)
    (h : Types (constants l) A Q) : False := by
  obtain ⟨r,_,y⟩ := flat e
  obtain ⟨k,j,Z,Y,B,p,g⟩ := lists w h r
  obtain ⟨m,v⟩ := SigmaLatch.switching 5 r k j
  obtain ⟨s,t⟩ := y (m+1+1)
  obtain ⟨M,c⟩ := length w g p t
  have := v M _ c
  omega

#print axioms length
#print axioms impossible
end
end SigmaBirch

/-! Any infinite sampled chain has a finite algebraic generating set drawn from the observations. -/

namespace SigmaBirch
noncomputable section
open Filter Finset Module OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open SigmaChord (Slot source)
open SigmaPipe (input Hit value)
open SigmaTables (constants ringAt)
open SigmaGenericPair (variableAt)
open SigmaSieve (Chain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {a q : ℕ → ℕ → ℕ} {i j k m n s t r d : ℕ}
variable {c b : Slot r → constants l}
local notation "A" => col u a
local notation "Q" => col u q
variable {Z Y : Fin k → Slot r → constants l} {B : Fin j → constants l}
open SigmaChord (Tag)
open IntermediateField KaehlerDifferential OAI.NumberTheory.Transcendence.Fields

def obs (a q : ℕ → ℕ → ℕ) : Tag → ℕ → ℕ
  | .one => fun _ => 1
  | .left i => a i
  | .right i => q i

def point (u : Ultrafilter ℕ) (a q : ℕ → ℕ → ℕ) (t : Tag) := variableAt u (obs a q t)

lemma six (r : Run u N a q) (l : Tendsto N u atTop) (s : Fin 6 → Tag) :
    ¬AlgebraicIndependent ℚ (point u a q ∘ s) := by
  intro h
  have good (i) : s i≠Tag.one := by
    intro g
    have t := h.transcendental i
    rw [Function.comp_apply,g] at t
    have y : point u a q Tag.one=1 := by
      simp only [point,obs,variableAt,Nat.cast_one]
      exact map_one (liftQ u)
    rw [y] at t
    exact t isAlgebraic_one
  let m := univ.sup fun i => SigmaChord.index (s i)
  have w (i) : SigmaChord.index (s i)≤ m :=
    le_sup (f:=fun j => SigmaChord.index (s j)) (mem_univ i)
  obtain ⟨P,p,e⟩ := SigmaRank.polynomial m
  refine SigmaKey.vanish (u:=u) (f:=fun n i => obs a q (s i) n) p ?_ h
  filter_upwards [l.eventually (eventually_ge_atTop 256),r (m+1)] with i a₀ u₀
  have t (j) : SigmaRank.Available m (fun k => q k i) (fun k => a k i) (obs a q (s j) i) := by
    have v := w j
    cases y : s j with
    | one => exact (good j y).elim
    | left k => rw [y] at v;exact .inr ⟨k,v,.inr (.inl rfl)⟩
    | right k => rw [y] at v;exact .inr ⟨k,v,.inl rfl⟩
  simpa only [Nat.cast_zero,sub_zero] using e a₀ u₀.1 u₀.2
    (fun j => obs a q (s j) i) (fun _ => 0) t (fun _ => .inl rfl)

lemma close {I : Type} (x : I → U u)
    (h : ∀ s : Fin 6 → I,¬AlgebraicIndependent ℚ (x ∘ s)) :
    ∃ (J : Type) (_ : Fintype J) (p : J → I),∀ i,x i∈(adjoin ℚ (Set.range (x ∘ p))).acl := by
  let w := D ℚ (U u) ∘ x
  obtain ⟨J,p,_,e,b⟩ := exists_linearIndependent' (U u) w
  have f : ∀ t : Fin 6 → J,¬Function.Injective t := by
    intro t j
    apply h (p ∘ t)
    exact ai_iff_li_differential.mpr (b.comp _ j)
  have k : Finite J := by
    by_contra! g
    exact f _ ((Infinite.natEmbedding J).injective.comp (Fin.val_injective (n:=6)))
  let _ := Fintype.ofFinite J
  refine ⟨J,inferInstance,p,?_⟩
  have z : dSpan ℚ (Set.range (x ∘ p))=dSpan ℚ (Set.range x) := by
    simp only [dSpan,←Set.range_comp]
    exact e
  intro i
  rw [←mem_dSpan,z,mem_dSpan]
  exact le_acl _ (subset_adjoin ℚ _ ⟨i,rfl⟩)

#print axioms six
#print axioms close
end
end SigmaBirch

/-! At full quintic height some fixed width must have infinitely many affine patterns over the table field. -/

namespace SigmaBirch
noncomputable section
open Filter Finset Module OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open SigmaChord (Slot source)
open SigmaPipe (input Hit value)
open SigmaTables (constants ringAt)
open SigmaGenericPair (variableAt)
open SigmaSieve (Chain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {a q : ℕ → ℕ → ℕ} {i j k m n s t r d : ℕ}
variable {c b : Slot r → constants l}
local notation "A" => col u a
local notation "Q" => col u q
variable {Z Y : Fin k → Slot r → constants l} {B : Fin j → constants l}
open SigmaChord (Tag)
open IntermediateField KaehlerDifferential OAI.NumberTheory.Transcendence.Fields

lemma natural (w : Run u N a q) (l : Tendsto N u atTop) (t : Tag) :
    SigmaBox.Natural u N (point u a q t) := by
  refine ⟨obs a q t,?_,rfl⟩
  cases t with
  | one => exact (l.eventually (eventually_ge_atTop 1)).mono fun _ z => one_le_pow₀ z
  | left j =>
    filter_upwards [w j] with n e
    obtain ⟨_,p,_,_,_,_,_,h⟩ := e.1 j le_rfl
    exact (Nat.le_mul_of_pos_right _ (pow_pos p.pos _)).trans h
  | right j =>
    filter_upwards [w j] with n e
    obtain ⟨p,_,_,_,_,_,_,h⟩ := e.1 j le_rfl
    exact (Nat.le_self_pow (by decide : 2≠0) _).trans ((Nat.le_mul_of_pos_left _ p.pos).trans h)

theorem rank (w : Run u N a q) (l : Tendsto N u atTop) :
    ∃ d,Rich (constants l) A Q d := by
  obtain ⟨I,_,p,h⟩ := close _ (six w l)
  let T := Set.range (point u a q ∘ p)
  have f : T.Finite := Set.finite_range _
  have b : ∀ x∈T,SigmaBox.Natural u N x := by
    rintro _ ⟨i,rfl⟩
    exact natural w l _
  obtain ⟨k,v⟩ := SigmaPin.robust l f b
  let W := Submodule.span (constants l) (SigmaBox.locus l T)
  have : FiniteDimensional (constants l) W := SigmaBox.finite_locus l f b (SigmaPin.preserve v)
  have m (t : Tag) : point u a q t∈W :=
    Submodule.subset_span (show point u a q t∈SigmaBox.locus l T from
      ⟨SigmaKey.extension l (h t),natural w l _⟩)
  apply rich (W:=W)
  · have z := m Tag.one
    simp only [point,obs,variableAt,Nat.cast_one] at z
    rwa [← map_one (liftQ u)]
  exact fun i => ⟨m (.left i),m (.right i)⟩

theorem obstruction (w : Run u N a q) (l : Tendsto N u atTop) :
    ¬ Types (constants l) A Q :=
  impossible w (rank w l)

#print axioms natural
#print axioms rank
#print axioms obstruction
end
end SigmaBirch
