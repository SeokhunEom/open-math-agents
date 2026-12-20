import SigmaRungPaper
import SigmaSkippingAll

/-! A uniform hitting set when consecutive square bases lie on a moving plane curve. -/

/-! Changing to equally many parameters preserves algebraic independence if they generate all the old ones algebraically. -/

namespace SigmaAxle
noncomputable section
open Filter Finset
open scoped Classical
open Module KaehlerDifferential IntermediateField
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaUltralog SigmaVojta
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeModel SigmaRelativeBudget SigmaIntersection
open SigmaPivots
open SigmaSieve (Chain)
open SigmaUltralog (Z N_ne)
variable {E J A I : Type} [Field E] [CharZero E]
variable {u : Ultrafilter ℕ} {s : ℕ → A → ℕ}
variable {q a : ℕ → I → ℕ → ℕ} {lvl : ℕ → ℕ} {k j d : ℕ}

lemma replace [Fintype J] {x y : J → E} (h : AlgebraicIndependent ℚ x)
    (g : ∀ i,x i∈Hull y) : AlgebraicIndependent ℚ y := by
  obtain ⟨S,v,l⟩ := SigmaPick.subset y
  have r (i : J) : i∈S := by
    by_contra e
    exact (Fintype.card_subtype_lt (p:=fun i => i∈S) e).not_ge
      (dimension h (fun k => hull_le l (g k)))
  let f : J → S := fun i => ⟨i,r i⟩
  exact v.comp f (fun _ _ e => congrArg Subtype.val e)

lemma row {N : ℕ} {Q B : ℕ → ℕ} (e : Chain N 3 B Q) (b : k≤3) :
    SigmaThreeMin.Row N (Q k) (B k) := by
  obtain ⟨a,q,_,_,_,p,r,w⟩ := e.1 k b
  exact ⟨q,a,r,p,w⟩

lemma cost {N : ℕ} {Q B : ℕ → ℕ} (e : Chain N 3 B Q) (b : k≤3) :
    N*B 0*Q k ≤ bottom Q := by
  have l (i : ℕ) (t : i≤3) := (row e t).lq.le
  calc
    N*B 0*Q k ≤ N*N^3*N^2 := by
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (row e (k:=0) (by decide)).other) (row e b).base
    _ = N^2*N^2*N^2 := by ring
    _ ≤ bottom Q := Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (l 1 (by decide)) _)
      (Nat.pow_le_pow_left (l 2 (by decide)) _)) (Nat.pow_le_pow_left (l 3 (by decide)) _)

#print axioms replace
#print axioms row
#print axioms cost
end
end SigmaAxle

/-! Every cofactor is algebraic over the selected bases together with the starting cofactor. -/

namespace SigmaAxle
noncomputable section
open Filter Finset
open scoped Classical
open Module KaehlerDifferential IntermediateField
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaUltralog SigmaVojta
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeModel SigmaRelativeBudget SigmaIntersection
open SigmaPivots
open SigmaSieve (Chain)
open SigmaUltralog (Z N_ne)
variable {E J A I : Type} [Field E] [CharZero E]
variable {u : Ultrafilter ℕ} {s : ℕ → A → ℕ}
variable {q a : ℕ → I → ℕ → ℕ} {lvl : ℕ → ℕ} {k j d : ℕ}
open SigmaSaving (lift_next)
open SigmaRank (nextVal)
variable {L : IntermediateField ℚ (U u)}

lemma triad (e : ∀ n i, Chain (lvl n) 3 (a n i) (q n i)) (i : I)
    (f : ∀ j,j≤3 → Z u (col q j) i∈L) :
    Triple L (Z u (col q 0) i) (Z u (col a 0) i)
      (Z u (col q 1) i) (Z u (col a 1) i) (Z u (col q 2) i) (Z u (col a 2) i)
      (Z u (col q 3) i) (Z u (col a 3) i) := by
  have w (j : ℕ) (v : j<3) :
      Z u (col a (j+1)) i * Z u (col q (j+1)) i^2 =
        nextVal (Z u (col q j) i) (Z u (col a j) i) :=
    lift_next u (fun n => SigmaPivots.step (e n i) v)
  have g (j : ℕ) (v : j≤3) : Z u (col q j) i ≠ 0 :=
    N_ne u (y:=fun n => q n i j) (fun n => (row (e n i) v).qp.pos)
  exact ⟨f 0 (by decide),f 1 (by decide),f 2 (by decide),f 3 (by decide),
    g 1 (by decide),g 2 (by decide),g 3 (by decide),
    w 0 (by decide),w 1 (by decide),w 2 (by decide)⟩

lemma relay (e : ∀ n i, Chain (lvl n) 3 (a n i) (q n i)) (i : I)
    (f : ∀ j,j≤3 → Z u (col q j) i∈L) (y : Z u (col a 0) i∈L)
    (b : k≤3) : Z u (col a k) i∈L := by
  have t := triad e i f
  have u₁ := next_member t.n₁ t.e₀ t.m₀ t.m₁ y
  have u₂ := next_member t.n₂ t.e₁ t.m₁ t.m₂ u₁
  have u₃ := next_member t.n₃ t.e₂ t.m₂ t.m₃ u₂
  interval_cases k
  · exact y
  · exact u₁
  · exact u₂
  exact u₃

abbrev stage (u : Ultrafilter ℕ) (s : ℕ → A → ℕ) (q : ℕ → I → ℕ → ℕ) (k : ℕ) :=
  Hull (Z u (anchor s (col q k)))

lemma initial [Fintype A] [Fintype I] (e : ∀ n i, Chain (lvl n) 3 (a n i) (q n i))
    (f : ∀ i j,j≤3 → Z u (col q j) i∈stage u s q k) (v : k≤3)
    (w : AlgebraicIndependent ℚ (allVars u s (col q k) (col a k))) :
    AlgebraicIndependent ℚ (allVars u s (col q k) (col a 0)) := by
  apply replace w
  rintro (i|i)
  · exact axis (allVars u s (col q k) (col a 0)) (.inl i)
  exact relay e i (fun j b => subfield (Z u (anchor s (col q k))) (Z u (col a 0)) (f i j b))
    (axis (allVars u s (col q k) (col a 0)) (.inr i)) v

#print axioms triad
#print axioms relay
#print axioms initial
end
end SigmaAxle

/-! In the three-transition derivative argument any one of the four bases can replace the first base. -/

namespace SigmaAxle
noncomputable section
open Filter Finset
open scoped Classical
open Module KaehlerDifferential IntermediateField
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaUltralog SigmaVojta
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeModel SigmaRelativeBudget SigmaIntersection
open SigmaPivots
open SigmaSieve (Chain)
open SigmaUltralog (Z N_ne)
variable {E J A I : Type} [Field E] [CharZero E]
variable {u : Ultrafilter ℕ} {s : ℕ → A → ℕ}
variable {q a : ℕ → I → ℕ → ℕ} {lvl : ℕ → ℕ} {k j d : ℕ}

theorem obstruction_at [Fintype A] [Fintype I] (l : Tendsto lvl u atTop)
    (p : ∀ n,0< lvl n) (e : ∀ n i,Chain (lvl n) 3 (a n i) (q n i))
    (sp : ∀ n i,0< s n i ∧ s n i≤ lvl n^d) (v : k≤3)
    (f : ∀ i j,j≤3 → Z u (col q j) i∈stage u s q k)
    (c : d*Fintype.card A+1≤ Fintype.card I)
    (w : AlgebraicIndependent ℚ (allVars u s (col q k) (col a k))) : False := by
  have ok (n : ℕ) :
      Valid (anchor s (col q k) n) (col a 0 n) (col a 3 n) (nums q n) (dens q n) := by
    have t := SigmaPivots.valid (s:=s) (a:=a) (q:=q) (lvl:=lvl) (N₀:=n) (e n)
      (fun j => (sp n j).1)
    refine ⟨?_,t.init,t.last,t.num,t.den,t.cop⟩
    rintro (j|i)
    · exact (sp n j).1
    exact (row (e n i) v).qp.pos
  apply obstruction (s:=s) (q:=col q k) (x:=col a 0) (y:=col a 3) (b:=nums q) (t:=dens q)
    l p ok (fun n i => (sp n i).2)
    (fun n i => (SigmaRung.small (e n i) ⟨k,by omega⟩).2)
    (fun n i => (side (e n i)).2) (fun n i => cost (e n i) v) c (initial e f v w)
  · intro i
    exact (triad e i (f i)).mem (x:=Z u (col a 0))
      (axis (allVars u s (col q k) (col a 0)) (.inr i))
  intro δ h i j
  rw [lift_nums,lift_dens]
  exact (triad e j (f j)).dual h i j rfl

#print axioms obstruction_at
end
end SigmaAxle

/-! The two interior vertices can read all four coordinates when both specializations are regular. -/

namespace SigmaAxle
noncomputable section
open Filter Finset
open scoped Classical
open Module KaehlerDifferential IntermediateField
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaUltralog SigmaVojta
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeModel SigmaRelativeBudget SigmaIntersection
open SigmaPivots
open SigmaSieve (Chain)
open SigmaUltralog (Z N_ne)
variable {E J A I : Type} [Field E] [CharZero E]
variable {u : Ultrafilter ℕ} {s : ℕ → A → ℕ}
variable {q a : ℕ → I → ℕ → ℕ} {lvl : ℕ → ℕ} {k j d : ℕ}
open SigmaRung (frame slot)
variable {P : ℕ → Fin 4 → Fin d × Fin d → ℚ}

def fromMiddle (i : Fin 4) : ℕ := if i.val=0 ∨ i.val=2 then 1 else 2

def regular (c : Fin 4 → Fin d × Fin d → E) (Q : ℕ → E) :=
  ∀ i : Fin 4, SigmaRung.valid (c i) (fun j => Q (fromMiddle i)^j.val) (Q i.val)

def cast (u : Ultrafilter ℕ) (P : ℕ → Fin 4 → Fin d × Fin d → ℚ) :=
  fun i j => liftQ u (fun n => P n i j)

lemma transfer (u : Ultrafilter ℕ) {r : ℕ → ℕ → ℕ}
    (p : ∀ n,regular (P n) (fun i => (r n i:ℚ))) :
    regular (cast u P) (Z u r) := by
  intro i
  constructor
  · unfold SigmaRung.zero SigmaRung.frame
    simp only [Z,SigmaUltralog.N,cast,←map_pow,←map_mul,←map_sum]
    rw [← map_zero (liftQ u)]
    apply congrArg
    funext n
    simp only [Finset.sum_apply,Pi.mul_apply,Pi.pow_apply]
    exact (p n i).1
  by_contra! h
  have g : ∀ᶠ n in u,∀ j,slot (P n i) (fun t => (r n (fromMiddle i):ℚ)^t.val) j=0 := by
    apply eventually_all.mpr
    intro j
    have t := h j
    simp only [slot,Z,SigmaUltralog.N,cast,←map_pow,←map_mul,←map_sum] at t
    rw [←map_zero (liftQ u)] at t
    exact (mk_eq_mk.mp t).mono fun n e => by
      simpa only [slot,Finset.sum_apply,Pi.mul_apply,Pi.pow_apply,Pi.zero_apply] using e
  obtain ⟨n,l⟩ := g.exists
  obtain ⟨j,v⟩ := (p n i).2
  exact v (l j)

#print axioms transfer
end
end SigmaAxle

/-! Select finite anchors for the four directed equations simultaneously. -/

namespace SigmaAxle
noncomputable section
open Filter Finset
open scoped Classical
open Module KaehlerDifferential IntermediateField
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaUltralog SigmaVojta
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeModel SigmaRelativeBudget SigmaIntersection
open SigmaPivots
open SigmaSieve (Chain)
open SigmaUltralog (Z N_ne)
variable {E J A I : Type} [Field E] [CharZero E]
variable {u : Ultrafilter ℕ} {s : ℕ → A → ℕ}
variable {q a : ℕ → I → ℕ → ℕ} {lvl : ℕ → ℕ} {k j d : ℕ}

lemma middle {C : Fin 4 → Fin d × Fin d → E} (Q : J → ℕ → E)
    (p : ∀ t,regular C (Q t)) (b : k=1 ∨ k=2) :
    ∃ R : Set J,R.Finite ∧ ∀ H : IntermediateField ℚ E,H.acl=H →
      (∀ t∈R,∀ i≤3,Q t i∈H) →
      ∀ t,Q t k∈H → ∀ i≤3,Q t i∈H := by
  choose R m h using fun i : Fin 4 =>
    SigmaRung.stage (fun t (j : Fin d) => Q t (fromMiddle i)^j.val)
      (fun t => Q t i.val) (fun t => p t i)
  refine ⟨⋃ i,R i,Set.finite_iUnion m,?_⟩
  intro H e u t y
  have r (i : Fin 4) (x : Q t (fromMiddle i)∈H) : Q t i.val∈H := by
    have z (s) (f : s∈R i) := u s (Set.mem_iUnion.mpr ⟨i,f⟩)
    have a : fromMiddle i ≤ 3 := by unfold fromMiddle;split <;> decide
    have g := h i H (fun s f => ⟨fun j => pow_mem (z s f _ a) _,z s f _ (by omega)⟩)
      t (fun j => pow_mem x _)
    rwa [e] at g
  have a : Q t 1∈H := b.elim (fun h => h ▸ y) (fun h => r 1 (by rw [h] at y;exact y))
  have c : Q t 2∈H := r 2 a
  intro i l
  interval_cases i
  · exact r 0 a
  · exact a
  · exact c
  exact r 3 c

#print axioms middle
end
end SigmaAxle

/-! The two middle pairs cannot be individually generic on the same family of directed equations. -/

namespace SigmaAxle
noncomputable section
open Filter Finset
open scoped Classical
open Module KaehlerDifferential IntermediateField
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaUltralog SigmaVojta
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeModel SigmaRelativeBudget SigmaIntersection
open SigmaPivots
open SigmaSieve (Chain)
open SigmaUltralog (Z N_ne)
variable {E J A I : Type} [Field E] [CharZero E]
variable {u : Ultrafilter ℕ} {s : ℕ → A → ℕ}
variable {T : ℕ → Type} {q a : ∀ n,T n → ℕ → ℕ} {lvl : ℕ → ℕ} {k j d : ℕ}
variable {P : ℕ → Fin 4 → Fin d × Fin d → ℚ}
open SigmaRung (small)

def reads (P : Fin 4 → Fin d × Fin d → ℚ) (q : ℕ → ℕ) :=
  regular P (fun i => (q i:ℚ))

def pair (k : ℕ) (q a : ℕ → ℕ) := point (fun _ => q k) (fun _ => a k)

theorem avoid [∀ n,Nonempty (T n)] (l : ∀ n,n≤ lvl n)
    (w : ∀ n i,Chain (lvl n) 3 (a n i) (q n i)) (e : ∀ n i,reads (P n) (q n i)) (b : k=1 ∨ k=2)
    (sp : ∀ n,SigmaWide.Wide (fun i => pair k (q n i) (a n i)) n) : False := by
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have t : Tendsto (fun i : ℕ => i) (u : Filter ℕ) atTop := by
    change Filter.map id (u : Filter ℕ) ≤ (atTop : Filter ℕ)
    rw [Filter.map_id]
    exact Ultrafilter.of_le _
  have lm : Tendsto lvl u atTop := tendsto_atTop_mono l t
  let Q := fun f : ∀ n,T n => Z u (fun n => q n (f n))
  have r (f : ∀ n,T n) : regular (cast u P) (Q f) :=
    transfer (r:=fun n => q n (f n)) u (fun n => e n (f n))
  obtain ⟨R,o,z⟩ := middle Q r b
  let := o.fintype
  let p : ℕ → R × Fin 4 → ℕ := fun n j => q n (j.1.val n) j.2.val
  obtain ⟨S,v,h⟩ := SigmaPick.subset (Z u p)
  let s : ℕ → S → ℕ := fun n i => p n i
  let K := 5*Fintype.card S+1
  obtain ⟨f,g⟩ := SigmaWide.copies t s (fun n i => pair k (q n i) (a n i)) v sp K
  have pos (n) : 0 < lvl n := by
    let i : T n := Classical.arbitrary _
    have x := small (w n i) 0
    exact Nat.pos_of_ne_zero fun h0 => by rw [h0,zero_pow (by decide)] at x;omega
  let U₀ := fun n i => q n (f i n)
  let U₁ := fun n i => a n (f i n)
  have g₀ := independent (s:=s) (q:=fun n i _ => U₀ n i k) (a:=fun n i _ => U₁ n i k) g
  apply obstruction_at (d:=5) (k:=k) (s:=s) (q:=U₀) (a:=U₁)
    lm pos (fun n i => w n (f i n)) (fun n i => small (w n (i.val.1.val n)) i.val.2)
    (by omega) _ (by rw [Fintype.card_fin]) g₀
  have b₀ (a) (m : a∈R) (i) (j : i≤3) : Q a i∈stage u s U₀ k :=
    shared_sub u s (fun n i _ => U₀ n i k) (h (⟨a,m⟩,⟨i,by omega⟩))
  exact fun i => z _ (acl_acl _) b₀ (f i) (axis (Z u (anchor s (col U₀ k))) (.inr i))

#print axioms avoid
end
end SigmaAxle

/-! Either interior pair has a uniform curve when all four directed equations hold. -/

namespace SigmaAxle
noncomputable section
open Filter Finset
open scoped Classical
open SigmaPivots (matrix matrix_ne evaluate)
open SigmaLong (eqn eqn_bi)
open SigmaAtlas (Bidegree ZeroAt)
open SigmaSieve (Chain)
open MvPolynomial

abbrev Packet (N : ℕ) {d : ℕ} (p : Fin 4 → Fin d × Fin d → ℚ) :=
  {z : (ℕ → ℕ) × (ℕ → ℕ) // Chain N 3 z.2 z.1 ∧ reads p z.1}

def Law (k D N : ℕ) {d : ℕ} (p : Fin 4 → Fin d × Fin d → ℚ) :=
  ∃ P : MvPolynomial Bool ℚ, P ∈ restrictDegree Bool ℚ D ∧ P≠0 ∧
    ∀ q a,Chain N 3 a q → reads p q → aeval (SigmaPaint.point (pair k q a)) P=0

lemma wide {k D N d : ℕ} {p : Fin 4 → Fin d × Fin d → ℚ} (h : ¬ Law k D N p) :
    SigmaWide.Wide (fun z : Packet N p => pair k z.1.1 z.1.2) D := by
  intro P b c
  by_contra! a
  exact h ⟨P,b,c,fun q r e f => a ⟨(q,r),e,f⟩⟩

theorem relation (d k : ℕ) (b : k=1 ∨ k=2) : ∃ D : ℕ,∀ N≥ D,∀ p : Fin 4 → Fin d × Fin d → ℚ,Law k D N p := by
  by_contra! h
  choose lvl v p g using h
  let T n := Packet (lvl n) (p n)
  have : ∀ n,Nonempty (T n) := by
    intro n
    have w : (1 : MvPolynomial Bool ℚ) ∈ restrictDegree Bool ℚ n := by
      rw [mem_restrictDegree]
      simp
    obtain ⟨z,_⟩ := wide (g n) 1 w one_ne_zero
    exact ⟨z⟩
  exact avoid (T:=T) (P:=p) (q:=fun _ z => z.1.1) (a:=fun _ z => z.1.2)
    v (fun _ z => z.2.1) (fun _ z => z.2.2) b (fun n => wide (g n))

open Polynomial in
theorem curve (d k : ℕ) (b : k=1 ∨ k=2) : ∃ n : ℕ,∀ᶠ N : ℕ in atTop,∀ p : Fin 4 → Fin d × Fin d → ℚ,
    ∃ Y : Polynomial (ℤ[X]), Bidegree n Y ∧
      ∀ a q,Chain N 3 a q → reads p q → ZeroAt Y (q k) (a k) := by
  obtain ⟨D,t₀⟩ := relation d k b
  refine ⟨D+1+1,?_⟩
  filter_upwards [eventually_ge_atTop D] with N l
  intro p
  obtain ⟨P,h,i,t⟩ := t₀ N l p
  refine ⟨eqn (matrix D P),eqn_bi (matrix_ne h i),?_⟩
  intro a q g w
  exact SigmaLong.zero ((evaluate h (fun _ => q k) (fun _ => a k)).symm.trans (t _ _ g w))

#print axioms wide
#print axioms relation
#print axioms curve
end
end SigmaAxle

/-! A nonzero plane equation has at most twice the degree bound many inputs with an identically zero specialization in either direction. -/

namespace SigmaAxle
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaAtlas (ZeroAt Bidegree)
open SigmaSieve (Chain)
open SigmaMoving (series series_deg series_coeff series_at)
open SigmaRung (slot frame)
variable {N M i j m n s k L d : ℕ} {a q : ℕ → ℕ}
variable {P : Fin d × Fin d → ℚ} {V : Finset ℕ}
open SigmaPinned (part)

def edge (P : Fin d × Fin d → ℚ) (q r : ℕ) :=
  SigmaRung.zero P (frame (fun i => (q:ℚ)^i.val) (r:ℚ))

def good (P : Fin d × Fin d → ℚ) (q : ℕ) :=
  ∃ j,slot P (fun i => (q:ℚ)^i.val) j≠0

lemma reverse (e : edge P i j) : edge (P ∘ Prod.swap) j i := by
  unfold edge SigmaRung.zero frame at *
  rw [sum_comm]
  simpa only [Function.comp_apply,Prod.swap_prod_mk,mul_comm] using e

lemma bad (p : P≠0) :
    ∃ V : Finset ℕ,V.card≤ d ∧ ∀ q,q∉V → good P q := by
  obtain ⟨⟨i,j⟩,b⟩ := Function.ne_iff.mp p
  let A := series (fun t => P (t,j))
  have a : A≠0 := by
    intro h
    have e : A.coeff i.val=P (i,j) := series_coeff _ _
    rw [h,coeff_zero] at e
    exact b e.symm
  refine ⟨A.roots.toFinset.image (fun r => r.num.toNat),card_image_le.trans
    ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans (series_deg _))),?_⟩
  intro q h
  refine ⟨j,fun z => h (mem_image.mpr ⟨q,Multiset.mem_toFinset.mpr ((mem_roots a).mpr ?_),
    by simp⟩)⟩
  rw [IsRoot.def,show A=series (fun t => P (t,j)) from rfl,series_at]
  simpa only [slot,mul_comm] using z

def regularAt (P : Fin d × Fin d → ℚ) (q : ℕ) :=
  good P q ∧ good (P ∘ Prod.swap) q

lemma marked (p : P≠0) :
    ∃ V : Finset ℕ,V.card≤ d+d ∧ ∀ q,q∉V → regularAt P q := by
  have b : P ∘ Prod.swap≠0 := by
    intro e
    exact p (funext fun z => congrFun e z.swap)
  obtain ⟨T,h,v⟩ := bad p
  obtain ⟨U,g,w⟩ := bad b
  refine ⟨T∪U,(card_union_le _ _).trans (Nat.add_le_add h g),fun q t => ?_⟩
  simp only [mem_union,not_or] at t
  exact ⟨v _ t.1,w _ t.2⟩

#print axioms reverse
#print axioms bad
#print axioms marked
end
end SigmaAxle

/-! One bounded-degree equation marks every exceptional base. -/

namespace SigmaAxle
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaAtlas (ZeroAt Bidegree)
open SigmaSieve (Chain)
open SigmaMoving (series series_deg series_coeff series_at)
open SigmaRung (slot frame)
variable {N M i j m n s k L d : ℕ} {a q : ℕ → ℕ}
variable {P : Fin d × Fin d → ℚ} {V : Finset ℕ}
open SigmaPinned (part)

def panel (P : Fin d × Fin d → ℚ) : Fin 4 → Fin d × Fin d → ℚ :=
  ![P ∘ Prod.swap,P ∘ Prod.swap,P,P]

lemma four (e : ∀ i<3,edge P (q i) (q (i+1)))
    (h : regularAt P (q 1)) (g : regularAt P (q 2)) : reads (panel P) q := by
  intro i
  fin_cases i
  · exact ⟨reverse (e 0 (by decide)),h.2⟩
  · exact ⟨reverse (e 1 (by decide)),g.2⟩
  · exact ⟨e 1 (by decide),h.1⟩
  exact ⟨e 2 (by decide),g.1⟩

def mark (v : ℕ) : Polynomial (ℤ[X]) := C (X-C (v:ℤ))

lemma marked_eq (h : V.card≤ d) :
    ∃ Y : Polynomial (ℤ[X]),Bidegree (d*2+1) Y ∧ ∀ q∈V,∀ a,ZeroAt Y q a := by
  have e (v : ℕ) : Bidegree 2 (mark v) := by
    refine ⟨C_ne_zero.mpr (X_sub_C_ne_zero _),by rw [mark,natDegree_C]; decide,?_⟩
    intro i
    by_cases w : i=0
    · rw [mark,w,coeff_C_zero,natDegree_X_sub_C]; decide
    simp [mark,coeff_C,w]
  obtain ⟨b,t⟩ := SigmaRung.combine mark V e
  have l := Nat.add_le_add_right (Nat.mul_le_mul_right 2 h) 1
  refine ⟨_,⟨b.1,b.2.1.trans_le l,fun i => (b.2.2 i).trans_le l⟩,?_⟩
  intro q w a
  refine t _ _ ⟨q,w,?_⟩
  rw [ZeroAt,mark,evalEval_C,eval_sub,eval_X,eval_C,sub_self]

#print axioms four
#print axioms marked_eq
end
end SigmaAxle

/-! Only a center flanked by two exceptional bases can fail the common curve test. -/

namespace SigmaAxle
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaAtlas (ZeroAt Bidegree)
open SigmaSieve (Chain)
open SigmaMoving (series series_deg series_coeff series_at)
open SigmaRung (slot frame)
variable {N M i j m n s k L d : ℕ} {a q : ℕ → ℕ}
variable {P : Fin d × Fin d → ℚ} {V : Finset ℕ}
open SigmaPinned (part)
open SigmaRung (run multiply cut)
variable {Y Z W : Polynomial (ℤ[X])}

def test (N : ℕ) (P : Fin d × Fin d → ℚ) (V : Finset ℕ) (Y : Polynomial (ℤ[X])) :=
  ∀ a q,Chain N 4 a q → (∀ i<4,edge P (q i) (q (i+1))) →
    q 1∉V ∨ q 3∉V → ZeroAt Y (q 2) (a 2)

lemma center (r : ∀ q,q∉V → regularAt P q)
    (y : ∀ a q,Chain N 3 a q → reads (panel P) q → ZeroAt Y (q 1) (a 1))
    (z : ∀ a q,Chain N 3 a q → reads (panel P) q → ZeroAt Z (q 2) (a 2))
    (w : ∀ q∈V,∀ a,ZeroAt W q a) : test N P V (W*(Y*Z)) := by
  intro a q h e v
  rw [ZeroAt,evalEval_mul,evalEval_mul]
  by_cases b : q 2∈V
  · exact mul_eq_zero_of_left (w _ b _) _
  apply mul_eq_zero_of_right
  rcases v with l|l
  · apply mul_eq_zero_of_right
    exact z a q ⟨fun i _ => h.1 i (by omega),fun i _ => h.2 i (by omega)⟩
      (four (fun i _ => e i (by omega)) (r _ l) (r _ b))
  apply mul_eq_zero_of_left
  exact y _ _ (cut (i:=1) h (by decide))
    (four (fun i _ => e (1+i) (by omega)) (r _ b) (r _ l))

theorem inspect (d : ℕ) : ∃ n : ℕ,∀ᶠ N : ℕ in atTop,∀ P : Fin d × Fin d → ℚ,
    P≠0 → ∃ V : Finset ℕ,V.card≤ d+d ∧
    ∃ Y : Polynomial (ℤ[X]),Bidegree n Y ∧ test N P V Y := by
  obtain ⟨m,e⟩ := curve d 1 (by simp)
  obtain ⟨k,f⟩ := curve d 2 (by simp)
  refine ⟨(d+d)*2+1+(m+k),?_⟩
  filter_upwards [e,f] with N h g
  intro P p
  obtain ⟨V,b,r⟩ := marked p
  obtain ⟨W,t,w⟩ := marked_eq b
  obtain ⟨Y,o,y⟩ := h (panel P)
  obtain ⟨Z,u,z⟩ := g (panel P)
  exact ⟨V,b,_,multiply t (multiply o u),center r y z w⟩

#print axioms center
#print axioms inspect
end
end SigmaAxle

/-! Combine the curve list and the pairs coming from prescribed bases two positions apart. -/

namespace SigmaAxle
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaAtlas (ZeroAt Bidegree)
open SigmaSieve (Chain)
open SigmaMoving (series series_deg series_coeff series_at)
open SigmaRung (slot frame)
variable {N M i j m n s k L d : ℕ} {a q : ℕ → ℕ}
variable {P : Fin d × Fin d → ℚ} {V : Finset ℕ}
open SigmaPinned (part)
open SigmaRung (run multiply cut)
variable {Y Z W : Polynomial (ℤ[X])}
variable {D : ℕ × ℕ → Finset (ℕ × ℕ)} {S : Finset (ℕ × ℕ)}

lemma factor {x y z t u v : ℕ} (b : x^(u*t)≤N) (r : y^t≤N^v)
    (e : 1+v*u=t*t) (f : z≤x*y) (o : t≠0) : z^u≤N^t := by
  apply (Nat.pow_le_pow_iff_left o).mp
  rw [←pow_mul]
  apply (Nat.pow_le_pow_left f _).trans
  rw [mul_pow,show y^(u*t)=(y^t)^u by rw [←pow_mul,mul_comm]]
  apply (Nat.mul_le_mul b (Nat.pow_le_pow_left r _)).trans
  rw [←pow_mul,←pow_succ',←pow_mul,add_comm (v*u),e]

lemma union_size (p : 0< N) (h : (1+(d+d)*(d+d))^(97*96)≤ N)
    (v : V.card≤ d+d) (s : S.card^25≤ N^24) (b : ∀ i,(D i).card^96≤ N^95) :
    (S ∪ (V ×ˢ V).biUnion D).card^97≤ N^96 := by
  let R := Nat.nthRoot 96 (N^95)
  have a : S.card≤ R := by
    apply (Nat.le_nthRoot_iff (by decide : (96:ℕ)≠0)).mpr
    apply (Nat.pow_le_pow_iff_left (by decide : (25:ℕ)≠0)).mp
    rw [←pow_mul,mul_comm (96:ℕ),pow_mul]
    apply (Nat.pow_le_pow_left s _).trans
    rw [←pow_mul,←pow_mul]
    apply Nat.pow_le_pow_right p
    decide
  have r : R^96≤ N^95 := (Nat.le_nthRoot_iff (by decide : (96:ℕ)≠0)).mp le_rfl
  have m : (S ∪ (V ×ˢ V).biUnion D).card≤(1+(d+d)*(d+d))*R := by
    apply (card_union_le _ _).trans
    rw [add_mul,one_mul]
    apply Nat.add_le_add a
    apply (card_biUnion_le_card_mul _ _ R (fun i _ =>
      (Nat.le_nthRoot_iff (by decide : (96:ℕ)≠0)).mpr (b i))).trans
    rw [card_product]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul v v)
  exact factor h r (by decide) m (by decide)

#print axioms union_size
end
end SigmaAxle

/-! Every segment on one equation either meets the curve list or has two prescribed bases two positions apart. -/

namespace SigmaAxle
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaAtlas (ZeroAt Bidegree)
open SigmaSieve (Chain)
open SigmaMoving (series series_deg series_coeff series_at)
open SigmaRung (slot frame)
variable {N M i j m n s k L d : ℕ} {a q : ℕ → ℕ}
variable {P : Fin d × Fin d → ℚ} {V : Finset ℕ}
open SigmaPinned (part)
open SigmaRung (run multiply cut)
variable {Y Z W : Polynomial (ℤ[X])}
variable {D : ℕ × ℕ → Finset (ℕ × ℕ)} {S : Finset (ℕ × ℕ)}

def segment (P : Fin d × Fin d → ℚ) (q : ℕ → ℕ) (s L : ℕ) :=
  ∀ i,s≤ i → i< s+L → edge P (q i) (q (i+1))

lemma apply_test (f : test N P V Y) (h : Chain N M a q) (u : s+(L+4)≤ M)
    (e : segment P q s (L+4)) (g : SigmaAtlas.AllSegments N L Y S)
    (w : ∀ p : ℕ × ℕ,SigmaSeparated.Starts N p.1 p.2 (D p)) :
    ∃ i,s≤ i ∧ i< s+(L+4) ∧
      (q i,a i)∈S ∪ (V ×ˢ V).biUnion D := by
  by_cases o : ∃ i,s≤ i ∧ i+4≤ s+(L+4) ∧ (q i,q (i+2))∈V ×ˢ V
  · obtain ⟨i,m,t,v⟩ := o
    have z := w (q i,q (i+2)) _ _ ((run h).part (i:=i) (by omega)) rfl rfl
    exact ⟨i,m,by omega,mem_union_right _ (mem_biUnion.mpr ⟨_,v,z⟩)⟩
  have c : SigmaAtlas.Inside Y q a (s+2) L := by
    intro i j
    have r : Chain N 4 (part a (s+i)) (part q (s+i)) :=
      ⟨fun k _ => h.1 (s+i+k) (by omega),fun k _ => h.2 (s+i+k) (by omega)⟩
    have v : q (s+i+1)∉V ∨ q (s+i+3)∉V := by
      by_contra! x
      exact o ⟨s+i+1,by omega,by omega,mem_product.mpr x⟩
    rw [show s+2+i=s+i+2 by omega]
    exact f _ _ r (fun k _ => e (s+i+k) (by omega) (by omega)) v
  obtain ⟨i,t,y,l⟩ := g M _ _ (run h) (s+2) (by omega)
    (h.1 _ (by omega)).2.2.2.2.1 (h.1 _ (by omega)).2.2.2.2.1 c
  exact ⟨i,by omega,by omega,mem_union_left _ l⟩

#print axioms apply_test
end
end SigmaAxle

/-! The lists cover all segments on any one nonzero equation of bounded bidegree. -/

namespace SigmaAxle
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaAtlas (ZeroAt Bidegree)
open SigmaSieve (Chain)
open SigmaMoving (series series_deg series_coeff series_at)
open SigmaRung (slot frame)
variable {N M i j m n s k L d : ℕ} {a q : ℕ → ℕ}
variable {P : Fin d × Fin d → ℚ} {V : Finset ℕ}
open SigmaPinned (part)
open SigmaRung (run multiply cut)
variable {Y Z W : Polynomial (ℤ[X])}
variable {D : ℕ × ℕ → Finset (ℕ × ℕ)} {S : Finset (ℕ × ℕ)}

theorem pairs (d : ℕ) : ∃ L : ℕ,0< L ∧
    ∀ᶠ N : ℕ in atTop,∀ P : Fin d × Fin d → ℚ,P≠0 →
    ∃ U : Finset (ℕ × ℕ),U.card^97≤ N^96 ∧
    ∀ M a q,Chain N M a q → ∀ s,s+L≤ M → segment P q s L →
      ∃ i,s≤ i ∧ i< s+L ∧ (q i,a i)∈U := by
  obtain ⟨n,e⟩ := inspect d
  obtain ⟨L,_,f⟩ := SigmaAtlas.uniform n
  refine ⟨L+4,by omega,?_⟩
  filter_upwards [e,f,SigmaSkipping.bound,eventually_gt_atTop 0,
    eventually_ge_atTop ((1+(d+d)*(d+d))^(97*96))] with N r t w p h
  intro P b
  obtain ⟨V,v,Y,l,g⟩ := r _ b
  obtain ⟨S,_,u,m⟩ := t _ l
  choose D a₀ a₁ using fun z : ℕ × ℕ => w z.1 z.2
  exact ⟨_,union_size p h v u a₀,fun _ _ _ c _ o x => apply_test g c o x m a₁⟩

theorem differences (d : ℕ) : ∃ L : ℕ,0< L ∧
    ∀ᶠ N : ℕ in atTop,∀ P : Fin d × Fin d → ℚ,P≠0 →
    ∃ U : Finset (ℤ × ℤ),U.card^97≤ N^96 ∧
    ∀ M a q,Chain N M a q → ∀ s,s+L≤ M → segment P q s L →
      ∃ i,s≤ i ∧ i< s+L ∧ SigmaRung.diff q a i∈U := by
  obtain ⟨L,b,r⟩ := pairs d
  refine ⟨L,b,?_⟩
  filter_upwards [r] with N h
  intro P p
  obtain ⟨U,o,w⟩ := h _ p
  refine ⟨U.image SigmaRung.change,(Nat.pow_le_pow_left card_image_le _).trans o,?_⟩
  intro M a q c s l v
  obtain ⟨i,t,g,j⟩ := w _ _ _ c s l v
  refine ⟨i,t,g,mem_image.mpr ⟨_,j,?_⟩⟩
  rw [SigmaRung.change,SigmaSieve.definite (c.edge (i:=i) (by omega))]
  rfl

#print axioms pairs
#print axioms differences
end
end SigmaAxle

/-! A short list of possible equations still gives a power saving even if the chosen segment and equation depend on the chain. -/

namespace SigmaAxle
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaAtlas (ZeroAt Bidegree)
open SigmaSieve (Chain)
open SigmaMoving (series series_deg series_coeff series_at)
open SigmaRung (slot frame)
variable {N M i j m n s k L d : ℕ} {a q : ℕ → ℕ}
variable {P : Fin d × Fin d → ℚ} {V : Finset ℕ}
open SigmaPinned (part)
open SigmaRung (diff)
variable {A : Finset (Fin d × Fin d → ℚ)}

lemma budget {F : (Fin d × Fin d → ℚ) → Finset (ℤ × ℤ)}
    (h : A.card^194≤ N) (g : ∀ P∈A,(F P).card^97≤ N^96) :
    (A.biUnion F).card^194≤ N^193 := by
  rcases A.eq_empty_or_nonempty with e|l
  · simp [e]
  obtain ⟨P,t,b⟩ := exists_max_image A (fun P => (F P).card) l
  apply (Nat.pow_le_pow_left (card_biUnion_le_card_mul _ _ _ b) _).trans
  rw [mul_pow,show (F P).card^194=((F P).card^97)^2 by rw [←pow_mul]]
  apply (Nat.mul_le_mul h (Nat.pow_le_pow_left (g P t) _)).trans
  rw [←pow_mul,←pow_succ']

theorem lists (d : ℕ) : ∃ L : ℕ,0< L ∧
    ∀ᶠ N : ℕ in atTop,∀ A : Finset (Fin d × Fin d → ℚ),A.card^194≤ N →
    ∃ S : Finset (ℤ × ℤ),S.card^194≤ N^193 ∧
    ∀ M a q,Chain N M a q → ∀ s,s+L≤ M →
      (∃ P∈A,P≠0 ∧ segment P q s L) →
      ∃ i,s≤ i ∧ i< s+L ∧ diff q a i∈S := by
  obtain ⟨L,l,g⟩ := differences d
  refine ⟨L,l,?_⟩
  filter_upwards [g] with N h
  intro A b
  have p (P : Fin d × Fin d → ℚ) :
      ∃ U : Finset (ℤ × ℤ),U.card^97≤ N^96 ∧
      ∀ M a q,Chain N M a q → ∀ s,s+L≤ M → P≠0 → segment P q s L →
        ∃ i,s≤ i ∧ i< s+L ∧ diff q a i∈U := by
    by_cases e : P=0
    · exact ⟨∅,by simp,fun _ _ _ _ _ _ r => (r e).elim⟩
    obtain ⟨U,v,w⟩ := h P e
    exact ⟨_,v,fun M a q c s y _ => w M a q c s y⟩
  choose F v w using p
  refine ⟨_,budget b (fun i _ => v i),?_⟩
  rintro M a q c s u ⟨P,t,e,r⟩
  obtain ⟨i,o,l,z⟩ := w P M a q c s u e r
  exact ⟨i,o,l,mem_biUnion.mpr ⟨_,t,z⟩⟩

#print axioms budget
#print axioms lists
end
end SigmaAxle

/-! A sufficient condition involving only plane equations on segments of the sequence of square bases. -/

namespace SigmaAxle
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaAtlas (ZeroAt Bidegree)
open SigmaSieve (Chain)
open SigmaMoving (series series_deg series_coeff series_at)
open SigmaRung (slot frame)
variable {N M i j m n s k L d : ℕ} {a q : ℕ → ℕ}
variable {P : Fin d × Fin d → ℚ} {V : Finset ℕ}
open SigmaPinned (part)
open SigmaRung (diff)
variable {A : Finset (Fin d × Fin d → ℚ)}

def Windows : Prop :=
  ∃ d : ℕ,∀ L : ℕ,0< L → ∃ M : ℕ,L≤ M ∧
    ∀ᶠ N : ℕ in atTop,∃ A : Finset (Fin d × Fin d → ℚ),A.card^194≤ N ∧
    ∀ a q,Chain N M a q → ∃ s,s+L≤ M ∧ ∃ P∈A,P≠0 ∧ segment P q s L

def H2 : Prop :=
  ∃ L d N₀ : ℕ, 0 < L ∧ 0 < d ∧ ∀ N ≥ N₀, ∃ S : Finset (ℤ × ℤ),
    S.card^(d+1) ≤ N^d ∧
    ∀ a r : ℕ → ℕ,
      (∀ i ≤ L, (a i).Prime ∧ (r i).Prime ∧ a i ≠ r i ∧
        a i % 12 = 1 ∧ r i % 3 = 2 ∧ N < a i ∧ N < r i ∧ a i * r i^2 ≤ N^5) →
      (∀ i < L, a (i+1) * r (i+1)^2 + 1 = (a i+1) * (r i^2+r i+1)) →
      ∃ i < L, ((r (i+1):ℤ)-r i, (a (i+1):ℤ)-a i) ∈ S

theorem criterion (p : Windows) : H2 := by
  obtain ⟨d,h⟩ := p
  obtain ⟨L,l,v⟩ := lists d
  obtain ⟨M,m,g⟩ := h L l
  obtain ⟨T,r⟩ := eventually_atTop.mp (v.and g)
  refine ⟨M,193,T,l.trans_le m,by decide,?_⟩
  intro N n
  obtain ⟨e,A,b,w⟩ := r N n
  obtain ⟨S,c,t⟩ := e A b
  refine ⟨S,c,?_⟩
  intro a q j k
  have u : Chain N M a q := ⟨j,k⟩
  obtain ⟨s,f,z⟩ := w a q u
  obtain ⟨i,_,o,y⟩ := t _ _ _ u s f z
  exact ⟨i,o.trans_le f,y⟩

#print axioms criterion
end
end SigmaAxle
