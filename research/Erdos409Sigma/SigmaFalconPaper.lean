import SigmaFinchPaper

/-! Pass guard and integer constraints through the whole prefix. -/

/-! From a listed input at any short offset produce two listed slots, all divisors and the exact successor. -/

namespace SigmaFalcon
noncomputable section
open Filter Finset SigmaLookup
open scoped Classical
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open SigmaTables (constants plain)
open SigmaQuint (Offset span)
open SigmaIris (current after outputs)
open SigmaBay (origin)
open SigmaTri (field)
open SigmaWidePath (Tables)
open SigmaPackBox (Low Fit width)
open SigmaPin (box Isolated Screen Eligible Narrow)
open SigmaProbes (lift form sample tensor)
open SigmaForecast (Vec Duo Machine Setup state)
open SigmaViolet (Frame)
variable {u : Ultrafilter ℕ} {V H K p x M a q r : ℕ → ℕ}
variable {l : Tendsto V u atTop} {T : Set (U u)}
variable {z : U u} {j : Offset u V} {d k m : ℕ}
variable {I : Type} {Z : I → U u}
variable {C : ℕ → Machine I d} {A B D : ℕ → Vec I} {e f g : ℕ → Duo I}
variable [Fintype I]
open SigmaHeron (Plan Reads val low ProdOK)
open SigmaRobin (Layout Picked)
variable {c h : ℕ} {R S : ℕ → Finset (Vec I)} {b n : ℕ → ℕ}
open SigmaRobin (Fits Window)
open SigmaFinch (Complements Displays rows)
open SigmaHeavy (Rough)
open SigmaForecast (readAt)

structure Round (L : ℕ) (C : Machine I d) (D X : Vec I) (n y : ℕ) (e f : Duo I) : Prop where
  input : form D X=n
  output : form (SigmaFinch.next C e f) X=y
  actual : ∃ b q a r,Layout L n b q a r ∧ readAt e X b q ∧ readAt f X a r
  fits : Fits L C D e f
  rough : Rough L n
  display : Displays (fun t => form t X) (rows C e f) n
  factors : Complements C D (rows C e f)
  left : e.2∈rows C e f
  right : f.2∈rows C e f

lemma inside {L n b q a r : ℕ} (w : Layout L n b q a r) : q∣n ∧ r∣n := by
  have p : q∣n := by
    rw [w.state]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2≠0)) _
  refine ⟨p,?_⟩
  rcases w.shape with h|h
  · rwa [←h.2]
  rw [w.state,h]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2≠0)) _) _

lemma rough (s : Window u V x p m) (j : Offset u V) :
    ∀ᶠ i in u,Rough (low m V i) (current x p j.val i) := by
  filter_upwards [s.rows j] with i t
  obtain ⟨_,_,v,e⟩ := t
  exact fun q a b => v.trans_lt (e.1 q a b)

theorem extend (s : Window u V x p m) (h : Plan l x p T k m Z C)
    (j : Offset u V) (v : Reads l Z D (current x p j.val)) :
    ∃ e f : ℕ → Duo I,Small u V plain e ∧ Small u V plain f ∧
      ∀ᶠ i in u,Round (low m V i) (C i) (D i) (sample Z i)
        (current x p j.val i) (after x p j.val i) (e i) (f i) := by
  obtain ⟨e,f,b,q,a,r,t⟩ := SigmaRobin.align s h j v
  have w := SigmaFinch.complete h (h.descend v (s.high j)) t
  have y := SigmaFinch.distinct l h.frame.free w.listed w.card
  have g := t.layout.mono fun _ d => inside d
  have g₁ := w.contains h t.left.2 (g.mono fun _ d => d.1)
  have g₂ := w.contains h t.right.2 (g.mono fun _ d => d.2)
  refine ⟨e,f,t.left.listed,t.right.listed,?_⟩
  filter_upwards [v.atPoint,t.layout,t.left.1.atPoint,t.left.2.atPoint,t.right.1.atPoint,
    t.right.2.atPoint,t.fits,w.holds,w.pairs h v,g₁,g₂,rough s j,y,SigmaPin.one h.setup.one]
    with i p₁ d b₁ q₁ a₁ r₁ u₀ v₁ v₂ v₃ v₄ t₀ h₀ o
  refine ⟨p₁,?_,⟨b i,q i,a i,r i,d,⟨b₁,q₁⟩,a₁,r₁⟩,u₀,t₀,v₁,v₂,v₃,v₄⟩
  have a₀ : 0< current x p j.val i := lt_trans zero_lt_one (s.chain.gt _)
  exact SigmaFinch.next_value v₁ h₀ o a₀.ne' (s.chain.edge _)

#print axioms inside
#print axioms rough
#print axioms extend
end
end SigmaFalcon

/-! Use the two previous slots to read the next input. Both queries depend only on earlier slots. -/

namespace SigmaFalcon
noncomputable section
open Filter Finset SigmaProbes SigmaMinor
open scoped Classical
open SigmaForecast (Vec Duo Machine readAt)
open SigmaRobin (Fits Layout first second)
open SigmaFinch (rows)
open SigmaIndex (Ratio Mark)
open SigmaCrane (Clear Path View keep cut Model)
open SigmaSwan (Guard)
variable {d k L n j i p a q b r : ℕ} {I : Type} [Fintype I]
variable {C : Machine I d} {W X Y O : Vec I} {e f : Duo I}
variable {D E : ℕ → Duo I} {x : ℕ → ℕ}

structure Engine (I : Type) (d : ℕ) where
  low : ℕ
  rule : Machine I d
  seed : Vec I
  mark : Vec I

variable {M : Engine I d}

def input (M : Engine I d) (D : ℕ → Duo I) : ℕ → Vec I
  | 0 => M.seed
  | j+1 => SigmaFinch.next M.rule (D (2*j)) (D (2*j+1))

def Engine.query (M : Engine I d) (D : ℕ → Duo I) (i : ℕ) :=
  let A := input M D (i/2)
  if i%2=0 then first M.low M.rule A else second M.low M.rule A (D (2*(i/2)))

def Engine.model (M : Engine I d) : Model I :=
  ⟨M.rule.box,M.low,M.mark,M.query⟩

lemma prior (M : Engine I d) (D : ℕ → Duo I) (h : 2*j≤ i) :
    input M (cut D i) j=input M D j := by
  cases j with
  | zero => rfl
  | succ j =>
    rw [input,input,cut,cut,ite_eq_left (by omega),ite_eq_left (by omega)]

lemma ask₁ (M : Engine I d) (D : ℕ → Duo I) (j : ℕ) :
    M.model.ask D (2*j)=first M.low M.rule (input M D j) := by
  change M.query (cut D (2*j)) _ = _
  simp only [Engine.query,show 2*j/2=j by omega,ite_eq_left (show 2*j%2=0 by omega),
    prior M D (le_refl _)]

lemma ask₂ (M : Engine I d) (D : ℕ → Duo I) (j : ℕ) :
    M.model.ask D (2*j+1)=second M.low M.rule (input M D j) (D (2*j)) := by
  change M.query (cut D (2*j+1)) _ = _
  simp only [Engine.query,show (2*j+1)/2=j by omega,
    ite_eq_right (show ¬(2*j+1)%2=0 by omega),prior M D (Nat.le_succ (2*j))]
  rw [cut,ite_eq_left (Nat.lt_succ_self _)]

#print axioms prior
#print axioms ask₁
#print axioms ask₂
end
end SigmaFalcon

/-! Every realized slot has a large prime root, a rough companion, and a permitted ratio. -/

namespace SigmaFalcon
noncomputable section
open Filter Finset SigmaProbes SigmaMinor
open scoped Classical
open SigmaForecast (Vec Duo Machine readAt)
open SigmaRobin (Fits Layout first second)
open SigmaFinch (rows)
open SigmaIndex (Ratio Mark)
open SigmaCrane (Clear Path View keep cut Model)
open SigmaSwan (Guard)
variable {d k L n j i p a q b r : ℕ} {I : Type} [Fintype I]
variable {C : Machine I d} {W X Y O : Vec I} {e f : Duo I}
variable {D E : ℕ → Duo I} {x : ℕ → ℕ}
variable {M : Engine I d}

def Run (M : Engine I d) (X : Vec I) (x : ℕ → ℕ) (D : ℕ → Duo I) (n : ℕ) :=
  ∀ j< n,Round M.low M.rule (input M D j) X (x j) (x (j+1)) (D (2*j)) (D (2*j+1))

def Slot (M : Engine I d) (X : Vec I) (D : ℕ → Duo I) (i : ℕ) :=
  View M.low (D i) X ∧
  (∃ q : ℕ,form (D i).2 X=q ∧ SigmaRobin.Root M.low q) ∧
  ∃ t,Ratio M.low (D i) (M.model.ask D i) t

lemma companion (v : Layout L n b q a r) : Clear L b := by
  have z := SigmaCrane.prime v.base v.large
  rcases v.shape with e|e
  · rwa [e.1]
  rw [e]
  exact z.mul (SigmaCrane.prime v.two.1 v.two.2.1).square

lemma Run.slots (h : Run M X x D n) (w : i<2*n) : Slot M X D i := by
  let j := i/2
  have y := h j (by unfold j;omega)
  obtain ⟨b,q,a,r,t,e,f⟩ := y.actual
  rcases show i=2*j ∨ i=2*j+1 by unfold j;omega with c|c
  · rw [c,Slot,ask₁]
    exact ⟨⟨b,q,companion t,t.one.1,t.one.2.1,e⟩,⟨q,e.2,t.one⟩,y.fits.1⟩
  rw [c,Slot,ask₂]
  exact ⟨⟨a,r,SigmaCrane.prime t.base t.large,t.two.1,t.two.2.1,f⟩,⟨r,f.2,t.two⟩,y.fits.2⟩

lemma Run.keep (h : Run M X x D n) : keep D (2*n) X := by
  intro i v
  obtain ⟨a,q,_,_,_,e,f⟩ := (h.slots v).1
  exact ⟨⟨a,by rw [Int.cast_natCast,e]⟩,q,by rw [Int.cast_natCast,f]⟩

#print axioms companion
#print axioms Run.slots
#print axioms Run.keep
end
end SigmaFalcon

/-! Each divisor row and the next input pass the same guard, without accumulating a precision loss. -/

namespace SigmaFalcon
noncomputable section
open Filter Finset SigmaProbes SigmaMinor
open scoped Classical
open SigmaForecast (Vec Duo Machine readAt)
open SigmaRobin (Fits Layout first second)
open SigmaFinch (rows)
open SigmaIndex (Ratio Mark)
open SigmaCrane (Clear Path View keep cut Model)
open SigmaSwan (Guard)
variable {d k L n j i p a q b r : ℕ} {I : Type} [Fintype I]
variable {C : Machine I d} {W X Y O : Vec I} {e f : Duo I}
variable {D E : ℕ → Duo I} {x : ℕ → ℕ}
variable {M : Engine I d}

variable [Fact p.Prime]

lemma Round.norm (h : Round L C W X n i e f) (s : p≤ L) (t : Y∈rows C e f) :
    padicNorm p (form Y X)=1 := by
  obtain ⟨v,a,b⟩ := h.display.1 Y t
  change form Y X=(v:ℚ) at b
  rw [b]
  exact (padicNorm.nat_eq_one_iff _).mpr fun g =>
    s.not_gt (h.rough _ (Fact.out : p.Prime).one_lt (g.trans a))

lemma Run.close (r : Run M X x D n) (w : form M.rule.one X=1)
    (g : Guard p M.rule.laws X M.rule.one M.seed Y) (v : p≤ M.low)
    (h : i<2*n) : padicNorm p (form (D i).2 X-form (D i).2 Y)<1 := by
  obtain ⟨T,_,a,b,c,d,t⟩ := g
  have step (j : ℕ) (h : j< n) (e : T (input M D j)) :
      ∀ z∈rows M.rule (D (2*j)) (D (2*j+1)),T z := by
    intro z y
    have k := r j h
    obtain ⟨f,l,m⟩ := k.factors z y
    exact (t _ _ _ e (by rw [w,padicNorm.one]) (k.norm v y) (k.norm v l) m).1
  have stable (j : ℕ) (h : j≤ n) : T (input M D j) := by
    induction j with
    | zero => exact a
    | succ j ih =>
      have w₀ := step j h (ih (by omega))
      rw [input,SigmaFinch.next]
      exact sum_induction _ T c b (fun z y => w₀ z (mem_of_mem_erase y))
  let j := i/2
  have u : j< n := by unfold j; omega
  have l := step j u (stable j u.le)
  apply d
  apply l
  rcases show i=2*j ∨ i=2*j+1 by unfold j;omega with y|y
  · rw [y]
    exact (r j u).left
  rw [y]
  exact (r j u).right

#print axioms Round.norm
#print axioms Run.close
end
end SigmaFalcon

/-! Every guarded rich prefix is a path in the determinant argument. -/

namespace SigmaFalcon
noncomputable section
open Filter Finset SigmaProbes SigmaMinor
open scoped Classical
open SigmaForecast (Vec Duo Machine readAt)
open SigmaRobin (Fits Layout first second)
open SigmaFinch (rows)
open SigmaIndex (Ratio Mark)
open SigmaCrane (Clear Path View keep cut Model)
open SigmaSwan (Guard)
variable {d k L n j i p a q b r : ℕ} {I : Type} [Fintype I]
variable {C : Machine I d} {W X Y O : Vec I} {e f : Duo I}
variable {D E : ℕ → Duo I} {x : ℕ → ℕ}
variable {M : Engine I d}

lemma Run.unit [Fact p.Prime] (r : Run M X x D n) (w : form M.rule.one X=1)
    (g : Guard p M.rule.laws X M.rule.one M.seed Y) (v : p≤ M.low)
    (h : i<2*n) : padicNorm p (form (D i).2 Y)=1 := by
  obtain ⟨q,t,b⟩ := (r.slots h).2.1
  have a := r.close w g v h
  let e := form (D i).2 X
  let f := form (D i).2 Y
  have u : padicNorm p e=1 := by
    rw [show e=q from t]
    exact SigmaDriver.primeNorm b.1 (v.trans_lt b.2.1)
  have z : padicNorm p (-(e-f))<1 := by rw [padicNorm.neg];exact a
  change padicNorm p f=1
  rw [show f=e+ -(e-f) by ring,padicNorm.add_eq_max_of_ne (u.trans_ne z.ne'),
    u,max_eq_left z.le]

lemma Run.mark (r : Run M X x D n) (w : form M.rule.one X=1)
    (g : Guard 3 M.rule.laws X M.rule.one M.seed M.mark) (v : 3≤ M.low)
    (h : i<2*n) : Mark M.mark (D i) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨q,t,b⟩ := (r.slots h).2.1
  have a := r.close w g v h
  have y : 3∣q+1 := by have := b.2.2;omega
  have s := (padicNorm.nat_lt_one_iff _ (p:=3)).mpr y
  rw [Nat.cast_add,Nat.cast_one,←t] at s
  let c := form (D i).2 X
  let d := form (D i).2 M.mark
  have u : padicNorm 3 (-(c-d))<1 := by rw [padicNorm.neg];exact a
  change padicNorm 3 (d+1)<1
  rw [show d+1=(c+1)+ -(c-d) by ring]
  exact padicNorm.nonarchimedean.trans_lt (max_lt s u)

lemma Run.path (r : Run M X x D n) (w : form M.rule.one X=1)
    (g : Guard 3 M.rule.laws X M.rule.one M.seed M.mark) (v : 3≤ M.low)
    (a : Bounded M.rule.box X) (b : Rich M.rule.box (SigmaCrane.keep D (2*n))) :
    Path M.model D (2*n) := by
  refine ⟨b,?_,fun _ h => r.mark w g v h,fun _ h => (r.slots h).2.2⟩
  intro i h
  exact ⟨X,a,SigmaCrane.trunc D h.le X r.keep,(r.slots h).1⟩

#print axioms Run.unit
#print axioms Run.mark
#print axioms Run.path
end
end SigmaFalcon

/-! Append a pair of rows at the next round without disturbing the previous preserves. -/

namespace SigmaFalcon
noncomputable section
open Filter Finset SigmaProbes SigmaMinor
open scoped Classical
open SigmaForecast (Vec Duo Machine readAt)
open SigmaRobin (Fits Layout first second)
open SigmaFinch (rows)
open SigmaIndex (Ratio Mark)
open SigmaCrane (Clear Path View keep cut Model)
open SigmaSwan (Guard)
variable {d k L n j i p a q b r : ℕ} {I : Type} [Fintype I]
variable {C : Machine I d} {W X Y O : Vec I} {e f : Duo I}
variable {D E : ℕ → Duo I} {x : ℕ → ℕ}
variable {M : Engine I d}

def append (D : ℕ → Duo I) (n : ℕ) (e f : Duo I) (j : ℕ) :=
  if j<2*n then D j else if j=2*n then e else f

omit [Fintype I] in
lemma preserves (D : ℕ → Duo I) (n : ℕ) (e f : Duo I) :
    SigmaCrane.Same D (append D n e f) (2*n) := by
  intro i t
  rw [append,ite_eq_left t]

lemma same (M : Engine I d) (h : SigmaCrane.Same D E (2*n)) (v : j≤ n) :
    input M D j=input M E j := by
  cases j with
  | zero => rfl
  | succ j => rw [input,input,h _ (by omega),h _ (by omega)]

lemma Run.transfer (h : Run M X x D n) (v : SigmaCrane.Same D E (2*n)) :
    Run M X x E n := by
  intro j t
  rw [←same M v t.le,←v _ (by omega),←v _ (by omega)]
  exact h j t

lemma Run.append (h : Run M X x D n)
    (r : Round M.low M.rule (input M D n) X (x n) (x (n+1)) e f) :
    Run M X x (SigmaFalcon.append D n e f) (n+1) := by
  intro j t
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ t) with a|a
  · subst j
    rw [←same M (preserves D n e f) le_rfl]
    simpa only [SigmaFalcon.append,ite_eq_right (not_lt.mpr (le_refl (2*n))),
      ite_true,ite_eq_right (by omega : ¬2*n+1<2*n),
      ite_eq_right (by omega : ¬2*n+1=2*n)] using r
  exact h.transfer (preserves D n e f) j a

lemma Run.current (h : Run M X x D n) (w : form M.seed X=x 0) :
    form (input M D n) X=x n := by
  cases n with
  | zero => exact w
  | succ n => exact (h n (Nat.lt_succ_self _)).output

#print axioms preserves
#print axioms same
#print axioms Run.transfer
#print axioms Run.append
#print axioms Run.current
end
end SigmaFalcon
