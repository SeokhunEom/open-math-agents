import SigmaShaleEngine

/-! Every tested divisor passes the same linear guards as the seed.
Prime-adic guards give units and the common real guard gives positivity. -/

namespace SigmaHolm
noncomputable section
open Filter Finset SigmaProbes SigmaMinor
open scoped Classical
open SigmaForecast (Vec Duo Machine readAt)
open SigmaShale (Fits Layout Root first second third)
open SigmaHarbourPacket (Round rows)
open SigmaIndex (Ratio)
open SigmaCairn (Clear Mark Path View keep cut Model)
open SigmaSwan (Guard)
variable {d k L n j i p a q b r c s : ℕ} {I : Type} [Fintype I]
variable {C : Machine I d} {W X Y O : Vec I} {e f g : Duo I}
variable {D E : ℕ → Duo I} {x : ℕ → ℕ}
variable {M : Engine I d}

lemma positive (h : Round L C W X n i e f g) (t : Y∈rows C e f g) : 0< form Y X := by
  obtain ⟨b,q,c,r,a,s,z,_⟩ := h.actual
  have hi : 0< c := by
    rcases z.tail with p|p
    · rw [p.1];exact z.base.pos
    rw [p];exact Nat.mul_pos z.base.pos (pow_pos z.three.1.pos _)
  have hb : 0< b := by
    rcases z.shape with p|p
    · rw [p.1];exact hi
    rw [p];exact Nat.mul_pos hi (pow_pos z.two.1.pos _)
  have hn : 0< n := by rw [z.state];exact Nat.mul_pos hb (pow_pos z.one.1.pos _)
  obtain ⟨v,d,w⟩ := h.display.1 Y t
  change form Y X=(v:ℚ) at w
  rw [w]
  exact_mod_cast Nat.pos_of_dvd_of_pos d hn

lemma norm [Fact p.Prime] (h : Round L C W X n i e f g) (s : p≤ L) (t : Y∈rows C e f g) :
    padicNorm p (form Y X)=1 := by
  obtain ⟨v,a,b⟩ := h.display.1 Y t
  change form Y X=(v:ℚ) at b
  rw [b]
  exact (padicNorm.nat_eq_one_iff _).mpr fun g =>
    s.not_gt (h.rough _ (Fact.out : p.Prime).one_lt (g.trans a))

lemma Run.passes (r : Run M X x D n) {T : Vec I → Prop}
    (a : T M.seed) (b : T 0) (c : ∀ e f,T e → T f → T (e+f))
    (step : ∀ j< n,T (input M D j) →
      ∀ z∈rows M.rule (D (3*j)) (D (3*j+1)) (D (3*j+2)),T z)
    (h : i<3*n) : T (D i).2 := by
  have stable (j : ℕ) (h : j≤ n) : T (input M D j) := by
    induction j with
    | zero => exact a
    | succ j ih =>
      have w₀ := step j h (ih (by omega))
      rw [input,SigmaHarbourPacket.next]
      exact sum_induction _ T c b (fun z y => w₀ z (mem_of_mem_erase y))
  let j := i/3
  have u : j< n := by unfold j; omega
  have l := step j u (stable j u.le)
  apply l
  rcases show i=3*j ∨ i=3*j+1 ∨ i=3*j+2 by unfold j;omega with y|y|y
  · rw [y];exact (r j u).left
  · rw [y];exact (r j u).middle
  rw [y];exact (r j u).right

lemma Run.close [Fact p.Prime] (r : Run M X x D n) (w : form M.rule.one X=1)
    (g : Guard p M.rule.laws X M.rule.one M.seed Y) (v : p≤ M.low)
    (h : i<3*n) : padicNorm p (form (D i).2 X-form (D i).2 Y)<1 := by
  obtain ⟨T,_,a,b,c,d,t⟩ := g
  apply d
  refine r.passes a b c ?_ h
  intro j h e z y
  have k := r j h
  obtain ⟨f,l,m⟩ := k.factors z y
  exact (t _ _ _ e (by rw [w,padicNorm.one]) (norm k v y) (norm k v l) m).1

lemma Run.unit [Fact p.Prime] (r : Run M X x D n) (w : form M.rule.one X=1)
    (g : Guard p M.rule.laws X M.rule.one M.seed Y) (v : p≤ M.low)
    (h : i<3*n) : padicNorm p (form (D i).2 Y)=1 := by
  obtain ⟨q,t,b⟩ := (r.slots h).2.1
  have a := r.close w g v h
  let e := form (D i).2 X
  let f := form (D i).2 Y
  have u : padicNorm p e=1 := by
    rw [show e=q from t]
    exact SigmaDriver.primeNorm b.1 (v.trans_lt b.2)
  have z : padicNorm p (-(e-f))<1 := by rw [padicNorm.neg];exact a
  change padicNorm p f=1
  rw [show f=e+ -(e-f) by ring,padicNorm.add_eq_max_of_ne (u.trans_ne z.ne'),
    u,max_eq_left z.le]

lemma Run.mark (r : Run M X x D n) (w : form M.rule.one X=1)
    (g : SigmaCairn.Guard M.rule.laws X M.rule.one M.seed M.mark)
    (h : i<3*n) : Mark M.mark (D i) := by
  obtain ⟨T,_,a,b,c,d,t⟩ := g
  obtain ⟨q,y,k⟩ := (r.slots h).2.1
  refine d _ (r.passes a b c ?_ h) (by rw [y];exact_mod_cast k.1.pos)
  intro j h e z y
  have u := r j h
  obtain ⟨f,l,m⟩ := u.factors z y
  exact (t _ _ _ e (by rw [w];exact zero_lt_one) (positive u y) (positive u l) m).1

lemma Run.path (r : Run M X x D n) (w : form M.rule.one X=1)
    (g : SigmaCairn.Guard M.rule.laws X M.rule.one M.seed M.mark)
    (a : Bounded M.rule.box X) (b : Rich M.rule.box (SigmaCairn.keep D (3*n))) :
    Path M.model D (3*n) := by
  refine ⟨b,?_,fun _ h => r.mark w g h,fun _ h => (r.slots h).2.2⟩
  intro i h
  exact ⟨X,a,SigmaCairn.trunc D h.le X r.keep,(r.slots h).1⟩

def append (D : ℕ → Duo I) (n : ℕ) (e f g : Duo I) (j : ℕ) :=
  if j<3*n then D j else if j=3*n then e else if j=3*n+1 then f else g

omit [Fintype I] in
lemma preserves (D : ℕ → Duo I) (n : ℕ) (e f g : Duo I) :
    SigmaCairn.Same D (append D n e f g) (3*n) := by
  intro i t
  rw [append,ite_eq_left t]

lemma same (M : Engine I d) (h : SigmaCairn.Same D E (3*n)) (v : j≤ n) :
    input M D j=input M E j := by
  cases j with
  | zero => rfl
  | succ j => rw [input,input,h _ (by omega),h _ (by omega),h _ (by omega)]

lemma Run.transfer (h : Run M X x D n) (v : SigmaCairn.Same D E (3*n)) :
    Run M X x E n := by
  intro j t
  rw [←same M v t.le,←v _ (by omega),←v _ (by omega),←v _ (by omega)]
  exact h j t

lemma Run.append (h : Run M X x D n)
    (r : Round M.low M.rule (input M D n) X (x n) (x (n+1)) e f g) :
    Run M X x (SigmaHolm.append D n e f g) (n+1) := by
  intro j t
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ t) with a|a
  · subst j
    rw [←same M (preserves D n e f g) le_rfl]
    simpa only [SigmaHolm.append,ite_eq_right (not_lt.mpr (le_refl (3*n))),
      ite_true,ite_eq_right (by omega : ¬3*n+1<3*n),ite_eq_right (by omega : ¬3*n+1=3*n),
      ite_eq_right (by omega : ¬3*n+2<3*n),ite_eq_right (by omega : ¬3*n+2=3*n),
      ite_eq_right (by omega : ¬3*n+2=3*n+1)] using r
  exact h.transfer (preserves D n e f g) j a

lemma Run.current (h : Run M X x D n) (w : form M.seed X=x 0) :
    form (input M D n) X=x n := by
  cases n with
  | zero => exact w
  | succ n => exact (h n (Nat.lt_succ_self _)).output

#print axioms positive
#print axioms norm
#print axioms Run.passes
#print axioms Run.close
#print axioms Run.unit
#print axioms Run.mark
#print axioms Run.path
#print axioms append
#print axioms preserves
#print axioms same
#print axioms Run.transfer
#print axioms Run.append
#print axioms Run.current

end
end SigmaHolm

