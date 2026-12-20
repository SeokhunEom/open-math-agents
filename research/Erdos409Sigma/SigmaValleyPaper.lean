import SigmaPulsePaper

/-! Work at a modulus dividing the leading coefficient of each reversal. -/

namespace SigmaValley
noncomputable section
open Polynomial SigmaOar SigmaHinge SigmaBend SigmaPulse
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g d A B C L V U T H : ℚ}
variable {ρ σ κ : ℚ} {k l : ℕ}

lemma twice_scale (s : Scale ρ u) : Near (2*ρ) u 0 := by
  refine Near.to_zero s.all.src ?_
  rw [Faint,Low,show u/(2*ρ)/2=u/4/ρ by ring]
  exact s.reach

lemma fourfold (h : Faint (2*ρ) x) (e : Four y) : Faint (8*ρ) (x*y) := by
  unfold Faint
  rw [show x*y/(8*ρ)=x/(2*ρ)*(y/4) by ring]
  exact Low.mul h e

lemma four_of (h : Faint (2*ρ) x) (g : whole ρ) (e : ρ≠0) : Four x := by
  have l : whole (x/(2*ρ)/2) := h
  unfold Four
  convert l.mul g using 1
  field_simp
  ring

lemma pack (h : Near (2*ρ) x 0) (j : Near (2*ρ) y 0) (g : whole ρ) (e : ρ≠0) :
    Near (8*ρ) (x*y) 0 :=
  .to_zero (h.src.mul j.src) (fourfold h.zero (four_of j.zero g e))

lemma pack_sq (h : Near (2*ρ) x 0) (g : whole ρ) (e : ρ≠0) :
    Near (8*ρ) (x^2) 0 := by rw [sq];exact pack h h g e

end
end SigmaValley

/-! The incoming state identity at its two lowest coefficients. -/

namespace SigmaValley
noncomputable section
open Polynomial SigmaOar SigmaHinge SigmaBend SigmaPulse
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g d A B C L V U T H : ℚ}
variable {ρ σ κ : ℚ} {k l : ℕ}

lemma low_terms (h : ∀ X : ℚ,(m*X+t)*(L*D X+f*X+g)^2+1=
    (cub A B C H X+1)*D X) : C+H+1=m*(L+g)^2+2*t*(L+f)*(L+g) := by
  let p := m*L^2-A
  let q := 2*m*L*(L+f)+t*L^2-A-B
  let r := m*((L+f)^2+2*L*(L+g))+2*t*L*(L+f)-A-B-C
  let s := 2*m*(L+f)*(L+g)+t*((L+f)^2+2*L*(L+g))-B-C-(H+1)
  let u := m*(L+g)^2+2*t*(L+f)*(L+g)-C-(H+1)
  let v := t*(L+g)^2+1-(H+1)
  have eqn (X : ℚ) : p*X^5+q*X^4+r*X^3+s*X^2+u*X+v=0 := by
    have z := h X
    simp only [p,q,r,s,u,v,cub,D] at z ⊢
    linear_combination z
  obtain ⟨_,_,_,_,e,_⟩ := zero5 _ _ _ _ _ _ eqn
  unfold u at e
  linarith

lemma bottom (e : Input P Q q a r m t) :
    P.coeff 1+P.coeff 0+1=m*Q.eval t^2+2*t*((Q.coeff 1+2*t*Q.coeff 2)*m)*Q.eval t := by
  have k := low_terms (A:=P.coeff 3) (B:=P.coeff 2) (C:=P.coeff 1) (H:=P.coeff 0)
    (m:=m) (t:=t) (L:=raw Q m) (f:=first Q m t) (g:=last Q m t)
    (fun x => by rw [←expand₂ e.quad,←expand e.cubic,e.map])
  rw [k,last,first]
  ring

end
end SigmaValley

/-! Every reversal agrees with its quadratic perturbation of negation. -/

namespace SigmaValley
noncomputable section
open Polynomial SigmaOar SigmaHinge SigmaBend SigmaPulse
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y a b q r p s t u v w m n f g d A B C L V U T H : ℚ}
variable (i : Input P Q q a r m t) (j : Output Q R a p n w)
variable {P' Q' R' : ℚ[X]} {q' a' r' m' t' p' n' w' : ℚ} {k : ℕ}
variable (z : Passage k R p P' q') (i' : Input P' Q' q' a' r' m' t')
variable (j' : Output Q' R' a' p' n' w')
variable {ρ σ κ : ℚ}

include i j

lemma mirror (g : whole ρ) (e : ρ≠0) (d : Scale ρ (Q.coeff 2))
    (h : Near (2*ρ) (Q.eval w) 0) : Regular (8*ρ) Q := by
  have l := (tan_unit i j).unit
  have t : whole (tangent₂ Q w) := l.le
  have k := j.reg
  have s := h.src
  have a := invert ((Low.twice s).plus one).unit
  have m := (S_unit s).unit.le
  obtain ⟨b,_,f,c⟩ := point j.terms s
  have v := (pack_sq h g e).zero
  have z : Near (2*ρ) w 0 := by
    rw [b]
    have n : whole (S (Q.eval w)) := m
    in_class
  have u := pack z (twice_scale d) g e
  have y : Near (8*ρ) (tangent₂ Q w) (-1) := by
    refine ⟨t,whole.one.neg,?_⟩
    rw [sub_neg_eq_add,f,div_eq_mul_inv]
    exact v.mul (by over_two)
  have r : Near (8*ρ) (Q.eval w-w*tangent₂ Q w) 0 := by
    refine Near.to_zero (by over_two) ?_
    rw [c,pow_succ,div_eq_mul_inv]
    exact (v.mul s).mul (by over_two)
  constructor
  · rw [show Q.coeff 0=Q.eval w-w*tangent₂ Q w+w*(w*Q.coeff 2) by
      rw [tangent₂,SigmaTurning.expansion j.quad];unfold SigmaTurning.quadEval;ring]
    in_class
  rw [show Q.coeff 1=tangent₂ Q w-2*(w*Q.coeff 2) by rw [tangent₂];ring]
  in_class

end
end SigmaValley

/-! Precision at the right hand cubic depends only on the squared contact. -/

namespace SigmaValley
noncomputable section
open Polynomial SigmaOar SigmaHinge SigmaBend SigmaPulse
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y a b q r p s t u v w m n f g d A B C L V U T H : ℚ}
variable (i : Input P Q q a r m t) (j : Output Q R a p n w)
variable {P' Q' R' : ℚ[X]} {q' a' r' m' t' p' n' w' : ℚ} {k : ℕ}
variable (z : Passage k R p P' q') (i' : Input P' Q' q' a' r' m' t')
variable (j' : Output Q' R' a' p' n' w')
variable {ρ σ κ : ℚ}

include i j

lemma returning (g : whole ρ) (e : ρ≠0) (d : Scale ρ (Q.coeff 2))
    (h : Faint (2*ρ) (Q.eval w^2)) : Regular (8*ρ) P := by
  have z := twice_scale d
  obtain ⟨b,c⟩ := reflect_base i j z h
  obtain ⟨f,l⟩ := reflect_map i j z h
  have a : Near (2*ρ) (Q.eval t) 0 := by
    rw [SigmaTurning.expansion j.quad]
    unfold SigmaTurning.quadEval
    in_class
  have v := pack_sq a g e
  have k := pack f a g e
  have u := f.src
  have r := l.src
  have s := b.src
  have y := z.src
  have w₀ : Near (8*ρ) (P.coeff 0) 0 := by
    rw [const_in i]
    in_class
  refine ⟨w₀,?_⟩
  rw [show P.coeff 1=m*Q.eval t^2+2*(t*Q.eval t)*((Q.coeff 1+2*t*Q.coeff 2)*m)
    -P.coeff 0-1 by linear_combination bottom i]
  in_class

end
end SigmaValley

/-! The first two coefficients at an ordinary contact gain another two bits. -/

namespace SigmaValley
noncomputable section
open Polynomial SigmaOar SigmaHinge SigmaBend SigmaPulse
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g d A B C L V U T H : ℚ}
variable {ρ σ κ : ℚ} {k l : ℕ}

lemma flat (h : Near (8*ρ) (w^2) 0) (y : whole w) :
    Near (8*ρ) (Hc w) 1 ∧ Near (8*ρ) (S w-1+w) 0 := by
  have o : whole (S w) := (S_unit y).unit.le
  have n := nz w
  constructor
  · rw [show Hc w=1-w^2*((w^2+2*w+3)*S w^2) by
      unfold Hc S
      field_simp
      unfold D
      ring]
    in_class
  rw [show S w-1+w=w^2*(w*S w) by
    unfold S
    field_simp
    unfold D
    ring]
  in_class

lemma turn_back (h : Move P Q q r m w) (g : whole ρ) (e : ρ≠0) (d : Scale ρ u)
    (c : Quiet P u) (y : Near (2*ρ) w 0) : Regular (8*ρ) P := by
  have l := twice_scale d
  obtain ⟨a,b⟩ := outside l c
  have k := pack y b g e
  have t := pack_sq y g e
  obtain ⟨s,f⟩ := flat t y.src
  have z := a.src
  have v := y.src
  have j : Near (8*ρ) (P.coeff 1) (-1) := by
    rw [show P.coeff 1= -Hc w-3*w^2*P.coeff 3-2*(w*P.coeff 2) by
      have o := h.slope
      rw [tangent] at o
      linarith]
    in_class
  refine ⟨?_,j⟩
  rw [show P.coeff 0=(S w-1+w)-P.coeff 3*w^2*w-w*(w*P.coeff 2)-(P.coeff 1+1)*w by
    have o := h.contact
    rw [expand h.lp] at o
    unfold cub at o
    linear_combination o]
  in_class

end
end SigmaValley

/-! Strong coefficients propagate forward while regular coefficients propagate backward. -/

namespace SigmaValley
noncomputable section
open Polynomial SigmaOar SigmaHinge SigmaBend SigmaPulse
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g d A B C L V U T H : ℚ}
variable {ρ σ κ : ℚ} {k l : ℕ}

lemma narrow (h : Regular (8*ρ) P) : Regular (2*ρ) P := by
  have r : ∀ {x y : ℚ},Near (8*ρ) x y → Near (2*ρ) x y := by
    intro x y u
    refine ⟨u.src,u.dst,?_⟩
    have k := u.gap
    rw [show 8*ρ=2*(2*(2*ρ)) by ring] at k
    exact k.lower.lower
  exact ⟨r h.const,r h.lin⟩

lemma regular (z : Passage k P q R p) (g : whole ρ) (e : ρ≠0) (d : Scale ρ u)
    (c : Quiet P u) (a : Quiet R v) (b : whole p) (h : Regular (8*ρ) R) :
    Regular (8*ρ) P := by
  cases z with
  | done => exact h
  | step t j =>
    have l := Passage.unit t j a b c.stable
    have f := twice_scale d
    have r := rewind j (c.carry t l) a b f (narrow h)
    exact turn_back t g e d c (previous t f c l r).1

lemma splice (x : Passage k P q Q r) (y : Passage l Q r R p) : Passage (l+k) P q R p := by
  induction x with
  | done => exact y
  | step t _ ih => exact .step t (ih y)

lemma carry (x : Passage k P q Q r) (y : Passage l Q r R p)
    (c : Strong P u) (a : Quiet R v) (b : whole p) : Strong Q u := by
  induction x with
  | done => exact c
  | step t j ih =>
    have l := Passage.unit t (splice j y) a b c.toQuiet.stable
    exact ih y (c.keep t l)

end
end SigmaValley

/-! Remove a constant scale after evaluating a polynomial. -/

namespace SigmaValley
noncomputable section
open Polynomial SigmaOar SigmaHinge SigmaBend SigmaPulse
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g d A B C L V U T H : ℚ}
variable {ρ σ κ : ℚ} {k l : ℕ}

lemma by_scale (g : whole ρ) (e : ρ≠0) (d : L≠0)
    (u : whole y) (t : Near (L*ρ) x (L*y)) : Near ρ (x/L) y := by
  have h : Faint ρ (x/L-y) := by
    have a := t.gap
    unfold Faint at *
    rwa [show (x/L-y)/ρ=(x-L*y)/(L*ρ) by field_simp]
  have h₁ := (h.reduce e g).reg.add u
  rw [sub_add_cancel] at h₁
  exact ⟨h₁,u,h⟩

lemma mid (c : Strong P u) (s : Scale ρ u) (h : UnitTwo q) :
    Near (8*ρ) (P.coeff 2*q^2) (2*u) := by
  have d : whole (2*u/(8*ρ)) := by
    rw [show 2*u/(8*ρ)=u/4/ρ by ring]
    exact s.reach
  have f := Near.unit_product d ((whole.num 2).mul s.all.src) (product c.odd (power h 2))
  have t := c.nz
  convert f using 1
  field_simp

lemma high (c : Strong P u) (s : Scale ρ u) : Near (8*ρ) (P.coeff 3) 0 := by
  have a := c.thin.mul s.reach
  have n := c.nz
  refine Near.to_zero (outside s.all c.toQuiet).1.src ?_
  unfold Faint
  convert a.left (whole.num 2) using 1
  field_simp
  norm_num
  ring

end
end SigmaValley

/-! The primes themselves record the scale of the quadratic and cubic charts. -/

namespace SigmaValley
noncomputable section
open Polynomial SigmaOar SigmaHinge SigmaBend SigmaPulse
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g d A B C L V U T H : ℚ}
variable {ρ σ κ : ℚ} {k l : ℕ}

lemma read_cubic (g : whole ρ) (e : ρ≠0) (s : Scale ρ u)
    (c : Strong P u) (j : Regular (8*ρ) P) (h : UnitTwo q) (b : P.natDegree=3) :
    Near ρ ((q+P.eval q)/8) (u/4) := by
  apply by_scale g e (by norm_num) s.quarter
  have l := high c s
  have f := mid c s h
  have t : whole q := h.unit.le
  have v := j.lin
  have k := j.const
  rw [expand b,cub]
  in_class

lemma read_back (g : whole ρ) (e : ρ≠0) (s : Scale ρ (Q.coeff 2))
    (j : Regular (8*ρ) Q) (h : UnitTwo a) (b : Q.natDegree=2) :
    Near ρ ((Q.eval a+a)/4) (Q.coeff 2/4) := by
  apply by_scale g e (by norm_num) s.quarter
  have u : whole (Q.coeff 2/(4*ρ)) := by
    rw [show Q.coeff 2/(4*ρ)=Q.coeff 2/4/ρ by ring]
    exact s.reach
  have f := Near.unit_product u s.all.src (power h 2)
  have t : whole a := h.unit.le
  have v : Near (4*ρ) (Q.coeff 1) (-1) :=
    ⟨j.lin.src,j.lin.dst,Faint.lower (by rw [show 2*(4*ρ)=8*ρ by ring];exact j.lin.gap)⟩
  have k : Near (4*ρ) (Q.coeff 0) 0 :=
    ⟨j.const.src,j.const.dst,Faint.lower (by rw [show 2*(4*ρ)=8*ρ by ring];exact j.const.gap)⟩
  rw [SigmaTurning.expansion b,SigmaTurning.quadEval]
  in_class

end
end SigmaValley

/-! Recover the residue class of the gap directly at its first reversal. -/

namespace SigmaValley
noncomputable section
open Polynomial SigmaOar SigmaHinge SigmaBend SigmaPulse
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y a b q r p s t u v w m n f g d A B C L V U T H : ℚ}
variable (i : Input P Q q a r m t) (j : Output Q R a p n w)
variable {P' Q' R' : ℚ[X]} {q' a' r' m' t' p' n' w' : ℚ} {k : ℕ}
variable (z : Passage k R p P' q') (i' : Input P' Q' q' a' r' m' t')
variable (j' : Output Q' R' a' p' n' w')
variable {ρ σ κ : ℚ}

include i j z i' j'

lemma valley (g : whole ρ) (e : ρ≠0) (s : Scale ρ (Q.coeff 2))
    (f : Faint (2*ρ) (Q'.eval w'^2)) :
    Near ρ ((r+a)/4) ((k:ℚ)+1) ∧ Regular (8*ρ) P' := by
  obtain ⟨_,b,c⟩ := repeated i j z i' j'
  have h := s.transfer (unit_rev c) (SigmaTurning.nz i.quad) b
  have v := returning i' j' g e h f
  have w₁ := rewind z (after i j) (before i' j') i'.old.unit.le (twice_scale s) (narrow v)
  have u := mirror i j g e s (restore i j (twice_scale s) w₁).1
  refine ⟨?_,v⟩
  rw [←i.read]
  exact (read_back g e s u (parity i.one) i.quad).join
    (spacing i j z i' j' s f.lower).2.symm

omit z in
lemma plateau {l : ℕ} {W : ℚ[X]} {y : ℚ}
    (b₁ : Passage k R p W y) (b₂ : Passage l W y P' q')
    (g : whole ρ) (e : ρ≠0) (s : Scale ρ (Q.coeff 2))
    (v : Regular (8*ρ) P') (c : UnitTwo y) (b : W.natDegree=3) :
    Near ρ ((y+W.eval y)/8) (Q.coeff 2/4) := by
  have h := before i' j'
  have u := i'.old.unit.le
  have x := carry b₁ b₂ (out_strong i j s.eight) h u
  exact read_cubic g e s x (regular b₂ g e s x.toQuiet h u v) c b

end
end SigmaValley

/-! Use the precision from future reversals with one bit reserved for observation. -/

namespace SigmaValley
noncomputable section
open Polynomial SigmaOar SigmaHinge SigmaBend SigmaPulse
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g d A B C L V U T H : ℚ}
variable {ρ σ κ : ℚ} {k l : ℕ}

lemma flare (h : Tail l u x) (e : ρ≠0) (s : Scale ρ u)
    (m : whole (2^(bits l+bits l)/ρ)) : Faint (2*ρ) (x^2) := by
  obtain ⟨b,c⟩ := h.depth
  rcases compare_div (2^bits l) ρ with k|k
  · have j := c _ e s k
    rw [sq,Faint,show x*x/(2*ρ)=x/ρ*(x/2) by ring]
    exact Low.mul j b
  have t : (2:ℚ)^bits l≠0 := by positivity
  have v := c _ t (cut s e k) (by rw [div_self t];exact whole.one)
  rw [Faint,Low,show x^2/(2*ρ)/2=(x/2^bits l/2)^2*(2^(bits l+bits l)/ρ) by
    rw [pow_add];field_simp]
  exact (whole.pow v 2).mul m

def cap (l : ℕ) := bits l+bits l

lemma bits_cap (l : ℕ) : cap l+2=2^(l+1) := by
  have e : 0<2^l := by positivity
  unfold cap bits
  rw [pow_succ]
  omega

end
end SigmaValley

/-! All ordinary rows inside a pair carry the same reading. -/

namespace SigmaValley
noncomputable section
open Polynomial SigmaOar SigmaHinge SigmaBend SigmaPulse
open SigmaTern (D S Hc nz)
open SigmaTurning (Frame Cubic Back Run Record start finish)
variable {F : ℕ → Frame} {T q a : ℕ → ℕ} {N k i l j r : ℕ}
variable (p : Path N k F T q a)
variable {d m : ℕ}
variable {ρ : ℚ}

def Trace (ρ : ℚ) (q a : ℕ → ℕ) (i j : ℕ) :=
  Near ρ (((q i:ℚ)+a i)/4) ((j-i-1:ℕ):ℚ) ∧
  ∀ l,i< l → l< j → Near ρ (((q l:ℚ)+a l)/8) ((j-i-1:ℕ):ℚ)

include p

lemma trace (h : Pair F k i j) (t : Later F k j d) (g : whole ρ) (e : ρ≠0)
    (s : Scale ρ ((F i).1.coeff 2)) (c : whole (2^cap d/ρ)) : Trace ρ q a i j := by
  have f := h.right
  have y := h.lt
  obtain ⟨_,_,x⟩ := entering p h.left (y.trans f) h.b
  obtain ⟨_,_,v⟩ := p.output (y.trans f) h.b
  obtain ⟨_,_,b⟩ := entering p (h.left.trans y) f h.c
  obtain ⟨_,_,w⟩ := p.output f h.c
  have z := between p h
  obtain ⟨_,o,l⟩ := repeated x v z b w
  have u := flare (extract p t b w) e (s.transfer (unit_rev l) (SigmaTurning.nz x.quad) o) c
  have a' := distance p h
  unfold Trace
  rw [show j-i-1=j-i-2+1 by omega,Nat.cast_add,Nat.cast_one]
  obtain ⟨beg,last⟩ := valley x v z b w g e s u
  refine ⟨beg,?_⟩
  intro r d₁ d₂
  have cub : ∀ m,i< m → m< j → Cubic (F m) := fun m h₁ h₂ =>
    (either p (i:=m) (by omega)).resolve_right (h.between m h₁ h₂)
  have s₁ := p.segment (i:=i+1) (l:=r-(i+1)) (by omega)
    (fun m h₁ h₂ => cub m (by omega) (by omega))
  have s₂ := p.segment (i:=r) (l:=j-1-r) (by omega)
    (fun m h₁ h₂ => cub m (by omega) (by omega))
  rw [show i+1+(r-(i+1))=r by omega] at s₁
  rw [show r+(j-1-r)=j-1 by omega] at s₂
  have b' := cub r d₁ d₂
  have r' : r≤ k := by omega
  have tr := plateau x v b w s₁ s₂ g e s last (p.base r') b'.2
  rw [show (F r).2.eval (q r:ℚ)=a r by rw [←p.x r' b'];exact (p.observe r r').2] at tr
  exact tr.join (spacing x v z b w s u.lower).2.symm

end
end SigmaValley

/-! Produce a common residue from any power of two dividing the observed gap. -/

namespace SigmaValley
noncomputable section
open Polynomial SigmaOar SigmaHinge SigmaBend SigmaPulse
open SigmaTern (D S Hc nz)
open SigmaTurning (Frame Cubic Back Run Record start finish)
variable {F : ℕ → Frame} {T q a : ℕ → ℕ} {N k i l j r : ℕ}
variable (p : Path N k F T q a)
variable {d m : ℕ}
variable {ρ : ℚ}

include p

lemma seen (h : Pair F k i j) (t : Later F k j d) (u : r≤ cap d) (b : 2^r ∣ j-i-1) :
    Trace (2^r) q a i j := by
  have g := (p.gap h.left h.lt h.right h.b h.c h.between).2.2.1
  have w := bits_cap d
  have s : Scale (2^r) ((F i).1.coeff 2) := ⟨g,(SigmaPulse.residue p h t (by omega : r≤2^(d+1))).mp b⟩
  exact trace p h t ((whole.num 2).pow r) (by positivity) s
    (shallow (by rw [div_self (by positivity)];exact whole.one) u)

end
end SigmaValley

/-! Translate a two-adic reading to a natural number congruence. -/

namespace SigmaValley
noncomputable section
open Polynomial SigmaOar SigmaHinge SigmaBend SigmaPulse
open SigmaTern (D S Hc nz)
open SigmaTurning (Frame Cubic Back Run Record start finish)
variable {F : ℕ → Frame} {T q a : ℕ → ℕ} {N k i l j r : ℕ}
variable (p : Path N k F T q a)
variable {d m : ℕ}
variable {ρ : ℚ}

lemma decode {x h r f : ℕ} (g : Near (2^r) ((x:ℚ)/2^f) h) :
    x ≡ 2^f*h [MOD 2^f*2^(r+1)] := by
  let v : ℚ := ((h:ℚ)-x/2^f)/2^r/2
  have e : ((↑(2^f*h:ℕ)-(x:ℤ):ℤ):ℚ)=2^(f+(r+1))*v := by
    unfold v
    push_cast
    rw [pow_add,pow_succ]
    field_simp
  have u : whole v := g.symm.gap
  obtain ⟨z,l⟩ := integral u ⟨_,e⟩
  apply Nat.modEq_iff_dvd.mpr
  refine ⟨z,?_⟩
  rw [←l,pow_add] at e
  exact_mod_cast e

include p

theorem counts (h : Pair F k i j) (t : Later F k j d)
    (u : r+2≤2^(d+1)) (b : 2^r ∣ j-i-1) :
    q i+a i ≡ 4*(j-i-1) [MOD 4*2^(r+1)] ∧
    ∀ l,i< l → l< j → q l+a l ≡ 8*(j-i-1) [MOD 8*2^(r+1)] := by
  have z := bits_cap d
  obtain ⟨a₁,a₂⟩ := seen p h t (r:=r) (by omega) b
  constructor
  · exact decode (f:=2) (by norm_num;exact a₁)
  intro l e f
  exact decode (f:=3) (by norm_num;exact a₂ l e f)

end
end SigmaValley

/-! Determine the two-adic valuation of a reading from a congruence. -/

namespace SigmaValley
noncomputable section
open Polynomial SigmaOar SigmaHinge SigmaBend SigmaPulse
open SigmaTern (D S Hc nz)
open SigmaTurning (Frame Cubic Back Run Record start finish)
variable {F : ℕ → Frame} {T q a : ℕ → ℕ} {N k i l j r : ℕ}
variable (p : Path N k F T q a)
variable {d m : ℕ}
variable {ρ : ℚ}

lemma valuation {x h f : ℕ} (z : h≠0)
    (c : x ≡ 2^f*h [MOD 2^f*2^(padicValNat 2 h+1)]) :
    padicValNat 2 x = f+padicValNat 2 h := by
  let r := padicValNat 2 h
  have a : 2^(f+r) ∣ x := by
    rw [pow_add,c.dvd_iff (Nat.mul_dvd_mul_left _ (pow_dvd_pow _ (Nat.le_succ _))),
      Nat.mul_dvd_mul_iff_left (by positivity)]
    exact pow_padicValNat_dvd
  have b : ¬2^(f+r+1) ∣ x := by
    rw [add_assoc,pow_add,c.dvd_iff dvd_rfl,Nat.mul_dvd_mul_iff_left (by positivity)]
    exact pow_succ_padicValNat_not_dvd z
  have y : x≠0 := fun e => b (e.symm ▸ dvd_zero _)
  rw [padicValNat_dvd_iff_le y] at a b
  change _=f+r
  omega

def Read (q a : ℕ → ℕ) (i : ℕ) := padicValNat 2 (q i+a i)

include p

theorem exact_count (h : Pair F k i j) (t : Later F k j d)
    (u : padicValNat 2 (j-i-1)+2≤2^(d+1)) :
    Read q a i=2+padicValNat 2 (j-i-1) ∧
    ∀ l,i< l → l< j → Read q a l=3+padicValNat 2 (j-i-1) := by
  have w := distance p h
  have n : j-i-1≠0 := by omega
  obtain ⟨b,c⟩ := counts p h t u pow_padicValNat_dvd
  exact ⟨valuation (f:=2) n b,fun l x y => valuation (f:=3) n (c l x y)⟩

end
end SigmaValley

/-! The readings in all but a short terminal sequence are determined exactly. -/

namespace SigmaValley
noncomputable section
open Polynomial SigmaOar SigmaHinge SigmaBend SigmaPulse
open SigmaTern (D S Hc nz)
open SigmaTurning (Frame Cubic Back Run Record start finish)
variable {F : ℕ → Frame} {T q a : ℕ → ℕ} {N k i l j r : ℕ}
variable (p : Path N k F T q a)
variable {d m : ℕ}
variable {ρ : ℚ}

include p

theorem measured (h : Pair F k i j) (t : Later F k j d)
    (u : j-i-1<2^(2^(d+1)-1)) :
    Read q a i=2+padicValNat 2 (j-i-1) ∧
    ∀ l,i< l → l< j → Read q a l=Read q a i+1 := by
  have w := distance p h
  have v := (Nat.le_of_dvd (by omega : 0< j-i-1) (pow_padicValNat_dvd (p:=2))).trans_lt u
  have b := lt_of_not_ge fun z => v.not_ge (Nat.pow_le_pow_right (by decide : 0<2) z)
  obtain ⟨s,z⟩ := exact_count p h t (by omega)
  refine ⟨s,fun l y e => ?_⟩
  rw [s,z l y e]
  omega

theorem last (h : Pair F k i j) :
    8 ∣ q i+a i ∧ ∀ l,i< l → l< j → 16 ∣ q l+a l := by
  have h' := p.gap h.left h.lt h.right h.b h.c h.between
  have e := h'.2.1
  rw [Nat.odd_iff] at e
  obtain ⟨f,g⟩ := counts p h (.stop _) (r:=0) (by decide) (by simp)
  constructor
  · rw [f.dvd_iff (by decide : 8 ∣ 4*2^(0+1))]
    omega
  intro l x y
  rw [(g l x y).dvd_iff (by decide : 16 ∣ 8*2^(0+1))]
  omega

end
end SigmaValley

#print axioms SigmaValley.valley
#print axioms SigmaValley.plateau
#print axioms SigmaValley.trace
#print axioms SigmaValley.counts
#print axioms SigmaValley.exact_count
#print axioms SigmaValley.measured
#print axioms SigmaValley.last
