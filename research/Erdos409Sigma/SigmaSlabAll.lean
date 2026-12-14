import SigmaMovingAll
import SigmaSkewAll

/-! The global two-step estimates on oblique lines and on intervals parallel to the axes give simple costs on the scale used by the moving curve theorem. -/

namespace SigmaSlab
noncomputable section
open Filter Finset Polynomial SigmaMoving
open SigmaSkew (Two On)
open scoped Classical

variable {B N d n p q r a b h v L : ℕ} {T U : Finset (ℕ × ℕ)}

structure Grid (B N : ℕ) : Prop where
  large : 2≤ B
  bot : B^24≤ N
  top : N≤ B^25
  fibre : SigmaSkew.Fib N 25
  slant : ∀ m z : ℚ,m≠0 → ∀ T : Finset (ℕ × ℕ),
    (∀ p∈T,On m z p ∧ Two N p) → T.card^6≤ N^5

theorem grids :
    ∀ᶠ N : ℕ in atTop,Grid (Nat.nthRoot 24 N) N := by
  obtain ⟨D,f⟩ := SigmaSieve.fibres 25 (by decide)
  obtain ⟨E,g⟩ := SigmaSkew.moving 2 (by decide)
  filter_upwards [eventually_ge_atTop D,eventually_ge_atTop E,
    eventually_ge_atTop ((2^24)^24)] with N d e l
  have u := (Nat.le_nthRoot_iff (by decide : 24≠0)).mpr l
  obtain ⟨a,b⟩ := SigmaArc.choose_scale u rfl
  exact ⟨le_trans (by decide : 2≤2^24) u,a,b,f N d N le_rfl,g N e⟩

lemma Grid.pos (r : Grid B N) : 0< N :=
  lt_of_lt_of_le (pow_pos (by have := r.large;omega) _) r.bot

lemma Grid.oblique (r : Grid B N) {u z : ℚ} (h : u≠0)
    (e : ∀ p∈T,On u z p ∧ Two N p) : T.card≤ B^21 := by
  have b := r.large
  have a : T.card^6≤(B^21)^6 := by
    refine (r.slant u z h T e).trans ((Nat.pow_le_pow_left r.top 5).trans ?_)
    rw [←pow_mul,←pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  exact le_of_pow_le_pow_left₀ (by decide : (6:ℕ)≠0) (Nat.zero_le _) a

#print axioms grids
#print axioms Grid.pos
#print axioms Grid.oblique
end
end SigmaSlab

/-! In either orientation the varying coordinate can be much larger than the fixed one. Partition the entire allowed range into intervals of length N. -/

namespace SigmaSlab
noncomputable section
open Filter Finset Polynomial SigmaMoving
open SigmaSkew (Two On)
open scoped Classical

variable {B N d n p q r a b h v L : ℕ} {T U : Finset (ℕ × ℕ)}
open SigmaSkew (ByAxis)
open SigmaSieve (Edge)

lemma Grid.axis (r : Grid B N) (f : Bool) (z : ℕ)
    (S : Finset ℕ) (e : ∀ i∈S,i≤ B^42 ∧ Two N (ByAxis z f i)) :
    S.card≤ B^20 := by
  have b := r.large
  have n := r.pos
  have t : ∀ i∈S,i/N∈range (B^18+1) := by
    intro i h
    rw [mem_range,Nat.lt_succ_iff]
    apply Nat.le_of_mul_le_mul_right _ n
    exact (Nat.div_mul_le_self i N).trans ((e i h).1.trans
      ((pow_add B 18 24).le.trans (Nat.mul_le_mul_left _ r.bot)))
  have u : S.card≤ B*(range (B^18+1)).card := by
    refine card_le_mul_card_image_of_maps_to t B ?_
    intro k _
    let V := S.filter (fun i => i/N=k)
    have w (i : ℕ) (x : i∈V) :
        k*N≤ i ∧ i≤ k*N+N ∧ Edge N N (ByAxis z f i) := by
      obtain ⟨y,j⟩ := mem_filter.mp x
      have g : i/N=k := j
      rw [←g]
      have v := Nat.mod_add_div i N
      rw [mul_comm] at v
      have q := Nat.mod_lt i n
      exact ⟨Nat.div_mul_le_self i N,by omega,(e i y).2.edge⟩
    apply le_of_pow_le_pow_left₀ (by decide : (25:ℕ)≠0) (Nat.zero_le _)
    apply le_trans _ r.top
    apply r.fibre (k*N) z
    cases f
    · exact Or.inr w
    exact Or.inl w
  apply u.trans
  rw [card_range,pow_succ' B 19]
  apply Nat.mul_le_mul_left
  have h : 0< B^18 := pow_pos (by omega) _
  rw [pow_succ B 18]
  have t := Nat.mul_le_mul_left (B^18) b
  omega

#print axioms Grid.axis
end
end SigmaSlab

/-! A fixed value for either prime leaves only a short list when the varying prime is at most the width of the first box. -/

namespace SigmaSlab
noncomputable section
open Filter Finset Polynomial SigmaMoving
open SigmaSkew (Two On)
open scoped Classical

variable {B N d n p q r a b h v L : ℕ} {T U : Finset (ℕ × ℕ)}
open SigmaSkew (ByAxis)
open SigmaSieve (Edge)

lemma Grid.parallel (r : Grid B N) (f : Bool) (z : ℕ)
    (G : ℕ × ℕ → ℕ) (h : ∀ x∈T,G x≤ B^42 ∧ Two N x ∧ ByAxis z f (G x)=x) :
    T.card≤ B^20 := by
  have v : T.card=(T.image G).card := by
    symm
    exact card_image_of_injOn (fun a u b w e =>
      (h a u).2.2.symm.trans ((congrArg (ByAxis z f) e).trans (h b w).2.2))
  rw [v]
  apply r.axis f z
  intro i hi
  obtain ⟨p,t,rfl⟩ := mem_image.mp hi
  exact ⟨(h _ t).1,by rw [(h _ t).2.2];exact (h _ t).2.1⟩

lemma Grid.vertical (r : Grid B N) (z : ℕ)
    (h : ∀ x∈T,x.2≤ B^42 ∧ Two N x) (a : ∀ x∈T,x.1=z) : T.card≤ B^20 := by
  apply r.parallel false z Prod.snd
  intro x j
  exact ⟨(h x j).1,(h x j).2,by simp [ByAxis,←a x j]⟩

lemma Grid.horizontal (r : Grid B N) (z : ℚ)
    (h : ∀ x∈T,x.1≤ B^42 ∧ Two N x) (a : ∀ x∈T,(x.2:ℚ)=z) : T.card≤ B^20 := by
  rcases T.eq_empty_or_nonempty with t|⟨u,k⟩
  · simp [t]
  apply r.parallel true u.2 Prod.fst
  intro x j
  have e : u.2=x.2 := Nat.cast_injective ((a u k).trans (a x j).symm)
  exact ⟨(h x j).1,(h x j).2,by simp [ByAxis,e]⟩

#print axioms Grid.parallel
#print axioms Grid.vertical
#print axioms Grid.horizontal
end
end SigmaSlab

/-! A polynomial of degree at most one gives an oblique line or a horizontal one. Both estimates are uniform in the coefficients. -/

namespace SigmaSlab
noncomputable section
open Filter Finset Polynomial SigmaMoving
open SigmaSkew (Two On)
open scoped Classical

variable {B N d n p q r a b h v L : ℕ} {T U : Finset (ℕ × ℕ)}
open SigmaSkew (ByAxis)
open SigmaSieve (Edge)

lemma Grid.graph (r : Grid B N) {P : ℚ[X]} (d : P.natDegree<2)
    (h : ∀ x∈T,x.1≤ B^42 ∧ Two N x) (a : ∀ x∈T,Matches P x) :
    T.card≤ B^21 := by
  have b := r.large
  have u (x) (i : x∈T) : On (P.coeff 1) (P.coeff 0) x := by
    have e := a x i
    unfold Matches at e
    rw [eq_X_add_C_of_natDegree_le_one (Nat.le_of_lt_succ d),
      eval_add,eval_mul,eval_X,eval_C,eval_C] at e
    exact e.symm
  by_cases q : P.coeff 1=0
  · apply le_trans _ (Nat.pow_le_pow_right (by omega : 0< B) (by decide : 20≤21))
    apply r.horizontal (P.coeff 0) h
    intro x i
    simpa [On,q] using u x i
  exact r.oblique (z:=P.coeff 0) q (fun x i => ⟨u x i,(h _ i).2⟩)

lemma split_bound {α : Type} {V : Finset α} {x y : ℕ}
    (P Q : α → Prop) (e : ∀ z∈V,P z ∨ Q z)
    (a : ∀ U⊆V,(∀ z∈U,P z) → U.card≤ x)
    (b : ∀ U⊆V,(∀ z∈U,Q z) → U.card≤ y) : V.card≤ x+y := by
  rw [←card_filter_add_card_filter_not P]
  exact Nat.add_le_add (a _ (filter_subset _ _) (fun _ h => (mem_filter.mp h).2))
    (b _ (filter_subset _ _) (fun z h => (e z (mem_filter.mp h).1).resolve_left
      (mem_filter.mp h).2))

#print axioms Grid.graph
#print axioms split_bound
end
end SigmaSlab

/-! Use the line bounds for every component of the moving curve. The exceptional points in the determinant argument are paid for once. -/

namespace SigmaSlab
noncomputable section
open Filter Finset Polynomial SigmaMoving
open SigmaSkew (Two On)
open scoped Classical

variable {B N d n p q r a b h v L : ℕ} {T U : Finset (ℕ × ℕ)}
open SigmaSkew (ByAxis)
open SigmaSieve (Edge)

lemma Grid.total (r : Grid B N) (h : ∀ z∈T,Sizes B 42 z ∧ Two N z)
    {V : Finset ℕ} {F : Finset ℚ[X]} (d : ∀ P∈F,P.natDegree<2)
    (c : ∀ z∈T,Covered V F z) :
    T.card≤ V.card*B^20+F.card*B^21 := by
  apply split_bound (V:=T) (fun z => z.1∈V) (fun z => ∃ P∈F,Matches P z) c
  · intro U j e
    apply SigmaArc.cover_count U V (fun z a => z.1=a) _ (fun z a => ⟨_,e z a,rfl⟩)
    exact fun a _ S i => r.vertical a (fun z k =>
      ⟨(h _ (j (i k))).1.2,(h _ (j (i k))).2⟩)
  intro U j e
  apply SigmaArc.cover_count U F (fun z P => Matches P z) _ e
  exact fun P f S i => r.graph (d P f) (fun z k =>
    ⟨(h _ (j (i k))).1.1,(h _ (j (i k))).2⟩)

lemma Grid.count (r : Grid B N) (h : ∀ z∈T,Sizes B 42 z ∧ Two N z)
    (c : Cover n 2 B T) (b : n≤ B) : T.card≤2*B^23 := by
  obtain ⟨V,F,S,u,t,d,p,w⟩ := c
  have e : T.card≤ V.card*B^20+F.card*B^21+B^23 := by
    apply split_bound (Covered V F) (·∈S) w
    · exact fun U j => r.total (fun z l => h z (j l)) d
    exact fun U _ m => (card_le_card (show U⊆S from fun _ => m _)).trans p
  have z := r.large
  apply e.trans
  rw [two_mul]
  apply Nat.add_le_add_right
  have k := Nat.pow_le_pow_right (by omega : 0< B) (by decide : 20≤21)
  calc
    _ ≤ B*B^21+B*B^21 :=
      Nat.add_le_add (Nat.mul_le_mul (u.trans b) k) (Nat.mul_le_mul_right _ (t.trans b))
    _ = 2*B^22 := by rw [pow_succ' B 21,two_mul]
    _ ≤ B^23 := by rw [pow_succ' B 22];exact Nat.mul_le_mul_right _ z

#print axioms Grid.total
#print axioms Grid.count
end
end SigmaSlab

/-! For both coordinates up to the five-thirds power, the width fits the first determinant box. Absorb the factor two by raising to the twenty-fifth power. -/

namespace SigmaSlab
noncomputable section
open Filter Finset Polynomial SigmaMoving
open SigmaSkew (Two On)
open scoped Classical

variable {B N d n p q r a b h v L : ℕ} {T U : Finset (ℕ × ℕ)}
open SigmaSkew (ByAxis)
open SigmaSieve (Edge)

lemma Grid.small (r : Grid B N) (h : q^3≤ N^5) : q≤ B^42 := by
  have b := r.large
  have hi : q^3≤(B^42)^3 := by
    apply h.trans
    apply (Nat.pow_le_pow_left r.top 5).trans
    rw [←pow_mul,←pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  exact le_of_pow_le_pow_left₀ (by decide : (3:ℕ)≠0) (Nat.zero_le _) hi

set_option exponentiation.threshold 600 in
lemma Grid.absorb (r : Grid B N) (b : 2^25≤ B) (u : h≤2*B^23) :
    h^25≤ N^24 := by
  have v : (2*B^23)^25≤(B^24)^24 := by
    rw [mul_pow,←pow_mul,←pow_mul]
    exact (Nat.mul_le_mul_right _ b).trans_eq (pow_succ' B 575).symm
  exact (Nat.pow_le_pow_left u 25).trans (v.trans (Nat.pow_le_pow_left r.bot _))

theorem pair_bound (n : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀ T : Finset (ℕ × ℕ),OnCurve n T →
      (∀ z∈T,z.1^3≤ N^5 ∧ z.2^3≤ N^5 ∧ Two N z) → T.card^25≤ N^24 := by
  obtain ⟨K,k⟩ := eventually_atTop.1 (SigmaMoving.lines n)
  filter_upwards [grids,eventually_ge_atTop ((max K (max n (2^25)))^24)] with N r h
  have b := (Nat.le_nthRoot_iff (by decide : 24≠0)).mpr h
  obtain ⟨d,a,p⟩ := (show K≤ Nat.nthRoot 24 N ∧ n≤ Nat.nthRoot 24 N ∧
    2^25≤ Nat.nthRoot 24 N by simpa only [max_le_iff] using b)
  intro T e g
  have w (z) (m : z∈T) : Sizes (Nat.nthRoot 24 N) 42 z :=
    ⟨r.small (g _ m).1,r.small (g _ m).2.1⟩
  exact r.absorb p (r.count (fun z j => ⟨w z j,(g _ j).2.2⟩) (k _ d T w e) a)

#print axioms Grid.small
#print axioms Grid.absorb
#print axioms pair_bound
end
end SigmaSlab

/-! Write the moving equation in ordinary bivariate polynomial notation, with the base as the first argument and the cofactor as the second. -/

namespace SigmaSlab
noncomputable section
open Filter Finset Polynomial SigmaMoving
open SigmaSkew (Two On)
open scoped Classical

variable {B N d n p q r a b h v L : ℕ} {T U : Finset (ℕ × ℕ)}
open SigmaSkew (ByAxis)
open SigmaSieve (Edge)
open SigmaSieve (Chain later)
variable {P : Polynomial (ℤ[X])}

def Bidegree (n : ℕ) (P : Polynomial (ℤ[X])) : Prop :=
  P≠0 ∧ P.natDegree< n ∧ ∀ j : ℕ,(P.coeff j).natDegree< n

def coeffs (n : ℕ) (P : Polynomial (ℤ[X])) (i : Fin n × Fin n) : ℤ :=
  (P.coeff i.2.val).coeff i.1.val

lemma series_eq {R : Type} [CommRing R] (p : R[X]) (d : p.natDegree< n) :
    series (fun i : Fin n => p.coeff i.val)=p := by
  unfold series
  rw [Fin.sum_univ_eq_sum_range (fun i => C (p.coeff i)*X^i) n]
  exact (p.as_sum_range_C_mul_X_pow' d).symm

lemma Bidegree.expand (h : Bidegree n P) :
    series (col (coeffs n P))=P := by
  have w : col (coeffs n P) = fun i : Fin n => P.coeff i.val :=
    funext fun i => series_eq (n:=n) (P.coeff i.val) (h.2.2 i.val)
  rw [w]
  exact series_eq _ h.2.1

lemma Bidegree.nonzero (h : Bidegree n P) : coeffs n P≠0 := by
  intro e
  apply h.1
  have b := h.expand
  rw [e] at b
  simpa [series,col] using b.symm

lemma Bidegree.curve (h : Bidegree n P) (g : ∀ z∈T,P.evalEval (z.1:ℤ) (z.2:ℤ)=0) :
    OnCurve n T := by
  refine ⟨coeffs n P,h.nonzero,?_⟩
  intro z hz
  have w := g z hz
  rw [←h.expand,evalEval,series_at,eval_finsetSum] at w
  rw [SigmaLinear.value,specialization,series_at]
  simpa only [eval_mul,eval_pow,eval_C,params] using w

#print axioms series_eq
#print axioms Bidegree.expand
#print axioms Bidegree.nonzero
#print axioms Bidegree.curve
end
end SigmaSlab

/-! A state whose cube is at most N to the eleventh lies in the small-coordinate region. The two succeeding states only have to lie in the original quintic box. -/

namespace SigmaSlab
noncomputable section
open Filter Finset Polynomial SigmaMoving
open SigmaSkew (Two On)
open scoped Classical

variable {B N d n p q r a b h v L : ℕ} {T U : Finset (ℕ × ℕ)}
open SigmaSkew (ByAxis)
open SigmaSieve (Edge)
open SigmaSieve (Chain later)
variable {P : Polynomial (ℤ[X])}

lemma smaller (n : 0< N) (l : N< q) (k : N< a)
    (h : (a*q^2)^3≤ N^11) : q^3≤ N^5 ∧ a^3≤ N^5 := by
  rw [mul_pow,←pow_mul] at h
  constructor
  · have w : N^3*(q^3)^2≤ N^3*(N^5)^2 := by
      rw [←pow_mul,←pow_mul,←pow_add N]
      exact ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left k.le 3)).trans h).trans
        (Nat.pow_le_pow_right n (by decide))
    have t := Nat.le_of_mul_le_mul_left w (pow_pos n 3)
    exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (Nat.zero_le _) t
  apply Nat.le_of_mul_le_mul_right _ (pow_pos n 6)
  rw [←pow_add]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left l.le 6)).trans h

theorem balanced (n : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀ P : Polynomial (ℤ[X]),Bidegree n P →
      ∀ T : Finset (ℕ × ℕ),(∀ z∈T,
        P.evalEval (z.1:ℤ) (z.2:ℤ)=0 ∧ z.1^3≤ N^5 ∧ z.2^3≤ N^5 ∧ Two N z) →
        T.card^25≤ N^24 := by
  filter_upwards [pair_bound n] with N e
  intro P d T h
  exact e T (d.curve (fun z j => (h _ j).1)) (fun z j => (h _ j).2)

theorem eleven (n : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀ P : Polynomial (ℤ[X]),Bidegree n P →
      ∀ T : Finset (ℕ × ℕ),(∀ z∈T,
        P.evalEval (z.1:ℤ) (z.2:ℤ)=0 ∧ (z.2*z.1^2)^3≤ N^11 ∧ Two N z) →
        T.card^25≤ N^24 := by
  filter_upwards [balanced n,eventually_gt_atTop 0] with N e g
  intro P d T h
  refine e P d T ?_
  intro z j
  obtain ⟨p,q,t⟩ := h z j
  obtain ⟨_,_,r,_⟩ := t.edge
  obtain ⟨a,b⟩ := smaller g r.src.lq r.src.la q
  exact ⟨p,a,b,t⟩

#print axioms smaller
#print axioms balanced
#print axioms eleven
end
end SigmaSlab

/-! Collect the possible inputs for a list of moving equations. The exponent cost is independent of the degrees. -/

namespace SigmaSlab
noncomputable section
open Filter Finset Polynomial SigmaMoving
open SigmaSkew (Two On)
open scoped Classical

variable {B N d n p q r a b h v L : ℕ} {T U : Finset (ℕ × ℕ)}
open SigmaSkew (ByAxis)
open SigmaSieve (Edge)
open SigmaSieve (Chain later)
variable {P : Polynomial (ℤ[X])}
variable {z : ℕ × ℕ} {i : ℕ} {A Q : ℕ → ℕ}

def Eligible (N : ℕ) (P : Polynomial (ℤ[X])) (z : ℕ × ℕ) : Prop :=
  P.evalEval (z.1:ℤ) (z.2:ℤ)=0 ∧ z.1^3≤ N^5 ∧ z.2^3≤ N^5 ∧ Two N z

def inputs (N : ℕ) (P : Polynomial (ℤ[X])) : Finset (ℕ × ℕ) :=
  (range (N^2+1) ×ˢ range (N^3+1)).filter (Eligible N P)

lemma Eligible.mem (t : Eligible N P z) : z∈inputs N P :=
  mem_filter.mpr ⟨t.2.2.2.mem_grid,t⟩

lemma union_count {ι : Type} {f : ι → Finset (ℕ × ℕ)} {C : Finset ι}
    (small : C.card^50≤ N) (u : ∀ c∈C,(f c).card^25≤ N^24) :
    (C.biUnion f).card^50≤ N^49 := by
  rcases C.eq_empty_or_nonempty with h|⟨c,h⟩
  · simp [h]
  obtain ⟨w,e,k⟩ := C.exists_max_image (fun i => (f i).card) ⟨c,h⟩
  have g : (C.biUnion f).card≤ C.card*(f w).card :=
    card_biUnion_le_card_mul _ _ _ k
  apply (Nat.pow_le_pow_left g 50).trans
  rw [mul_pow,show 50=25*2 by rfl,pow_mul (f w).card]
  have q : N*(N^24)^2=N^49 := by rw [←pow_mul,←pow_succ']
  exact (Nat.mul_le_mul small (Nat.pow_le_pow_left (u w e) 2)).trans_eq q

theorem small_lists (n : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀ C : Finset (Polynomial (ℤ[X])),C.card^50≤ N →
      (∀ P∈C,Bidegree n P) → (C.biUnion (inputs N)).card^50≤ N^49 := by
  filter_upwards [balanced n] with N g
  intro C l d
  exact union_count l (fun P h => g P (d _ h) _ (fun _ i => (mem_filter.mp i).2))

#print axioms Eligible.mem
#print axioms union_count
#print axioms small_lists
end
end SigmaSlab

/-! Every occurrence on the selected curves with two transitions left yields a listed signed difference. The location of the occurrence is arbitrary. -/

namespace SigmaSlab
noncomputable section
open Filter Finset Polynomial SigmaMoving
open SigmaSkew (Two On)
open scoped Classical

variable {B N d n p q r a b h v L : ℕ} {T U : Finset (ℕ × ℕ)}
open SigmaSkew (ByAxis)
open SigmaSieve (Edge)
open SigmaSieve (Chain later)
variable {P : Polynomial (ℤ[X])}
variable {z : ℕ × ℕ} {i : ℕ} {A Q : ℕ → ℕ}

def AtCurve (C : Finset (Polynomial (ℤ[X]))) (q a : ℕ) :=
  ∃ P∈C,P.evalEval (q:ℤ) (a:ℤ)=0

def diff (x : ℕ × ℕ) : ℤ × ℤ :=
  ((later x).1-(x.1:ℤ),(later x).2-(x.2:ℤ))

lemma two (c : Chain N L A Q) (l : i+1< L) : Two N (Q i,A i) := by
  have a := c.edge (by omega : i< L)
  have b := c.edge l
  have m := (c.1 (i+1) l.le).2.2.2.2.1
  exact ⟨_,_,_,_,a,b,fun h => by have := Nat.mod_eq_zero_of_dvd h;omega⟩

lemma at_curve {C : Finset (Polynomial (ℤ[X]))}
    (c : Chain N L A Q) (l : i+1< L) (p : AtCurve C (Q i) (A i))
    (w : (Q i)^3≤ N^5 ∧ (A i)^3≤ N^5) :
    (Q i,A i)∈C.biUnion (inputs N) := by
  obtain ⟨P,t,u⟩ := p
  exact mem_biUnion.mpr ⟨P,t,Eligible.mem ⟨u,w.1,w.2,two c l⟩⟩

theorem hit (n : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀ C : Finset (Polynomial (ℤ[X])),C.card^50≤ N →
      (∀ P∈C,Bidegree n P) →
      ∃ S : Finset (ℤ × ℤ),S.card^50≤ N^49 ∧ ∀ L A Q,Chain N L A Q →
        ∀ i : ℕ,i+1< L → AtCurve C (Q i) (A i) →
        ((Q i)^3≤ N^5 ∧ (A i)^3≤ N^5) →
        ((Q (i+1):ℤ)-Q i,(A (i+1):ℤ)-A i)∈S := by
  filter_upwards [small_lists n] with N g
  intro C h d
  refine ⟨(C.biUnion (inputs N)).image diff,
    (Nat.pow_le_pow_left card_image_le _).trans (g C h d),?_⟩
  intro L A Q c i k p w
  refine mem_image.mpr ⟨_,at_curve c k p w,?_⟩
  rw [diff,SigmaSieve.definite (c.edge (by omega : i< L))]

#print axioms two
#print axioms at_curve
#print axioms hit
end
end SigmaSlab

/-! Moving plane equations at any early visit yield a common hitting list. The last two edges may lie outside the smaller region. -/

namespace SigmaSlab
noncomputable section
open Filter Finset Polynomial SigmaMoving
open SigmaSkew (Two On)
open scoped Classical

variable {B N d n p q r a b h v L : ℕ} {T U : Finset (ℕ × ℕ)}
open SigmaSkew (ByAxis)
open SigmaSieve (Edge)
open SigmaSieve (Chain later)
variable {P : Polynomial (ℤ[X])}
variable {z : ℕ × ℕ} {i : ℕ} {A Q : ℕ → ℕ}

open SigmaPairTarget (H1)
open SigmaSieve (Common precise)

theorem hit_eleven (n : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀ C : Finset (Polynomial (ℤ[X])),C.card^50≤ N →
      (∀ P∈C,Bidegree n P) →
      ∃ S : Finset (ℤ × ℤ),S.card^50≤ N^49 ∧ ∀ L A Q,Chain N L A Q →
        ∀ i : ℕ,i+1< L → AtCurve C (Q i) (A i) →
        (A i*Q i^2)^3≤ N^11 →
        ((Q (i+1):ℤ)-Q i,(A (i+1):ℤ)-A i)∈S := by
  filter_upwards [hit n,eventually_gt_atTop 0] with N g v
  intro C h d
  obtain ⟨S,s,e⟩ := g C h d
  refine ⟨S,s,?_⟩
  intro L A Q c i k p w
  have q := (c.edge (by omega : i< L)).src
  exact e L A Q c i k p (smaller v q.lq q.la w)

def Concentration :=
  ∃ L n : ℕ, 0< L ∧ ∀ᶠ N : ℕ in atTop,∃ C : Finset (Polynomial (ℤ[X])),
    C.card^50≤ N ∧ (∀ P∈C,Bidegree n P) ∧
    ∀ A Q,Chain N L A Q → ∃ i : ℕ,i+1< L ∧ AtCurve C (Q i) (A i) ∧
      (Q i)^3≤ N^5 ∧ (A i)^3≤ N^5

theorem from_concentration (h : Concentration) : H1 := by
  obtain ⟨L,n,l,w⟩ := h
  obtain ⟨K,k⟩ := eventually_atTop.1 ((small_lists n).and w)
  apply SigmaSieve.precise_iff.mpr
  refine ⟨L,49,K,l,?_⟩
  intro N r
  obtain ⟨g,C,b,d,u⟩ := k N r
  refine ⟨C.biUnion (inputs N),g C b d,?_⟩
  intro A Q c
  obtain ⟨i,t,p,v⟩ := u A Q c
  exact ⟨i,by omega,_,at_curve c t p v,rfl⟩

#print axioms hit_eleven
#print axioms from_concentration
end
end SigmaSlab

/-! Reversing the two prime coordinates preserves the rectangular degree condition. Put the smaller prime first in each of the two sectors. -/

namespace SigmaSlab
noncomputable section
open Filter Finset Polynomial SigmaMoving
open SigmaSkew (Two On)
open scoped Classical

variable {B N d n p q r a b h v L : ℕ} {T U : Finset (ℕ × ℕ)}
open SigmaSkew (ByAxis)
open SigmaSieve (Edge)
open SigmaSieve (Chain later)
variable {P : Polynomial (ℤ[X])}
variable {z : ℕ × ℕ} {i : ℕ} {A Q : ℕ → ℕ}

open SigmaPairTarget (H1)
open SigmaSieve (Common precise)
variable {f : Bool} {J : ℚ[X]} {m : ℕ}

def side (f : Bool) (z : ℕ × ℕ) := if f then z else z.swap

lemma curve_swap (g : OnCurve n T) : OnCurve n (T.image Prod.swap) := by
  obtain ⟨a,d,w⟩ := g
  refine ⟨fun j => a j.swap,?_,?_⟩
  · intro h
    exact d (funext fun i => congrFun h i.swap)
  intro y h
  obtain ⟨x,u,rfl⟩ := mem_image.mp h
  have e := w x u
  rw [value_eq] at e ⊢
  rw [←e,←Equiv.sum_comp (Equiv.prodComm (Fin n) (Fin n))
    (fun i => monoValue x i*a i)]
  exact sum_congr rfl (fun i _ => by simp [monoValue,mul_comm])

lemma orient (g : OnCurve n T) : OnCurve n (T.image (side f)) := by
  cases f
  · exact curve_swap g
  rwa [show side true=id by rfl,image_id]

def first (f : Bool) (z : ℕ × ℕ) := (side f z).1=min z.1 z.2

def rightWidth (f : Bool) := if f then 75 else 50
def threshold (f : Bool) := if f then 4 else 3

lemma Grid.box (r : Grid B N) (h : Two N z) (g : first f z) :
    Sizes B (rightWidth f) (side f z) := by
  have e : min z.1 z.2 ^3≤ N^5 := h.low
  obtain ⟨_,_,w,_⟩ := h.edge
  refine ⟨r.small (by rw [show (side f z).1=min z.1 z.2 from g];exact e),?_⟩
  cases f
  · exact w.src.base.trans ((Nat.pow_le_pow_left r.top 2).trans_eq (pow_mul B 25 2).symm)
  exact w.src.other.trans ((Nat.pow_le_pow_left r.top 3).trans_eq (pow_mul B 25 3).symm)

#print axioms curve_swap
#print axioms orient
#print axioms Grid.box
end
end SigmaSlab

/-! A line written in reverse order has the same uniform bound. A constant polynomial fixes the large coordinate, which costs less. -/

namespace SigmaSlab
noncomputable section
open Filter Finset Polynomial SigmaMoving
open SigmaSkew (Two On)
open scoped Classical

variable {B N d n p q r a b h v L : ℕ} {T U : Finset (ℕ × ℕ)}
open SigmaSkew (ByAxis)
open SigmaSieve (Edge)
open SigmaSieve (Chain later)
variable {P : Polynomial (ℤ[X])}
variable {z : ℕ × ℕ} {i : ℕ} {A Q : ℕ → ℕ}

open SigmaPairTarget (H1)
open SigmaSieve (Common precise)
variable {f : Bool} {J : ℚ[X]} {m : ℕ}

lemma Grid.reverse (r : Grid B N) (d : J.natDegree<2)
    (h : ∀ x∈T,x.2≤ B^42 ∧ Two N x) (a : ∀ x∈T,Matches J x.swap) :
    T.card≤ B^21 := by
  have b := r.large
  have u (x) (i : x∈T) : (x.1:ℚ)=J.coeff 1*x.2+J.coeff 0 := by
    have e := a x i
    unfold Matches at e
    rw [eq_X_add_C_of_natDegree_le_one (Nat.le_of_lt_succ d),
      eval_add,eval_mul,eval_X,eval_C,eval_C] at e
    exact e.symm
  by_cases q : J.coeff 1=0
  · rcases T.eq_empty_or_nonempty with t|⟨v,k⟩
    · simp [t]
    apply le_trans _ (Nat.pow_le_pow_right (by omega : 0< B) (by decide : 20≤21))
    apply r.vertical v.1 h
    intro x i
    have g : (x.1:ℚ)=v.1 := by rw [u x i,u v k,q,zero_mul,zero_mul]
    exact_mod_cast g
  apply r.oblique (u:=1/J.coeff 1) (z:=-J.coeff 0/J.coeff 1) (one_div_ne_zero q)
  intro x i
  refine ⟨?_,(h x i).2⟩
  unfold On
  rw [u x i]
  field_simp
  ring

lemma Grid.linear (r : Grid B N) (d : J.natDegree<2)
    (h : ∀ z∈T,first f z ∧ Two N z) (a : ∀ z∈T,Matches J (side f z)) :
    T.card≤ B^21 := by
  have u (x) (i : x∈T) := (r.box (h x i).2 (h x i).1).1
  cases f
  · exact r.reverse d (fun x i => ⟨u x i,(h x i).2⟩) a
  exact r.graph d (fun x i => ⟨u x i,(h x i).2⟩) a

#print axioms Grid.reverse
#print axioms Grid.linear
end
end SigmaSlab

/-! All points on constant and affine graphs, together with the exceptions from the determinant, cost less than a fixed power of the scale. -/

namespace SigmaSlab
noncomputable section
open Filter Finset Polynomial SigmaMoving
open SigmaSkew (Two On)
open scoped Classical

variable {B N d n p q r a b h v L : ℕ} {T U : Finset (ℕ × ℕ)}
open SigmaSkew (ByAxis)
open SigmaSieve (Edge)
open SigmaSieve (Chain later)
variable {P : Polynomial (ℤ[X])}
variable {z : ℕ × ℕ} {i : ℕ} {A Q : ℕ → ℕ}

open SigmaPairTarget (H1)
open SigmaSieve (Common precise)
variable {f : Bool} {J : ℚ[X]} {m : ℕ}

def linearPart (F : Finset ℚ[X]) (z : ℕ × ℕ) :=
  ∃ P∈F,P.natDegree<2 ∧ Matches P z

lemma side_inj (f : Bool) : Function.Injective (side f) := by
  have g : Function.LeftInverse (side f) (side f) := by
    intro x
    cases f <;> rfl
  exact g.injective

lemma Grid.waste (r : Grid B N) {F : Finset ℚ[X]} {S : Finset (ℕ × ℕ)}
    (a : F.card≤ B) (b : S.card≤ B^23)
    (h : ∀ z∈T,first f z ∧ Two N z)
    (v : ∀ z∈T,linearPart F (side f z) ∨ side f z∈S) :
    T.card≤2*B^23 := by
  have u : 0< B := by have := r.large;omega
  rw [two_mul]
  apply split_bound (fun z => linearPart F (side f z)) (fun z => side f z∈S) v
  · intro U j e
    have w : F.card*B^21≤ B^23 :=
      (Nat.mul_le_mul_right _ a).trans ((pow_succ' B 21).symm.le.trans
        (Nat.pow_le_pow_right u (by decide)))
    apply le_trans _ w
    apply SigmaArc.cover_count U F (fun z P => P.natDegree<2 ∧ Matches P (side f z)) _ e
    intro P _ R i t
    rcases R.eq_empty_or_nonempty with s|⟨z,s⟩
    · simp [s]
    exact r.linear (t z s).1 (fun y k => h _ (j (i k))) (fun y k => (t _ k).2)
  intro U _ e
  rw [←card_image_of_injective U (side_inj f)]
  exact (card_le_card (image_subset_iff.mpr e)).trans b

def genuine (f : Bool) (F : Finset ℚ[X]) :=
  F.filter (fun P => 2≤ P.natDegree ∧ P.natDegree< threshold f)

#print axioms side_inj
#print axioms Grid.waste
end
end SigmaSlab

/-! The only surviving graphs in one sector have degree at least two. For a fixed smaller cofactor the square base can be quadratic, and for a fixed smaller base the cofactor can be quadratic or cubic. -/

namespace SigmaSlab
noncomputable section
open Filter Finset Polynomial SigmaMoving
open SigmaSkew (Two On)
open scoped Classical

variable {B N d n p q r a b h v L : ℕ} {T U : Finset (ℕ × ℕ)}
open SigmaSkew (ByAxis)
open SigmaSieve (Edge)
open SigmaSieve (Chain later)
variable {P : Polynomial (ℤ[X])}
variable {z : ℕ × ℕ} {i : ℕ} {A Q : ℕ → ℕ}

open SigmaPairTarget (H1)
open SigmaSieve (Common precise)
variable {f : Bool} {J : ℚ[X]} {m : ℕ}

def Description (n f' : ℕ) (V : Finset ℕ) (F : Finset ℚ[X]) : Prop :=
  V.card≤ n ∧ F.card≤ n ∧ ∀ P∈F, 2≤ P.natDegree ∧ P.natDegree< f'

def Sector (N n : ℕ) (f : Bool) (T : Finset (ℕ × ℕ)) : Prop :=
  ∃ V : Finset ℕ,∃ F : Finset ℚ[X],∃ S : Finset (ℕ × ℕ),
    Description n (threshold f) V F ∧ S.card^25≤ N^24 ∧
    ∀ z∈T,Covered V F (side f z) ∨ z∈S

theorem sector (n : ℕ) (f : Bool) :
    ∀ᶠ N : ℕ in atTop,∀ T : Finset (ℕ × ℕ),OnCurve n T →
      (∀ z∈T,first f z ∧ Two N z) → Sector N n f T := by
  have w : ∀ᶠ B : ℕ in atTop,∀ U : Finset (ℕ × ℕ),
      (∀ z∈U,Sizes B (rightWidth f) z) → OnCurve n U → Cover n (threshold f) B U := by
    cases f
    · exact SigmaMoving.parabolas n
    exact SigmaMoving.cubics n
  obtain ⟨K,k⟩ := eventually_atTop.1 w
  filter_upwards [grids,eventually_ge_atTop ((max K (max n (2^25)))^24)] with N r h
  have b := (Nat.le_nthRoot_iff (by decide : 24≠0)).mpr h
  obtain ⟨d,a,p⟩ := (show K≤ Nat.nthRoot 24 N ∧ n≤ Nat.nthRoot 24 N ∧
    2^25≤ Nat.nthRoot 24 N by simpa only [max_le_iff] using b)
  intro T e u
  have g : ∀ z∈T.image (side f),Sizes (Nat.nthRoot 24 N) (rightWidth f) z := by
    intro y h
    obtain ⟨z,j,rfl⟩ := mem_image.mp h
    exact r.box (u z j).2 (u z j).1
  obtain ⟨V,F,S,i,j,t,s,m⟩ := k _ d _ g (orient e)
  let A := T.filter (fun z => linearPart F (side f z) ∨ side f z∈S)
  have y : A.card^25≤ N^24 := by
    apply r.absorb p
    exact r.waste (j.trans a) s (fun z l => u z (mem_filter.mp l).1)
      (fun _ l => (mem_filter.mp l).2)
  refine ⟨V,genuine f F,A,⟨i,(card_filter_le _ _).trans j,
    fun _ l => (mem_filter.mp l).2⟩,y,?_⟩
  intro z l
  rcases m _ (mem_image_of_mem (side f) l) with (v|⟨P,o,c⟩)|v
  · exact .inl (.inl v)
  · rcases lt_or_ge P.natDegree 2 with q|q
    · exact .inr (mem_filter.mpr ⟨l,.inl ⟨P,o,q,c⟩⟩)
    exact .inl (.inr ⟨P,mem_filter.mpr ⟨o,q,t _ o⟩,c⟩)
  exact .inr (mem_filter.mpr ⟨l,.inr v⟩)

#print axioms sector
end
end SigmaSlab

/-! A list of equations has one common collection of minima, surviving graphs and exceptional pairs for every chain and every position with two more steps. -/

namespace SigmaSlab
noncomputable section
open Filter Finset Polynomial SigmaMoving
open SigmaSkew (Two On)
open scoped Classical

variable {B N d n p q r a b h v L : ℕ} {T U : Finset (ℕ × ℕ)}
open SigmaSkew (ByAxis)
open SigmaSieve (Edge)
open SigmaSieve (Chain later)
variable {P : Polynomial (ℤ[X])}
variable {z : ℕ × ℕ} {i : ℕ} {A Q : ℕ → ℕ}

open SigmaPairTarget (H1)
open SigmaSieve (Common precise)
variable {f : Bool} {J : ℚ[X]} {m : ℕ}

def sample (N : ℕ) (f : Bool) (P : Polynomial (ℤ[X])) :=
  (range (N^2+1) ×ˢ range (N^3+1)).filter fun z =>
    P.evalEval (z.1:ℤ) (z.2:ℤ)=0 ∧ first f z ∧ Two N z

lemma sample_mem (t : Two N z) (e : first f z)
    (q : P.evalEval (z.1:ℤ) (z.2:ℤ)=0) : z∈sample N f P :=
  mem_filter.mpr ⟨t.mem_grid,q,e,t⟩

theorem family (n : ℕ) (f : Bool) :
    ∀ᶠ N : ℕ in atTop,∀ C : Finset (Polynomial (ℤ[X])),C.card^50≤ N →
      (∀ P∈C,Bidegree n P) →
      ∃ V : Finset ℕ,∃ F : Finset ℚ[X],∃ S : Finset (ℕ × ℕ),
        Description (C.card*n) (threshold f) V F ∧ S.card^50≤ N^49 ∧
        ∀ z : ℕ × ℕ,Two N z → first f z → AtCurve C z.1 z.2 →
          Covered V F (side f z) ∨ z∈S := by
  filter_upwards [sector n f] with N g
  intro C u d
  have a : ∀ P∈C,Sector N n f (sample N f P) := by
    intro P e
    exact g _ ((d P e).curve (fun _ j => (mem_filter.mp j).2.1))
      (fun _ j => (mem_filter.mp j).2.2)
  unfold Sector at a
  choose! V F S h using a
  refine ⟨C.biUnion V,C.biUnion F,C.biUnion S,⟨?_,?_,?_⟩,?_,?_⟩
  · exact card_biUnion_le_card_mul _ _ _ (fun P e => (h P e).1.1)
  · exact card_biUnion_le_card_mul _ _ _ (fun P e => (h P e).1.2.1)
  · intro J t
    obtain ⟨P,e,w⟩ := mem_biUnion.mp t
    exact (h P e).1.2.2 _ w
  · exact union_count u (fun P e => (h P e).2.1)
  intro z t e c
  obtain ⟨P,i,p⟩ := c
  rcases (h P i).2.2 z (sample_mem t e p) with (k|⟨J,m,b⟩)|k
  · exact .inl (.inl (mem_biUnion.mpr ⟨P,i,k⟩))
  · exact .inl (.inr ⟨J,mem_biUnion.mpr ⟨P,i,m⟩,b⟩)
  exact .inr (mem_biUnion.mpr ⟨P,i,k⟩)

#print axioms sample_mem
#print axioms family
end
end SigmaSlab

/-! Unite the two exceptional lists and the balanced region. Record the residual condition only when the larger prime is above the five-thirds power. -/

namespace SigmaSlab
noncomputable section
open Filter Finset Polynomial SigmaMoving
open SigmaSkew (Two On)
open scoped Classical

variable {B N d n p q r a b h v L : ℕ} {T U : Finset (ℕ × ℕ)}
open SigmaSkew (ByAxis)
open SigmaSieve (Edge)
open SigmaSieve (Chain later)
variable {P : Polynomial (ℤ[X])}
variable {z : ℕ × ℕ} {i : ℕ} {A Q : ℕ → ℕ}

open SigmaPairTarget (H1)
open SigmaSieve (Common precise)
variable {f : Bool} {J : ℚ[X]} {m : ℕ}

lemma union_three {V : Finset (ℕ × ℕ)} (b : 3^100≤ N)
    (h : T.card^50≤ N^49) (e : U.card^50≤ N^49) (j : V.card^50≤ N^49) :
    (T∪U∪V).card^100≤ N^99 := by
  let M := Nat.nthRoot 50 (N^49)
  have k (t : ℕ) (g : t^50≤ N^49) : t≤ M :=
    (Nat.le_nthRoot_iff (by decide : 50≠0)).mpr g
  have c : (T∪U∪V).card≤3*M := by
    apply (card_union_le _ _).trans
    have w := card_union_le T U
    have := k _ h
    have := k _ e
    have := k _ j
    omega
  apply (Nat.pow_le_pow_left c _).trans
  rw [mul_pow,show 100=50*2 by rfl,pow_mul M]
  have a : M^50≤ N^49 := (Nat.le_nthRoot_iff (by decide : 50≠0)).mp le_rfl
  apply (Nat.mul_le_mul b (Nat.pow_le_pow_left a 2)).trans
  rw [←pow_mul,←pow_succ']

def High (N : ℕ) (V : Finset ℕ) (F : Finset ℚ[X]) (x y : ℕ) :=
  x≤ y ∧ N^5< y^3 ∧ Covered V F (x,y)

def Pieces (N n : ℕ) (C : Finset (Polynomial (ℤ[X]))) :=
  ∃ V W : Finset ℕ,∃ F G : Finset ℚ[X],∃ S : Finset (ℕ × ℕ),
    Description (C.card*n) 4 V F ∧ Description (C.card*n) 3 W G ∧ S.card^100≤ N^99 ∧
    ∀ z : ℕ × ℕ,Two N z → AtCurve C z.1 z.2 →
      z∈S ∨ High N V F z.1 z.2 ∨ High N W G z.2 z.1

#print axioms union_three
end
end SigmaSlab

/-! A uniform classification at all sizes in the original quintic box. The same exceptional list and graph families work simultaneously at every visit with two more transitions. -/

namespace SigmaSlab
noncomputable section
open Filter Finset Polynomial SigmaMoving
open SigmaSkew (Two On)
open scoped Classical

variable {B N d n p q r a b h v L : ℕ} {T U : Finset (ℕ × ℕ)}
open SigmaSkew (ByAxis)
open SigmaSieve (Edge)
open SigmaSieve (Chain later)
variable {P : Polynomial (ℤ[X])}
variable {z : ℕ × ℕ} {i : ℕ} {A Q : ℕ → ℕ}

open SigmaPairTarget (H1)
open SigmaSieve (Common precise)
variable {f : Bool} {J : ℚ[X]} {m : ℕ}

theorem quintic (n : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀ C : Finset (Polynomial (ℤ[X])),C.card^50≤ N →
      (∀ P∈C,Bidegree n P) → Pieces N n C := by
  filter_upwards [family n true,family n false,small_lists n,
    eventually_ge_atTop (3^100)] with N g h e b
  intro C c d
  obtain ⟨V,F,T,u,t,l⟩ := g C c d
  obtain ⟨W,G,U,v,s,k⟩ := h C c d
  refine ⟨V,W,F,G,T∪U∪C.biUnion (inputs N),u,v,union_three b t s (e C c d),?_⟩
  intro z r a
  by_cases w : z.1^3≤ N^5 ∧ z.2^3≤ N^5
  · obtain ⟨P,o,p⟩ := a
    exact .inl (mem_union_right _ (mem_biUnion.mpr
      ⟨P,o,Eligible.mem ⟨p,w.1,w.2,r⟩⟩))
  rcases le_total z.1 z.2 with j|j
  · have i : first true z := (min_eq_left j).symm
    have q : N^5< z.2^3 := lt_of_not_ge fun q => w ⟨(Nat.pow_le_pow_left j 3).trans q,q⟩
    rcases l z r i a with o|o
    · exact .inr (.inl ⟨j,q,o⟩)
    exact .inl (mem_union_left _ (mem_union_left _ o))
  have i : first false z := (min_eq_right j).symm
  have q : N^5< z.1^3 := lt_of_not_ge fun q => w ⟨q,(Nat.pow_le_pow_left j 3).trans q⟩
  rcases k z r i a with o|o
  · exact .inr (.inr ⟨j,q,o⟩)
  exact .inl (mem_union_left _ (mem_union_right _ o))

#print axioms quintic
end
end SigmaSlab

/-! One list of signed differences outside the two specified families, independent of the chain length. -/

namespace SigmaSlab
noncomputable section
open Filter Finset Polynomial SigmaMoving
open SigmaSkew (Two On)
open scoped Classical

variable {B N d n p q r a b h v L : ℕ} {T U : Finset (ℕ × ℕ)}
open SigmaSkew (ByAxis)
open SigmaSieve (Edge)
open SigmaSieve (Chain later)
variable {P : Polynomial (ℤ[X])}
variable {z : ℕ × ℕ} {i : ℕ} {A Q : ℕ → ℕ}

open SigmaPairTarget (H1)
open SigmaSieve (Common precise)
variable {f : Bool} {J : ℚ[X]} {m : ℕ}

theorem visit (n : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀ C : Finset (Polynomial (ℤ[X])),C.card^50≤ N →
      (∀ P∈C,Bidegree n P) →
      ∃ V W : Finset ℕ,∃ F G : Finset ℚ[X],∃ S : Finset (ℤ × ℤ),
        Description (C.card*n) 4 V F ∧ Description (C.card*n) 3 W G ∧ S.card^100≤ N^99 ∧
        ∀ L A Q,Chain N L A Q → ∀ i : ℕ,i+1< L → AtCurve C (Q i) (A i) →
          ((Q (i+1):ℤ)-Q i,(A (i+1):ℤ)-A i)∈S ∨
          High N V F (Q i) (A i) ∨ High N W G (A i) (Q i) := by
  filter_upwards [quintic n] with N e
  intro C c d
  obtain ⟨V,W,F,G,T,u,v,t,h⟩ := e C c d
  refine ⟨V,W,F,G,T.image diff,u,v,(Nat.pow_le_pow_left card_image_le _).trans t,?_⟩
  intro L A Q g i l p
  refine (h _ (two g l) p).imp_left ?_
  intro k
  refine mem_image.mpr ⟨_,k,?_⟩
  rw [diff,SigmaSieve.definite (g.edge (by omega : i< L))]

#print axioms visit
end
end SigmaSlab
