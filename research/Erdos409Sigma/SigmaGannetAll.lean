import SigmaBitternAll
import SigmaPuffinPaper

/-! Arbitrarily long bounded intervals in the sigma iteration: disconnected extension graphs or cyclic divisibility constraints. The repeated prime exponents are unrestricted. -/

/- In arbitrarily long finite realizations, the orders at some primes may tend to infinity together while staying far from both ends. -/

namespace SigmaGannet
noncomputable section
open Function Finset
open scoped Classical
variable {c x y a b g : ℕ → ℕ} {i j k l m n r s t u v A B C D K L M N p : ℕ}
open SigmaBittern
variable {Y : ℕ → ℕ → ℕ} {T : Finset ℕ} {H : ℕ → ℕ}

def High (Y : ℕ → ℕ → ℕ) (T : Finset ℕ) :=
  ∀ n : ℕ,∃ N i : ℕ,n≤ i ∧ i+n≤ N ∧ ∀ p∈T,n≤(Y N i).factorization p

theorem greatest (Y : ℕ → ℕ → ℕ) (S : Finset ℕ) :
    ∃ T : Finset ℕ, High Y T ∧ ∃ K : ℕ, ∀ N i : ℕ,K≤ i → i+K≤ N →
      (∀ p∈T,K≤(Y N i).factorization p) → ∀ p∈S,p∉T → (Y N i).factorization p < K := by
  let L := S.powerset.filter (High Y)
  have r : (∅ : Finset ℕ)∈L :=
    mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),fun n => ⟨n+n,n,le_rfl,le_rfl,by simp⟩⟩
  obtain ⟨T,t,w⟩ := exists_max_image L Finset.card ⟨_,r⟩
  obtain ⟨u,h⟩ := mem_filter.mp t
  have q := mem_powerset.mp u
  have g (p : ℕ) : ∃ n,∀ N i : ℕ,n≤ i → i+n≤ N → (∀ r∈T,n≤(Y N i).factorization r) →
      p∈S → p∉T → (Y N i).factorization p< n := by
    by_contra! e
    obtain ⟨_,_,_,_,_,p₀,p₁,_⟩ := e 0
    have z : insert p T ∈ L := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset p₀ q),?_⟩
      intro n
      obtain ⟨N,i,a,l,b,_,_,d⟩ := e n
      refine ⟨N,i,a,l,?_⟩
      intro k j
      rcases mem_insert.mp j with rfl|v
      · exact d
      exact b k v
    have m := w _ z
    rw [card_insert_of_notMem p₁] at m
    omega
  choose W z using g
  obtain ⟨K,v⟩ := (S.image W).exists_le
  refine ⟨T,h,K,fun N i a l b p s e => ?_⟩
  have k := v (W p) (mem_image_of_mem W s)
  exact (z p N i (k.trans a) (by omega) (fun r j => k.trans (b r j)) s e).trans_le k

#print axioms High
#print axioms greatest
end
end SigmaGannet

/- A finite row obeying a homogeneous recurrence, with letters read from the residue and bounded extra data. -/

namespace SigmaGannet
noncomputable section
open Function Finset
open scoped Classical
variable {c x y a b g : ℕ → ℕ} {i j k l m n r s t u v A B C D K L M N p : ℕ}
open SigmaBittern
variable {Y : ℕ → ℕ → ℕ} {T : Finset ℕ} {H : ℕ → ℕ}

structure Row (c y H a g : ℕ → ℕ) (M A N : ℕ) : Prop where
  pos : ∀ i≤ N,0< y i
  step : ∀ i≥ A,i< N → g (c i)*y (i+1)=a (c i)*y i
  read : ∀ i≤ N,∀ j≤ N,H i=H j → y i ≡ y j [MOD M] → c i=c j

lemma drop (k : Bounds c a b g B) (w : Row c y H a g M A N)
    (i n p : ℕ) (l : A≤ i) (r : i+n ≤ N) :
    (y i).factorization p ≤ n*B+(y (i+n)).factorization p := by
  induction n with
  | zero => simp
  | succ n ih =>
    have j := k.pos (i+n)
    have u := ((k.up (i+n)).trans_le (k.mul (i+n))).le
    have s := Nat.factorization_lt p j.ne'
    have f := congrArg (fun z : ℕ => z.factorization p) (w.step (i+n) (by omega) (by omega))
    rw [Nat.factorization_mul j.ne' (w.pos _ (by omega)).ne',
      Nat.factorization_mul (j.trans (k.up (i+n))).ne' (w.pos _ (by omega)).ne',
      Finsupp.add_apply,Finsupp.add_apply] at f
    rw [Nat.succ_mul,←Nat.add_assoc i n 1]
    have := ih (by omega)
    omega

theorem window (k : Bounds c a b g B) (w : ∀ N, Row c (Y N) H a g M A N) :
    ∃ T K, ∀ L J : ℕ,∃ N j : ℕ,A+J≤ j ∧ j+L≤ N ∧
      ∀ i,j≤ i → i≤ j+L → Ready M K T (Y N i) := by
  obtain ⟨T,z,K,d⟩ := greatest Y M.primeFactors
  refine ⟨T,K,?_⟩
  intro L J
  obtain ⟨N,j,h,l,f⟩ := z (A+J+K+M+L*B+L)
  refine ⟨N,j,by omega,by omega,?_⟩
  intro i u r
  have b₀ (p : ℕ) (e : p∈T) : K+M≤(Y N i).factorization p := by
    have a₀ := drop k (w N) j (i-j) p (by omega) (by omega)
    rw [Nat.add_sub_of_le u] at a₀
    have t := Nat.mul_le_mul_right B (show i-j≤ L by omega)
    have := f p e
    omega
  exact ⟨fun p e => (Nat.le_add_left M K).trans (b₀ p e),
    d N i (by omega) (by omega) (fun p e => (Nat.le_add_right K M).trans (b₀ p e))⟩

#print axioms Row
#print axioms drop
#print axioms window
end
end SigmaGannet

/- Bounded-period factors in a word with consistent bounded offsets and arbitrarily long finite homogeneous realizations. -/

namespace SigmaGannet
noncomputable section
open Function Finset
open scoped Classical
variable {c x y a b g : ℕ → ℕ} {i j k l m n r s t u v A B C D K L M N p : ℕ}
open SigmaBittern
variable {Y : ℕ → ℕ → ℕ} {T : Finset ℕ} {H : ℕ → ℕ}

lemma products (k : Bounds c a b g B) (w : Row c y H a g M A N)
    (u : A≤ i) (v : A≤ j) (l : i≤ j) (h : j+n≤ N) (e : Same c i j n) :
    y i*y (j+n)=y j*y (i+n) := by
  induction n with
  | zero => simp [mul_comm]
  | succ n ih =>
    have t := ih (by omega) (e.weaken (Nat.le_succ _))
    have s := w.step (j+n) (by omega) (by omega)
    rw [←e n (by omega)] at s
    apply mul_left_cancel₀ (k.pos (i+n)).ne'
    rw [←Nat.add_assoc j n 1,←Nat.add_assoc i n 1,mul_left_comm _ (y i),s,
      mul_left_comm _ (y j),w.step (i+n) (by omega) (by omega),mul_left_comm (y i),
      mul_left_comm (y j),t]

lemma keep (k : Bounds c a b g B) (w : Row c y H a g M A N)
    (o : Offset c a b g H A D) (m : 0< M) (l : A≤ i) (f : H i=H j)
    (q : y i≡y j [MOD M^(K+M)]) (u : i≤ j) (h : j+n≤ N)
    (z : ∀ t,i≤ t → t≤ j+n → Ready M K T (y t)) :
    Same c i j n ∧ H (i+n)=H (j+n) := by
  induction n with
  | zero => exact ⟨fun _ h => by omega,by simpa using f⟩
  | succ n ih =>
    obtain ⟨b',v⟩ := ih (by omega) (fun t r s => z _ r (by omega))
    have g' := relation m (w.pos i (by omega)) (z i le_rfl (by omega))
      (z (i+n) (by omega) (by omega)) (z (j+n) (by omega) (by omega))
      q (products k w l (by omega) u (by omega) b')
    have j' := w.read _ (by omega) _ (by omega) v g'
    refine ⟨b'.last j',?_⟩
    have a' := o (i+n) (by omega)
    rw [j',v] at a'
    rw [←Nat.add_assoc i n 1,←Nat.add_assoc j n 1]
    exact mul_left_cancel₀ (k.pos (j+n)).ne' (Nat.add_right_cancel
      (a'.trans (o (j+n) (by omega)).symm))

theorem pieces (k : Bounds c a b g B) (w : ∀ N, Row c (Y N) H a g M A N)
    (o : Offset c a b g H A D) (m : 0< M) (h : ∀ i,H i≤ K) : Powers c := by
  obtain ⟨T,C,z⟩ := window k w
  let V := M^(C+M)
  have j : 0< V := pow_pos m _
  let P := (K+1)*V
  refine ⟨P,?_⟩
  intro n J
  obtain ⟨N,a',l,b',r⟩ := z (P+n) J
  obtain ⟨i,p,l',v,g',i',j'⟩ := collision (Y N) h j a'
  change l'≤ a'+P at g'
  refine ⟨i,by omega,l'-i,by omega,by omega,?_⟩
  rw [Nat.add_sub_of_le v.le]
  exact (keep k (w N) o m (by omega) i' j' v.le (by omega)
    (n:=n) (T:=T) (fun t l₀ l₁ => r t (by omega) (by omega))).1

#print axioms products
#print axioms keep
#print axioms pieces
end
end SigmaGannet

/- Passing from uniform recurrence to common return lengths, and from modular paths to integral offsets, with no restriction on cross divisibility. -/

namespace SigmaGannet
noncomputable section
open Function Finset
open scoped Classical
variable {c x y a b g : ℕ → ℕ} {i j k l m n r s t u v A B C D K L M N p : ℕ}
open SigmaBittern
variable {Y : ℕ → ℕ → ℕ} {T : Finset ℕ} {H : ℕ → ℕ}
open ArithmeticFunction hiding log
open scoped ArithmeticFunction.sigma
open SigmaExtension (Admits Uniform ConnectedAt Bounded Match price sigma_ge sigma_bound ordinary)

lemma common (v : Bounded c B) (h : Uniform c) : Gaps c := by
  intro n
  let W := Fin n → Fin (B+1)
  let word (i : ℕ) : W := fun t => ⟨c (i+t),Nat.lt_succ_of_le (v _).2⟩
  have g (f : W) : ∃ L,∀ i,word i=f → ∀ j,∃ r≤ L,Match c i (j+r) n := by
    by_cases a : ∃ i,word i=f
    · obtain ⟨i,rfl⟩ := a
      obtain ⟨L,t⟩ := h i n
      refine ⟨L,fun k e j => ?_⟩
      obtain ⟨r,s,u⟩ := t j
      refine ⟨r,s,?_⟩
      intro l d
      exact (congrArg (fun w : W => (w ⟨l,d⟩).val) e).trans (u l d)
    exact ⟨0,fun i e => (a ⟨i,e⟩).elim⟩
  choose L z using g
  obtain ⟨K,t⟩ := (univ.image L).exists_le
  refine ⟨0,K,fun i _ j _ => ?_⟩
  obtain ⟨r,s,u⟩ := z _ i rfl j
  have a := s.trans (t _ (mem_image_of_mem L (mem_univ _)))
  exact ⟨j+r,by omega,by omega,u⟩

lemma bound (v : Bounded c B) (t : ∀ i,1< c i) :
    Bounds c (σ 1) price id (B^3+B^2) := by
  have s (i : ℕ) := (sigma_bound (c i)).trans (Nat.pow_le_pow_left (v i).2 2)
  refine ⟨fun i => (v i).1,fun i => sigma_ge (t i),fun i => (s i).trans (by omega),?_⟩
  intro i
  have l := s i
  have q : price (c i) ≤ B*B^2 := Nat.mul_le_mul (v i).2 (by omega)
  rw [show B*B^2=B^3 by ring] at q
  omega

lemma center (a : Admits c) (v : Bounded c B) (t : ∀ i,1< c i)
    (u : Uniform c) (z : ∀ n≥ m,ConnectedAt c n) :
    Centered c (σ 1) price id := by
  apply recover (m:=m) (A:=0) (bound v t) (common v u)
  intro p pr e
  let _ : Fact p.Prime := ⟨pr⟩
  obtain ⟨y,h,f⟩ := SigmaExtension.modular a v (by omega : B^2< p) u z
  refine ⟨y,fun i _ j _ k => h i j k,?_⟩
  intro i _
  have j := sigma_ge (t i)
  rw [id_eq,price,Nat.cast_mul,Nat.cast_sub (by omega : 1≤σ 1 (c i)),Nat.cast_one]
  exact f i

#print axioms common
#print axioms bound
#print axioms center
end
end SigmaGannet

/- Every uniformly recurrent word of bounded cofactors that has arbitrarily long prime realizations and eventually connected extension graphs is periodic. -/

namespace SigmaGannet
noncomputable section
open Function Finset
open scoped Classical
variable {c x y a b g : ℕ → ℕ} {i j k l m n r s t u v A B C D K L M N p : ℕ}
open SigmaBittern
variable {Y : ℕ → ℕ → ℕ} {T : Finset ℕ} {H : ℕ → ℕ}
open ArithmeticFunction hiding log
open scoped ArithmeticFunction.sigma
open SigmaExtension (Admits Uniform ConnectedAt Bounded Match price sigma_ge sigma_bound ordinary)

lemma realize (a : Admits c) (v : Bounded c B)
    (o : Offset c (σ 1) price id H A D) (d : 0< D) (N : ℕ) :
    ∃ y, Row c y H (σ 1) id (D*B.factorial) A N := by
  obtain ⟨x,q,t⟩ := a (N+1) B
  have h (i : ℕ) (l : i≤ N) : (x i).gcd B.factorial=c i := by
    obtain ⟨f,r,g,_⟩ := t i (by omega)
    exact SigmaPuffin.read_gcd (v i).1 (v i).2 r g f
  refine ⟨fun i => D*x i+H i,?_,?_,?_⟩
  · intro i l
    obtain ⟨e,r,_⟩ := t i (by omega)
    rw [e]
    exact Nat.add_pos_left (Nat.mul_pos d (Nat.mul_pos (v i).1 r.pos)) _
  · intro i u l
    obtain ⟨e,r,_,f,w⟩ := t i (by omega)
    have j := o i u
    simp only [id_eq] at j ⊢
    rw [mul_add,mul_left_comm,ordinary (v i).1 r f e w,mul_add,mul_left_comm D,add_assoc,
      add_comm (D*price (c i)),j,mul_add]
  intro i l j k e s
  rw [e] at s
  have f : x i ≡ x j [MOD B.factorial] :=
    Nat.ModEq.mul_left_cancel' d.ne' ((Nat.ModEq.refl (H j)).add_right_cancel s)
  exact (h i l).symm.trans (f.gcd_eq.trans (h j k))

lemma pure (h : Uniform c) (s : Periodic c) :
    ∃ d : ℕ,0< d ∧ ∀ i,c (i+d)=c i := by
  obtain ⟨J,d,t,e⟩ := s
  refine ⟨d,t,fun i => ?_⟩
  obtain ⟨_,p⟩ := h i (d+1)
  obtain ⟨k,_,a⟩ := p J
  have f : c i=c (J+k) := by simpa using a 0 (by omega)
  exact (a d (by omega)).trans ((e _ (by omega)).symm.trans f.symm)

theorem periodic (a : Admits c) (v : Bounded c B) (t : ∀ i,1< c i)
    (u : Uniform c) (z : ∀ n≥ m,ConnectedAt c n) :
    ∃ d : ℕ,0< d ∧ ∀ i,c (i+d)=c i := by
  obtain ⟨A,D,K,d,H,r,o⟩ := center a v t u z
  choose Y w using realize a v (H:=H) (A:=A) o d
  exact pure u (SigmaBittern.periodic (common v u)
    (pieces (bound v t) w o (mul_pos d (Nat.factorial_pos _)) r))

#print axioms realize
#print axioms pure
#print axioms periodic
end
end SigmaGannet

/- Every interval has three equal pairwise gcds after including the letters at its two ends. -/

namespace SigmaGannet
noncomputable section
open Function Finset
open scoped Classical
variable {c x y a b g : ℕ → ℕ} {i j k l m n r s t u v A B C D K L M N p : ℕ}
open SigmaBittern
variable {Y : ℕ → ℕ → ℕ} {T : Finset ℕ} {H : ℕ → ℕ}
open ArithmeticFunction hiding log
open scoped ArithmeticFunction.sigma
open SigmaExtension (Admits Uniform ConnectedAt Bounded Match price sigma_ge sigma_bound ordinary)
open SigmaExtension (topCoeff bottom bias gcd_sum top_gt rad Repeat)
open SigmaOuzel (num den)
variable {d q r' E W U V : ℕ}

lemma pairwise (t : 0< U) (s : 0< V) (h : p.Prime) (j : q.Prime)
    (l : V< p) (m : U< q) (e : V*q=U*p+E) :
    E.gcd U=U.gcd V ∧ E.gcd V=U.gcd V := by
  have a := h.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt s l)
  have b := j.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt t m)
  constructor
  · rw [←Nat.gcd_mul_left_add_left U E p,←e,b.gcd_mul_right_cancel,Nat.gcd_comm]
  have k : V∣U*p+E := ⟨q,e.symm⟩
  exact (gcd_sum k).symm.trans (a.gcd_mul_right_cancel _)

theorem equal (a : Admits c) (v : Bounded c B) (i d : ℕ) :
    (bias c i d).gcd (topCoeff c i d*c i)=(topCoeff c i d*c i).gcd (bottom c i d*c (i+d)) ∧
    (bias c i d).gcd (bottom c i d*c (i+d))=(topCoeff c i d*c i).gcd (bottom c i d*c (i+d)) := by
  obtain ⟨x,q,l,w⟩ := a.patch v (i+d) (topCoeff c i d*c i+bottom c i d*c (i+d))
  obtain ⟨u,h,s⟩ := l i (by omega)
  obtain ⟨e,k,t⟩ := l _ le_rfl
  have z := w i d le_rfl
  rw [e,u,←mul_assoc,←mul_assoc] at z
  have r := v.prod_pos i d
  exact pairwise (Nat.mul_pos r.2 (v _).1) (Nat.mul_pos r.1 (v _).1) h k
    (by omega) (by omega) z

theorem same_end (a : Admits c) (v : Bounded c B) (e : Match c i j d) (r : 0< d) :
    (topCoeff c i d*c i).gcd (bottom c i d*c (i+d))=
    (topCoeff c i d*c i).gcd (bottom c i d*c (j+d)) := by
  obtain ⟨b,t,z⟩ := e.parameters
  have l : c i=c j := e 0 r
  rw [←(equal a v i d).1,b,t,z,l,(equal a v j d).1]

#print axioms pairwise
#print axioms equal
#print axioms same_end
end
end SigmaGannet

/- After cancelling the common content of the period, the new constant term is coprime to both reduced coefficients. -/

namespace SigmaGannet
noncomputable section
open Function Finset
open scoped Classical
variable {c x y a b g : ℕ → ℕ} {i j k l m n r s t u v A B C D K L M N p : ℕ}
open SigmaBittern
variable {Y : ℕ → ℕ → ℕ} {T : Finset ℕ} {H : ℕ → ℕ}
open ArithmeticFunction hiding log
open scoped ArithmeticFunction.sigma
open SigmaExtension (Admits Uniform ConnectedAt Bounded Match price sigma_ge sigma_bound ordinary)
open SigmaExtension (topCoeff bottom bias gcd_sum top_gt rad Repeat)
open SigmaOuzel (num den)
variable {d q r' E W U V : ℕ}

def scale (c : ℕ → ℕ) (i d : ℕ) :=
  (topCoeff c i d).gcd (bottom c i d)*c i

def jump (c : ℕ → ℕ) (i d : ℕ) := bias c i d / scale c i d

lemma scale_pos (v : Bounded c B) (i d : ℕ) : 0< scale c i d :=
  Nat.mul_pos (Nat.gcd_pos_of_pos_right _ (v.prod_pos i d).1) (v i).1

lemma identities (v : Bounded c B) (i d : ℕ) :
    scale c i d*num c i d=topCoeff c i d*c i ∧
    scale c i d*den c i d=bottom c i d*c i ∧
    (den c i d).Coprime (num c i d) := by
  constructor
  · rw [scale,num,mul_right_comm,Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)]
  refine ⟨?_,(Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ (v.prod_pos i d).1)).symm⟩
  rw [scale,den,mul_right_comm,Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)]

theorem reduced (a : Admits c) (v : Bounded c B) (f : c (i+d)=c i) :
    scale c i d*jump c i d=bias c i d ∧
    (jump c i d).Coprime (num c i d*den c i d) := by
  obtain ⟨l,r⟩ := equal a v i d
  rw [f,Nat.gcd_mul_right] at l r
  have m : scale c i d ∣ bias c i d := by
    change (topCoeff c i d).gcd (bottom c i d)*c i ∣ _
    rw [←l]
    exact Nat.gcd_dvd_left _ _
  have h : scale c i d*jump c i d=bias c i d := Nat.mul_div_cancel' m
  obtain ⟨s,t,_⟩ := identities v i d
  have k := (scale_pos v i d).ne'
  refine ⟨h,Nat.coprime_mul_iff_right.mpr ⟨?_,?_⟩⟩
  · apply mul_left_cancel₀ k
    rwa [←Nat.gcd_mul_left,h,s,mul_one]
  apply mul_left_cancel₀ k
  rwa [←Nat.gcd_mul_left,h,t,mul_one]

#print axioms scale
#print axioms jump
#print axioms scale_pos
#print axioms identities
#print axioms reduced
end
end SigmaGannet

/- Prime divisors of the reduced translation condition give a finite test on repeated blocks for arbitrary bounded cofactors. -/

namespace SigmaGannet
noncomputable section
open Function Finset
open scoped Classical
variable {c x y a b g : ℕ → ℕ} {i j k l m n r s t u v A B C D K L M N p : ℕ}
open SigmaBittern
variable {Y : ℕ → ℕ → ℕ} {T : Finset ℕ} {H : ℕ → ℕ}
open ArithmeticFunction hiding log
open scoped ArithmeticFunction.sigma
open SigmaExtension (Admits Uniform ConnectedAt Bounded Match price sigma_ge sigma_bound ordinary)
open SigmaExtension (topCoeff bottom bias gcd_sum top_gt rad Repeat)
open SigmaOuzel (num den)
variable {d q r' E W U V : ℕ}

lemma stronger (v : Bounded c B) (t : ∀ i,1< c i) (i : ℕ) (s : 0< d) :
    den c i d < num c i d := by
  apply lt_of_mul_lt_mul_left (a:=scale c i d)
  obtain ⟨u,w,_⟩ := identities v i d
  rw [u,w]
  · exact Nat.mul_lt_mul_of_pos_right (top_gt v t i s) (v i).1
  exact Nat.zero_le _

theorem translation (a : Admits c) (v : Bounded c B) (t : ∀ i,1< c i) (s : 0< d)
    (pr : p.Prime) (e : Repeat c i d (p-1))
    (n : p ∣ num c i d-den c i d) : p ∣ jump c i d := by
  have f : c (i+d)=c i := by
    simpa only [one_mul,add_zero] using e 1 (by have := pr.two_le;omega) 0 s
  obtain ⟨z,_⟩ := reduced a v f
  obtain ⟨u,w,k⟩ := identities v i d
  obtain ⟨q,h,r⟩ := a.power v e s p
  apply SigmaExtension.zero_bias k (one_dvd _) pr
    ((Nat.modEq_iff_dvd' (stronger v t i s).le).mpr n) q h
  intro j l
  apply mul_left_cancel₀ (scale_pos v i d).ne'
  rw [one_mul,one_mul,mul_add,←mul_assoc,←mul_assoc,u,w,z,mul_assoc,mul_assoc]
  exact r j l

def Pass (c : ℕ → ℕ) (i d : ℕ) :=
  den c i d < num c i d ∧ scale c i d*jump c i d=bias c i d ∧
  (jump c i d).Coprime (num c i d*den c i d) ∧ rad (num c i d-den c i d) ∣ jump c i d

theorem check (a : Admits c) (v : Bounded c B) (t : ∀ i,1< c i) (s : 0< d)
    (u : ∀ j,c (j+d)=c j) (i : ℕ) : Pass c i d := by
  obtain ⟨w,y⟩ := reduced a v (u i)
  refine ⟨stronger v t i s,w,y,?_⟩
  by_cases z : jump c i d=0
  · rw [z]
    exact dvd_zero _
  apply (Nat.radical_dvd_iff z).mpr
  intro p hp
  obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.mem_primeFactors.mpr ⟨pr,translation a v t s pr
    (SigmaExtension.repeat_of_period u i (p-1)) dv,z⟩

#print axioms stronger
#print axioms translation
#print axioms Pass
#print axioms check
end
end SigmaGannet

/- Select a uniformly recurrent word from arbitrarily long intervals of bounded ratios without any bound elsewhere in the orbit. -/

namespace SigmaGannet
noncomputable section
open Function Finset
open scoped Classical
variable {c x y a b g : ℕ → ℕ} {i j k l m n r s t u v A B C D K L M N p : ℕ}
open SigmaBittern
variable {Y : ℕ → ℕ → ℕ} {T : Finset ℕ} {H : ℕ → ℕ}
open ArithmeticFunction hiding log
open scoped ArithmeticFunction.sigma
open SigmaExtension (Admits Uniform ConnectedAt Bounded Match price sigma_ge sigma_bound ordinary)
open SigmaExtension (topCoeff bottom bias gcd_sum top_gt rad Repeat)
open SigmaOuzel (num den)
variable {d q r' E W U V : ℕ}
open SigmaPlover (body chunks repeats expose)
open SigmaExtension (Orbit Occurs limit_word rootOf)

def Runs (x : ℕ → ℕ) (B : ℕ) :=
  ∀ k : ℕ,∃ s≥ k,∀ i< k,repeats x s i ≤ B

def Copies (x : ℕ → ℕ) (B : ℕ) (c : ℕ → ℕ) :=
  ∀ k : ℕ,∃ s≥ k,∀ i< k,repeats x s i ≤ B ∧ chunks x s i=c i

lemma extract (o : Orbit x) (h : Runs x B) :
    ∃ c, Uniform c ∧ Copies x B c := by
  let P (i : ℕ) (r : Fin (B^2+1)) := rootOf (x i)≤ B ∧ body (x i)=r.val
  have g (k : ℕ) : ∃ w, Occurs P k w := by
    obtain ⟨s,e,f⟩ := h k
    let w (i : ℕ) : Fin (B^2+1) :=
      ⟨min (chunks x s i) (B^2),Nat.lt_succ_of_le (min_le_right ..)⟩
    refine ⟨w,s,e,fun i v => ⟨f i v,?_⟩⟩
    have z := SigmaPlover.positive (Nat.zero_lt_of_lt (o.pos (s+i)))
    have l : chunks x s i ≤ B^2 :=
      (Nat.gcd_le_right _ (pow_pos z 2)).trans (Nat.pow_le_pow_left (f i v) 2)
    exact (min_eq_left l).symm
  obtain ⟨w,u,v⟩ := limit_word g
  refine ⟨fun i => (w i).val,?_,v⟩
  intro i l
  obtain ⟨R,t⟩ := u i l
  refine ⟨R,?_⟩
  intro j
  obtain ⟨m,r,e⟩ := t j
  exact ⟨m,r,fun q h => congrArg Fin.val (e q h)⟩

lemma bounds (o : Orbit x) (h : Copies x B c) :
    Bounded c (B^2) ∧ (∀ i,1< c i) ∧ ∀ i,IsSquare (c i) := by
  have t (i : ℕ) : 1< c i ∧ c i≤ B^2 ∧ IsSquare (c i) := by
    obtain ⟨s,l,z⟩ := h (i+1+B^4)
    obtain ⟨g,e⟩ := z i (by omega)
    have b : s+i≤ x (s+i) := o.increasing.id_le _
    obtain ⟨u,v,r,_⟩ := expose (by omega : B^4 < x (s+i)) g
      (o.ok _) (o.next _) (o.no _)
    rw [←e]
    exact ⟨u,v,r⟩
  exact ⟨fun i => ⟨Nat.zero_lt_of_lt (t i).1,(t i).2.1⟩,fun i => (t i).1,fun i => (t i).2.2⟩

lemma realize_copies (o : Orbit x) (h : Copies x B c) : Admits c := by
  intro k R
  obtain ⟨s,l,z⟩ := h (k+B^4+B^2*R+1)
  refine ⟨fun i => x (s+i),fun i => x (s+i)/c i,?_⟩
  intro i m
  obtain ⟨g,e⟩ := z i (by omega)
  have b : s+i≤ x (s+i) := o.increasing.id_le _
  obtain ⟨u,v,_,p,pr,_,co,f⟩ := expose (by omega : B^4 < x (s+i)) g
    (o.ok _) (o.next _) (o.no _)
  have q : R< p := by
    by_contra! r
    have := Nat.mul_le_mul v r
    omega
  have j : x (s+i)/c i=p := by
    rw [←e]
    change x (s+i) / body (x (s+i))=p
    exact (congrArg (fun n => n / body (x (s+i))) f).trans
      (Nat.mul_div_cancel_left p (Nat.zero_lt_of_lt u))
  dsimp only
  rw [j,←e]
  refine ⟨f,pr,q,co,?_⟩
  rw [←Nat.add_assoc,o.step]
  have := sigma_ge (o.pos (s+i))
  omega

#print axioms Runs
#print axioms Copies
#print axioms extract
#print axioms bounds
#print axioms realize_copies
end
end SigmaGannet

/- No period arising as a limit of a globally bounded tail has integral product of slopes. -/

namespace SigmaGannet
noncomputable section
open Function Finset
open scoped Classical
variable {c x y a b g : ℕ → ℕ} {i j k l m n r s t u v A B C D K L M N p : ℕ}
open SigmaBittern
variable {Y : ℕ → ℕ → ℕ} {T : Finset ℕ} {H : ℕ → ℕ}
open ArithmeticFunction hiding log
open scoped ArithmeticFunction.sigma
open SigmaExtension (Admits Uniform ConnectedAt Bounded Match price sigma_ge sigma_bound ordinary)
open SigmaExtension (topCoeff bottom bias gcd_sum top_gt rad Repeat)
open SigmaOuzel (num den)
variable {d q r' E W U V : ℕ}
open SigmaPlover (body chunks repeats expose)
open SigmaExtension (Orbit Occurs limit_word rootOf)

lemma add_period (u : ∀ j,c (j+d)=c j) (i n : ℕ) :
    bottom c i (d+n)=bottom c i d*bottom c i n ∧
    topCoeff c i (d+n)=topCoeff c i d*topCoeff c i n := by
  induction n with
  | zero => simp [bottom,topCoeff]
  | succ n ih =>
    rw [←Nat.add_assoc,bottom,topCoeff,bottom,topCoeff,
      show i+(d+n)=i+n+d by omega,u,ih.1,ih.2]
    exact ⟨mul_assoc ..,mul_assoc ..⟩

lemma mono (t : n ≤ d) : bottom c i n ∣ bottom c i d := by
  induction d, t using Nat.le_induction with
  | base => exact dvd_refl _
  | succ m _ ih => rw [bottom];exact dvd_mul_of_dvd_left ih _

lemma scaled (u : ∀ j,c (j+d)=c j) (s : 0< d)
    (h : bottom c i d ∣ topCoeff c i d) (n : ℕ) :
    bottom c i n ∣ topCoeff c i n*bottom c i d := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases t : d≤ n
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le t
      obtain ⟨l,r⟩ := add_period u i m
      rw [l,r,mul_assoc]
      exact mul_dvd_mul h (ih m (by omega))
    exact dvd_mul_of_dvd_right (mono (by omega : n ≤ d)) _

theorem debt (o : Orbit x) (h : ∀ i,repeats x s i≤ B) (v : Bounded c K)
    (f : SigmaPuffin.Limit (chunks x s) c) (g : 0< d)
    (u : ∀ j,c (j+d)=c j) (i : ℕ) : 1 < den c i d := by
  by_contra! z
  have h₀ := (v.prod_pos i d).1
  have l : bottom c i d ∣ topCoeff c i d := by
    have a : den c i d=1 :=
      Nat.le_antisymm z (Nat.div_pos (Nat.gcd_le_right _ h₀) (Nat.gcd_pos_of_pos_right _ h₀))
    have r := Nat.mul_div_cancel' (Nat.gcd_dvd_right (topCoeff c i d) (bottom c i d))
    rw [show bottom c i d / (topCoeff c i d).gcd (bottom c i d)=1 from a,mul_one] at r
    exact r ▸ Nat.gcd_dvd_left (topCoeff c i d) (bottom c i d)
  obtain ⟨_,w⟩ := SigmaPuffin.on_limits (SigmaPuffin.any_start o h) (bottom c i d)
  obtain ⟨n,_,r⟩ := w c f i
  apply r.not_ge
  apply Nat.le_of_dvd h₀
  have y := scaled u g l n
  let t := (topCoeff c i n).gcd (bottom c i n)
  obtain ⟨_,_,m⟩ := identities v i n
  apply m.dvd_of_dvd_mul_left
  apply (Nat.mul_dvd_mul_iff_left (show 0< t from Nat.gcd_pos_of_pos_right _ (v.prod_pos i n).1)).mp
  rw [←mul_assoc,show t*den c i n=bottom c i n from Nat.mul_div_cancel' (Nat.gcd_dvd_right ..),
    show t*num c i n=topCoeff c i n from Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)]
  exact y

#print axioms add_period
#print axioms mono
#print axioms scaled
#print axioms debt
end
end SigmaGannet

/- In a uniformly recurrent word a disconnection produces a split with both colors arbitrarily late. -/

namespace SigmaGannet
noncomputable section
open Function Finset
open scoped Classical
variable {c x y a b g : ℕ → ℕ} {i j k l m n r s t u v A B C D K L M N p : ℕ}
open SigmaBittern
variable {Y : ℕ → ℕ → ℕ} {T : Finset ℕ} {H : ℕ → ℕ}
open ArithmeticFunction hiding log
open scoped ArithmeticFunction.sigma
open SigmaExtension (Admits Uniform ConnectedAt Bounded Match price sigma_ge sigma_bound ordinary)
open SigmaExtension (topCoeff bottom bias gcd_sum top_gt rad Repeat)
open SigmaOuzel (num den)
variable {d q r' E W U V : ℕ}
open SigmaPlover (body chunks repeats expose)
open SigmaExtension (Orbit Occurs limit_word rootOf)

lemma after (u : Uniform c) (e : Match c i j n) (K : ℕ) :
    ∃ k≥ K,Match c (k+1) j n ∧ c (k+1+n)=c (i+n) := by
  obtain ⟨_,z⟩ := u i (n+1)
  obtain ⟨d,_,f⟩ := z (K+1)
  rw [show K+1+d=K+d+1 by omega] at f
  exact ⟨K+d,by omega,(f.symm.mono (by omega)).trans e,(f n (by omega)).symm⟩

theorem connected (u : Uniform c) (h : ¬Split c n) : ConnectedAt c n := by
  intro w P r l i m
  let L (x : ℕ) := ∃ j,Match c (j+1) w n ∧ c j=x ∧ P (j+1)
  let R (x : ℕ) := ∃ j,Match c j w n ∧ c (j+n)=x ∧ P j
  have y (j : ℕ) (e : Match c j w n) : R (c (j+n)) ↔ P j := by
    constructor
    · rintro ⟨k,t,b,f⟩
      exact (r _ _ t e b).mp f
    exact fun b => ⟨j,e,rfl,b⟩
  have a (j : ℕ) (_ : 0≤ j) (e : Same c w (j+1) n) :
      L (c j) ↔ R (c (j+1+n)) := by
    have z : Match c (j+1) w n := e.symm
    rw [y _ z]
    constructor
    · rintro ⟨k,t,b,f⟩
      exact (l _ _ t z b).mp f
    exact fun b => ⟨j,z,rfl,b⟩
  have s (i j : ℕ) (v : Match c i w n) (t : Match c j w n) (p : P i) (q : ¬P j) :
      Split c n := by
    refine ⟨w,0,L,R,a,?_⟩
    intro K
    obtain ⟨b,e,b₀,b₁⟩ := after u v K
    obtain ⟨d,f,d₀,d₁⟩ := after u t K
    refine ⟨b,e,d,f,b₀.symm,d₀.symm,?_,?_⟩
    · rw [b₁,y _ v]
      exact p
    rw [d₁,y _ t]
    exact q
  constructor
  · intro p
    by_contra q
    exact h (s i w m (Match.refl _ _ _) p q)
  intro p
  by_contra q
  exact h (s w i (Match.refl _ _ _) m p q)

#print axioms after
#print axioms connected
end
end SigmaGannet

/- Conditions on every uniformly recurrent limit of long bounded intervals in a sigma orbit. -/

namespace SigmaGannet
noncomputable section
open Function Finset
open scoped Classical
variable {c x y a b g : ℕ → ℕ} {i j k l m n r s t u v A B C D K L M N p : ℕ}
open SigmaBittern
variable {Y : ℕ → ℕ → ℕ} {T : Finset ℕ} {H : ℕ → ℕ}
open ArithmeticFunction hiding log
open scoped ArithmeticFunction.sigma
open SigmaExtension (Admits Uniform ConnectedAt Bounded Match price sigma_ge sigma_bound ordinary)
open SigmaExtension (topCoeff bottom bias gcd_sum top_gt rad Repeat)
open SigmaOuzel (num den)
variable {d q r' E W U V : ℕ}
open SigmaPlover (body chunks repeats expose)
open SigmaExtension (Orbit Occurs limit_word rootOf)

def Restriction (x c : ℕ → ℕ) :=
  (∀ m, ∃ n≥ m,Split c n) ∨
  ∃ d : ℕ,0< d ∧ (∀ i,c (i+d)=c i) ∧ (∀ i,Pass c i d) ∧
    ((∃ s B,∀ i,repeats x s i≤ B) → ∀ i,1< den c i d)

lemma limit (h : Copies x B c) (s : ℕ) : SigmaPuffin.Limit (chunks x s) c := by
  intro l A
  obtain ⟨r,b,t⟩ := h (s+A+l)
  refine ⟨r-s,by omega,?_⟩
  intro j v
  have e := (t j (by omega)).2
  simpa only [chunks,←Nat.add_assoc,Nat.add_sub_of_le (show s≤ r by omega)] using e

theorem restrict (o : Orbit x) (h : Copies x B c) (u : Uniform c) : Restriction x c := by
  obtain ⟨v,t,_⟩ := bounds o h
  have a := realize_copies o h
  apply or_iff_not_imp_left.mpr
  intro w
  push Not at w
  obtain ⟨m,s⟩ := w
  obtain ⟨d,r,z⟩ := periodic a v t u (m:=m) (fun n l => connected u (s n l))
  refine ⟨d,r,z,check a v t r z,?_⟩
  rintro ⟨j,K,b⟩
  exact debt o b v (limit h j) r z

theorem long (o : Orbit x) (h : Runs x B) : ∃ c,
    Copies x B c ∧ Uniform c ∧ Admits c ∧ (∀ i,1< c i ∧ c i≤ B^2 ∧ IsSquare (c i)) ∧
    Restriction x c := by
  obtain ⟨c,u,w⟩ := extract o h
  obtain ⟨v,t,q⟩ := bounds o w
  exact ⟨c,w,u,realize_copies o w,fun i => ⟨t i,(v i).2,q i⟩,restrict o w u⟩

theorem direct (n : ℕ) (hn : 1 < n)
    (ok : ∀ i a b : ℕ,(fun m : ℕ => σ 1 m-1)^[i] n=a*b → a.Coprime b →
      a%12 ∈ ({0,1,4,9} : Finset ℕ)) :
    let x := fun i : ℕ => (fun m : ℕ => σ 1 m-1)^[i] n
    (∃ i,Squarefree (x i)) ∨ ∀ B,Runs x B → ∃ c,
      Copies x B c ∧ Uniform c ∧ Admits c ∧ (∀ i,1< c i ∧ c i≤ B^2 ∧ IsSquare (c i)) ∧
      Restriction x c := by
  intro x
  by_cases done : ∃ i,Squarefree (x i)
  · exact Or.inl done
  have step (i : ℕ) : x (i+1)=σ 1 (x i)-1 := Function.iterate_succ_apply' ..
  have gt (i : ℕ) : 1 < x i := by
    induction i with
    | zero => exact hn
    | succ i ih => rw [step];have := sigma_ge ih;omega
  have o : Orbit x := ⟨gt,fun i pr => done ⟨i,pr.squarefree⟩,ok,step⟩
  exact Or.inr fun _ => long o

#print axioms Restriction
#print axioms limit
#print axioms restrict
#print axioms long
#print axioms direct
end
end SigmaGannet
