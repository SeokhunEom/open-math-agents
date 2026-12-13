import SigmaVojtaOrbit

/-! A recurrent word lifts through any finite system whose labelled transitions can be read backwards uniquely. -/

namespace SigmaRecurrent
open Finset
noncomputable section

open scoped Classical

variable {A S : Type}

def Match (w : ℕ → A) (a b l : ℕ) := ∀ j < l, w (a+j)=w (b+j)

def Returns (w : ℕ → A) (a : ℕ) := ∀ l : ℕ, ∃ b > a, Match w a b l

variable {w : ℕ → A} {a b l : ℕ}

lemma Match.mono {k : ℕ} (h : Match w a b l) (hk : k ≤ l) : Match w a b k :=
  fun j hj => h j (hj.trans_le hk)

lemma Match.drop {d : ℕ} (h : Match w a b (d+l)) : Match w (a+d) (b+d) l := by
  intro j hj
  rw [add_assoc,add_assoc]
  exact h _ (by omega)

lemma Returns.tail (h : Returns w a) (d : ℕ) : Returns w (a+d) := by
  intro l
  obtain ⟨b,hb,e⟩ := h (d+l)
  exact ⟨b+d,by omega,e.drop⟩

lemma Returns.far (h : Returns w a) (l T : ℕ) : ∃ b > T, Match w a b l := by
  induction T with
  | zero =>
    obtain ⟨b,hb,e⟩ := h l
    exact ⟨b,by omega,e⟩
  | succ T ih =>
    obtain ⟨b,hb,e⟩ := ih
    obtain ⟨d,hd,v⟩ := h (b-a+l)
    refine ⟨d+(b-a),by omega,?_⟩
    have t := v.drop (d:=b-a) (l:=l)
    by_cases hba : a≤ b
    · rw [Nat.add_sub_of_le hba] at t
      exact fun j hj => (e j hj).trans (t j hj)
    exact fun j hj => by
      rw [show d+(b-a)=d by omega]
      exact v _ (by omega)

def Back (w : ℕ → A) (s : ℕ → S) (a : ℕ) :=
  ∀ i j : ℕ, a ≤ i → a ≤ j → w i=w j → s (i+1)=s (j+1) → s i=s j

lemma pull {s : ℕ → S} (h : Back w s a) {i j : ℕ} (hi : a≤ i) (hj : a≤ j)
    (m : Match w i j l) (hs : s (i+l)=s (j+l)) : s i=s j := by
  induction l with
  | zero => exact hs
  | succ n ih =>
    apply ih (m.mono (Nat.le_succ _))
    exact h _ _ (by omega) (by omega) (m n (Nat.lt_succ_self n)) hs

variable [Fintype S]

def states (w : ℕ → A) (s : ℕ → S) (a k : ℕ) : Finset S :=
  univ.filter (fun x => ∃ b ≥ a, Match w a b k ∧ s b=x)

lemma mem_states {s : ℕ → S} {x : S} :
    x ∈ states w s a l ↔ ∃ b ≥ a, Match w a b l ∧ s b=x := by simp [states]

theorem lift_return {s : ℕ → S} (h : Returns w a) (g : Back w s a) (L : ℕ) :
    ∃ b > a, Match w a b L ∧ s b=s a := by
  let f (k : ℕ) := (states w s a (L+k)).card
  have ex : ∃ n, ∃ j, f j=n := ⟨_,0,rfl⟩
  obtain ⟨j,hj⟩ := Nat.find_spec ex
  have hk (m : ℕ) : f j ≤ f m := hj.le.trans (Nat.find_min' ex ⟨m,rfl⟩)
  let l := L+j
  obtain ⟨b,hb,u⟩ := h l
  let d := b-a
  have dp : 0<d := by unfold d;omega
  have e : a+d=b := Nat.add_sub_of_le hb.le
  let U := states w s a l
  let V := states w s a (d+l)
  have le : U.card ≤ V.card := by
    have t := hk (d+j)
    simpa only [U,V,f,l,show L+(d+j)=d+(L+j) by omega] using t
  have rep (x : S) (hx : x ∈ V) : ∃ n ≥ a, Match w a n (d+l) ∧ s n=x :=
    mem_states.mp hx
  choose n hn hm hs using rep
  let r (x : V) := s (n x x.property + d)
  have mr (x : V) : Match w a (n x x.property+d) l := by
    have t := (hm x x.property).drop (d:=d) (l:=l)
    rw [e] at t
    exact fun k hk => (u k hk).trans (t k hk)
  have sub : univ.image r ⊆ U := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    exact mem_states.mpr ⟨_,(hn _ x.property).trans (Nat.le_add_right ..),mr x,rfl⟩
  have inj : Function.Injective r := by
    intro x y eq
    have em : Match w (n x x.property) (n y y.property) d :=
      fun k hk => ((hm _ x.property) k (by omega)).symm.trans ((hm _ y.property) k (by omega))
    apply Subtype.ext
    exact (hs _ x.property).symm.trans ((pull g (hn _ x.property) (hn _ y.property) em eq).trans
      (hs _ y.property))
  have full : univ.image r = U := eq_of_subset_of_card_le sub (by
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe]
    exact le)
  have init : s a ∈ U := mem_states.mpr ⟨a,le_rfl,fun _ _ => rfl,rfl⟩
  rw [←full] at init
  obtain ⟨x,_,hx⟩ := mem_image.mp init
  exact ⟨_,(hn _ x.property).trans_lt (Nat.lt_add_of_pos_right dp),
    (mr x).mono (Nat.le_add_right ..),hx⟩

end
end SigmaRecurrent

/-! Each distinguished prime in a recurrent simple tail must divide a later cofactor sum. -/

namespace SigmaRecurrent
open Finset
noncomputable section

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

variable {x c p : ℕ → ℕ} {a i r : ℕ}

structure Tail (x c p : ℕ → ℕ) (a : ℕ) : Prop where
  inc : StrictMono x
  edge : ∀ i, a≤ i → x (i+1)+1=σ 1 (x i)
  fact : ∀ i, a≤ i → x i=c i*p i
  prime : ∀ i, a≤ i → (p i).Prime
  cop : ∀ i, a≤ i → (p i).Coprime (c i)
  pos : ∀ i, a≤ i → 0<c i

lemma Tail.affine (h : Tail x c p a) (hi : a≤ i) :
    σ 1 (c i) * (x i+c i) = c i*(x (i+1)+1) := by
  have e : σ 1 (p i)=p i+1 := by
    simpa [sum_range_succ,add_comm] using sigma_one_apply_prime_pow (i:=1) (h.prime i hi)
  rw [h.edge i hi,h.fact i hi,isMultiplicative_sigma.map_mul_of_coprime
    (h.cop i hi).symm,e]
  ring

def state (x : ℕ → ℕ) (r : ℕ) (hr : 0<r) (i : ℕ) : Fin r :=
  ⟨x i%r,Nat.mod_lt _ hr⟩

lemma Tail.back (h : Tail x c p a) (hr : 0<r)
    (hc : ∀ i, a≤ i → r.Coprime (σ 1 (c i))) : Back c (state x r hr) a := by
  intro i j hi hj e eq
  have q : x (i+1) ≡ x (j+1) [MOD r] := congrArg Fin.val eq
  apply Fin.ext
  change x i ≡ x j [MOD r]
  apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl (n:=r) (c i))
  apply Nat.ModEq.cancel_left_of_coprime (hc i hi)
  rw [h.affine hi,e,h.affine hj]
  exact (q.add_right 1).mul_left _

theorem Tail.divisor (h : Tail x c p a) (ret : Returns c a) (hi : a≤ i) :
    ∃ j ≥ i, p i ∣ σ 1 (c j) := by
  by_contra! hn
  have pr := h.prime i hi
  have w : Tail x c p i := ⟨h.inc,fun _ t => h.edge _ (hi.trans t),fun _ t => h.fact _ (hi.trans t),
    fun _ t => h.prime _ (hi.trans t),fun _ t => h.cop _ (hi.trans t),fun _ t => h.pos _ (hi.trans t)⟩
  have v : Returns c i := by simpa only [Nat.add_sub_of_le hi] using ret.tail (i-a)
  obtain ⟨j,ij,mt,eq⟩ := lift_return v
    (w.back pr.pos (fun k hk => pr.coprime_iff_not_dvd.mpr (hn k hk))) 1
  have e : c i=c j := mt 0 one_pos
  have q : x j ≡ x i [MOD p i] := congrArg Fin.val eq
  have dv : p i ∣ x j := Nat.modEq_zero_iff_dvd.mp (q.trans (Nat.modEq_zero_iff_dvd.mpr
    (by rw [h.fact i hi];exact dvd_mul_left ..)))
  have hj := hi.trans ij.le
  rw [h.fact j hj,←e] at dv
  have t := (Nat.prime_dvd_prime_iff_eq pr (h.prime j hj)).mp ((h.cop i hi).dvd_of_dvd_mul_left dv)
  have u := h.inc ij
  rw [h.fact i hi,h.fact j hj,e,t] at u
  exact u.false

theorem Tail.unbounded (h : Tail x c p a) (ret : Returns c a) (B : ℕ) :
    ∃ j ≥ a, B < c j := by
  by_contra! hb
  let M := ∑ n ∈ range (B+1), σ 1 n
  let i := a+B*M+1
  have hi : a≤ i := by unfold i; omega
  obtain ⟨j,hj,dv⟩ := h.divisor ret hi
  have hj' := hi.trans hj
  have sm : σ 1 (c j) ≤ M := single_le_sum (f:=fun n => σ 1 n)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le (hb j hj')))
  have le := (Nat.le_of_dvd (sigma_pos 1 _ (h.pos j hj').ne') dv).trans sm
  have ub := Nat.mul_le_mul (hb i hi) le
  rw [←h.fact i hi] at ub
  have low : i ≤ x i := h.inc.id_le i
  unfold i at *
  omega

#print axioms Tail.divisor
#print axioms Tail.unbounded

end
end SigmaRecurrent

/-! A block with three powerful terms cannot keep returning with the same cofactors. -/

namespace SigmaUltralog
noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma Classical
open SigmaRecurrent SigmaVojta.Sparse SigmaVojta.Orbit

variable {x c p e : ℕ → ℕ} {a b i j k l : ℕ}

lemma triple_bound (s : Chain x) (h : a ≤ i) (ij : i< j) (jk : j< k) (kb : k< b)
    (u : Powerful (x i)) (v : Powerful (x j)) (w : Powerful (x k)) {R : ℕ} (rp : 0< R) (ra : R≤ a) :
    R^3 ≤ ∏ r ∈ hits x a b, min (x r) R := by
  let F : Finset ℕ := {i,j,k}
  have hf : F ⊆ hits x a b := by
    have aux (r : ℕ) (lo : a≤ r) (hi : r< b) (pr : Powerful (x r)) : r ∈ hits x a b :=
      mem_filter.mpr ⟨mem_Ico.mpr ⟨lo,hi⟩,pr⟩
    intro r hr
    simp only [F,mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl|rfl
    · exact aux _ h (by omega) u
    · exact aux _ (by omega) (by omega) v
    exact aux _ (by omega) kb w
  have eq (r : ℕ) (hr : r ∈ hits x a b) : min (x r) R = R :=
    min_eq_right ((ra.trans (mem_Ico.mp (mem_filter.mp hr).1).1).trans
      (show r≤ x r from s.inc.id_le r))
  have card : F.card = 3 := by simp [F,ij.ne,jk.ne,(ij.trans jk).ne]
  calc
    _ = ∏ _r ∈ F,R := by rw [prod_const,card]
    _ ≤ ∏ _r ∈ hits x a b,R := prod_le_prod_of_subset_of_one_le hf (fun _ _ _ => rp)
    _ = _ := prod_congr rfl (fun r hr => (eq r hr).symm)

theorem repeated_three (s : Chain x) (rows : ∀ i, Row (x i) (c i) (p i) (e i))
    (ij : i< j) (jk : j< k) (kl : k< l)
    (many : ∀ T : ℕ, ∃ b > T, Match c a b l ∧ Powerful (x (b+i)) ∧
      Powerful (x (b+j)) ∧ Powerful (x (b+k))) : False := by
  obtain ⟨C,_,bd⟩ := products
  let D := (∏ r ∈ range l, c (a+r))^C
  let R := D+1
  have rp : 0< R := Nat.succ_pos _
  obtain ⟨b,hb,eq,u,v,w⟩ := many R
  have e' : (∏ r ∈ Ico b (b+l), c r)^C = D := by
    rw [prod_Ico_eq_prod_range,Nat.add_sub_cancel_left]
    exact congrArg (fun q : ℕ => q ^ C)
      (prod_congr rfl fun r hr => (eq r (mem_range.mp hr)).symm)
  have t := triple_bound s (a:=b) (b:=b+l) (Nat.le_add_right b i)
    (Nat.add_lt_add_left ij b) (Nat.add_lt_add_left jk b) (Nat.add_lt_add_left kl b) u v w rp hb.le
  have upper := bd x s b (b+l) R rp c p e (fun r _ => rows r)
  rw [e'] at upper
  rw [show R^3=R^2*R from pow_succ _ 2] at t
  exact (Nat.le_of_mul_le_mul_left (t.trans upper) (pow_pos rp _)).not_gt (Nat.lt_succ_self _)

theorem no_marker {A : Type} {v : ℕ → A} (s : Chain x)
    (rows : ∀ i, Row (x i) (c i) (p i) (e i))
    (r : Returns v a)
    (proj : ∀ i j, a≤ i → a≤ j → v i=v j → c i=c j)
    (flag : ∀ b, a≤ b → v a=v b → Powerful (x b)) : False := by
  obtain ⟨b,hb,w⟩ := r.far 1 a
  obtain ⟨d,hd,w'⟩ := r.far 1 b
  apply repeated_three s rows (a:=a) (i:=0) (j:=b-a) (k:=d-a) (l:=d-a+1)
    (by omega) (by omega) (by omega)
  intro T
  obtain ⟨m,hm,q⟩ := r.far (d-a+1) (max T a)
  have t : Match c a m (d-a+1) := fun i hi => proj _ _ (by omega) (by omega) (q _ hi)
  refine ⟨m,by omega,t,flag _ (by omega) (q 0 (by omega)),flag _ (by omega) ?_,
    flag _ (by omega) ?_⟩
  · have e := q (b-a) (by omega)
    rw [Nat.add_sub_of_le hb.le] at e
    exact (w 0 one_pos).trans e
  have e := q (d-a) (by omega)
  rw [Nat.add_sub_of_le (by omega : a≤ d)] at e
  exact (w' 0 one_pos).trans e

#print axioms repeated_three
#print axioms no_marker
end
end SigmaUltralog

/-! A recurrent tail of cofactor and multiplicity labels is necessarily simple and has unbounded cofactors. -/

namespace SigmaUltralog
noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma Classical
open SigmaRecurrent SigmaVojta.Sparse SigmaVojta.Orbit

variable {x c p e : ℕ → ℕ} {a b i j k l : ℕ}

def labels (c e : ℕ → ℕ) (i : ℕ) := (c i, decide (2 ≤ e i))

lemma label_tail (s : Chain x) (rows : ∀ i, Row (x i) (c i) (p i) (e i))
    (r : Returns (labels c e) a) :
    Returns c a ∧ (∀ i ≥ a, e i=1) ∧ Tail x c p a := by
  have ret : Returns c a := by
    intro l
    obtain ⟨m,hm,q⟩ := r l
    exact ⟨m,hm,fun t ht => congrArg Prod.fst (q t ht)⟩
  have low (i : ℕ) (hi : a≤ i) : e i=1 := by
    have rr : Returns (labels c e) i := by simpa only [Nat.add_sub_of_le hi] using r.tail (i-a)
    have ep := (rows i).2.2.2
    by_contra ne
    have large : 2≤ e i := by omega
    apply no_marker s rows rr (fun _ _ _ _ h => congrArg Prod.fst h)
    intro b _ he
    apply (rows b).powerful.mpr
    have q := congrArg Prod.snd he
    simpa only [labels,decide_eq_true large,true_eq_decide_iff] using q
  refine ⟨ret,low,s.inc,fun i _ => s.edge i,?_,fun i _ => (rows i).1.2.1,
    fun i _ => (rows i).1.2.2.1.symm,fun i _ => Nat.zero_lt_of_lt (rows i).1.1⟩
  intro i hi
  rw [(rows i).1.2.2.2,low i hi,pow_one]

theorem labels_force (s : Chain x) (rows : ∀ i, Row (x i) (c i) (p i) (e i))
    (r : Returns (labels c e) a) :
    (∀ i ≥ a, e i=1 ∧ ∃ j ≥ i, p i ∣ σ 1 (c j)) ∧ (∀ B : ℕ, ∃ j ≥ a, B< c j) := by
  obtain ⟨ret,h,t⟩ := label_tail s rows r
  exact ⟨fun i hi => ⟨h i hi,t.divisor ret hi⟩,t.unbounded ret⟩

theorem unrepeated (s : Chain x) (rows : ∀ i, Row (x i) (c i) (p i) (e i))
    (B : ℕ) (bound : ∀ i ≥ a, c i ≤ B) :
    ∃ l : ℕ, ∀ b > a, ∃ j < l, c (a+j) ≠ c (b+j) ∨
      (2 ≤ e (a+j) ∧ e (b+j) = 1) ∨ (e (a+j)=1 ∧ 2≤ e (b+j)) := by
  by_contra! h
  have r : Returns (labels c e) a := by
    intro l
    obtain ⟨b,hb,w⟩ := h l
    refine ⟨b,hb,?_⟩
    intro j hj
    have u := w j hj
    have g := (rows (a+j)).2.2.2
    have t := (rows (b+j)).2.2.2
    simp only [labels,Prod.mk.injEq,decide_eq_decide]
    exact ⟨u.1,by omega⟩
  obtain ⟨b,hb,hc⟩ := (labels_force s rows r).2 B
  exact hc.not_ge (bound b hb)

#print axioms labels_force
#print axioms unrepeated
end
end SigmaUltralog

/-! Every recurrent word of plain cofactors has arbitrarily late copies with all exponents one. -/

namespace SigmaUltralog
noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma Classical
open SigmaRecurrent SigmaVojta.Sparse SigmaVojta.Orbit

variable {x c p e : ℕ → ℕ} {a b i j k l : ℕ}

theorem at_most_two (s : Chain x) (rows : ∀ i, Row (x i) (c i) (p i) (e i))
    (a l : ℕ) : ∃ T : ℕ, ∀ b > T, Match c a b l → ∀ i j k : ℕ, i< j → j< k → k< l →
    Powerful (x (b+i)) → Powerful (x (b+j)) → Powerful (x (b+k)) → False := by
  obtain ⟨C,_,bd⟩ := products
  let D := (∏ r ∈ range l, c (a+r))^C
  let R := D+1
  have rp : 0< R := Nat.succ_pos _
  refine ⟨R,?_⟩
  intro b hb eq i j k ij jk kl u v w
  have e' : (∏ r ∈ Ico b (b+l), c r)^C = D := by
    rw [prod_Ico_eq_prod_range,Nat.add_sub_cancel_left]
    exact congrArg (fun q : ℕ => q ^ C)
      (prod_congr rfl fun r hr => (eq r (mem_range.mp hr)).symm)
  have t := triple_bound s (a:=b) (b:=b+l) (Nat.le_add_right b i)
    (Nat.add_lt_add_left ij b) (Nat.add_lt_add_left jk b) (Nat.add_lt_add_left kl b) u v w rp hb.le
  have upper := bd x s b (b+l) R rp c p e (fun r _ => rows r)
  rw [e'] at upper
  rw [show R^3=R^2*R from pow_succ _ 2] at t
  exact (Nat.le_of_mul_le_mul_left (t.trans upper) (pow_pos rp _)).not_gt (Nat.lt_succ_self _)


theorem simple_copy (s : Chain x) (rows : ∀ i, Row (x i) (c i) (p i) (e i))
    (r : Returns c a) (l T : ℕ) : ∃ b > T, Match c a b l ∧ ∀ j< l, e (b+j)=1 := by
  obtain ⟨d,hd,w⟩ := r.far l (a+l)
  obtain ⟨f,hf,v⟩ := r.far l (d+l)
  let L := f-a+l
  obtain ⟨R,bnd⟩ := at_most_two s rows a L
  obtain ⟨b,hb,h⟩ := r.far L (max R T)
  by_contra! bad
  have hit (i : ℕ) (lo : a≤ i) (hi : i≤ f) (q : Match c a i l) :
      ∃ u< l, Powerful (x (b+(i-a+u))) := by
    have t : Match c a (b+(i-a)) l := by
      intro j hj
      rw [Nat.add_assoc]
      exact (q _ hj).trans (by
        have ww := h (i-a+j) (by unfold L; omega)
        rw [← Nat.add_assoc, Nat.add_sub_of_le lo] at ww
        exact ww)
    obtain ⟨u,hu,g⟩ := bad (b+(i-a)) (by omega) t
    rw [Nat.add_assoc] at g
    have ep := (rows (b+(i-a+u))).2.2.2
    exact ⟨u,hu,(rows _).powerful.mpr (by omega)⟩
  obtain ⟨i,hi,u⟩ := hit a le_rfl (by omega) (fun _ _ => rfl)
  obtain ⟨j,hj,z⟩ := hit d (by omega) (by omega) w
  obtain ⟨k,hk,y⟩ := hit f (by omega) le_rfl v
  exact bnd b (by omega) h (a-a+i) (d-a+j) (f-a+k) (by omega) (by omega)
    (by unfold L; omega) u z y

#print axioms at_most_two
#print axioms simple_copy
end
end SigmaUltralog

/-! Parity and the prime residue on a recurrent unmarked tail. -/

namespace SigmaUltralog
noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma Classical
open SigmaRecurrent SigmaVojta.Sparse SigmaVojta.Orbit

variable {x c p e : ℕ → ℕ} {a b i j k l : ℕ}

lemma r_prime (s : Chain x) (h : Row (x i) (c i) (p i) (e i)) (he : Odd (e i)) :
    p i % 12 = 1 := by
  obtain ⟨_,pr,co,v⟩ := h.1
  apply prime_residue (Nat.ne_of_gt (Nat.zero_lt_of_lt (s.gt i))) (s.allowed i) pr
  rw [v,Nat.factorization_mul_apply_of_coprime (co.pow_right (e i)),
    Nat.factorization_eq_zero_of_not_dvd (pr.coprime_iff_not_dvd.mp co.symm),
    Nat.factorization_pow_self pr,zero_add]
  exact he

lemma r_edge (s : Chain x) (h : Row (x i) (c i) (p i) (e i)) :
    x (i+1)+1=σ 1 (c i)*σ 1 (p i ^ e i) := by
  rw [s.edge,h.1.2.2.2,isMultiplicative_sigma.map_mul_of_coprime
    (h.1.2.2.1.pow_right (e i))]

lemma r_low (s : Chain x) (h : Row (x i) (c i) (p i) (e i)) (he : e i=1) :
    x (i+1)+1=σ 1 (c i)*(p i+1) := by
  rw [r_edge s h,he,sigma_one_apply_prime_pow h.1.2.1]
  simp [sum_range_succ,add_comm]

lemma r_odd_after (s : Chain x) (rows : ∀ i, Row (x i) (c i) (p i) (e i))
    (he : e i=1) : Odd (c (i+1)) := by
  have q := r_low s (rows i) he
  have v := ((rows i).2.2.1.add_one).mul_left (σ 1 (c i))
  rw [← q, (rows (i+1)).1.2.2.2] at v
  exact (Nat.odd_mul.mp (Nat.not_even_iff_odd.mp (Nat.even_add_one.mp v))).1

theorem c_odd (s : Chain x) (rows : ∀ i, Row (x i) (c i) (p i) (e i))
    (r : Returns c a) (hi : a≤ i) : Odd (c i) := by
  obtain ⟨b,hb,q⟩ := r.far (i-a+1) a
  obtain ⟨d,_,v,h⟩ := simple_copy s rows r (b-a+(i-a)+1) 0
  have iq := q (i-a) (by omega)
  rw [Nat.add_sub_of_le hi] at iq
  have iv := v (b-a+(i-a)) (by omega)
  rw [← Nat.add_assoc,Nat.add_sub_of_le hb.le] at iv
  rw [iq,iv,show d+(b-a+(i-a))=d+(b-a+(i-a)-1)+1 by omega]
  exact r_odd_after s rows (h _ (by omega))

theorem e_odd (s : Chain x) (rows : ∀ i, Row (x i) (c i) (p i) (e i))
    (r : Returns c a) (hi : a≤ i) : Odd (e i) := by
  have xo : Odd (x (i+1)) := by
    rw [(rows (i+1)).1.2.2.2]
    exact (c_odd s rows r (by omega : a≤ i+1)).mul ((rows (i+1)).2.2.1.pow)
  by_contra h
  obtain ⟨d,hd⟩ := Nat.not_odd_iff_even.mp h
  obtain ⟨u,hu⟩ := (rows i).2.1
  have val : x i=(u*p i^d)^2 := by
    rw [(rows i).1.2.2.2,hu,hd,pow_add,pow_two]
    ring
  have wp := Nat.zero_lt_of_lt (s.gt i)
  rw [val] at wp
  have z := even_step_square (Nat.pos_of_ne_zero (fun h' : u*p i^d=0 => by simp [h'] at wp))
  rw [← val,← s.edge, Nat.add_sub_cancel] at z
  exact Nat.not_odd_iff_even.mpr z xo

#print axioms c_odd
#print axioms e_odd
end
end SigmaUltralog

/-! Unmarked recurrence forces all exponents to be one modulo twelve. -/

namespace SigmaUltralog
noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma Classical
open SigmaRecurrent SigmaVojta.Sparse SigmaVojta.Orbit

variable {x c p e : ℕ → ℕ} {a b i j k l : ℕ}

lemma r_residue (s : Chain x) (rows : ∀ i, Row (x i) (c i) (p i) (e i))
    (r : Returns c a) (hi : a≤ i) :
    c (i+1)+1 ≡ σ 1 (c i)*(e i+1) [MOD 12] := by
  have h (k : ℕ) (hk : a≤ k) : (p k : ZMod 12) = 1 := by
    rw [← ZMod.natCast_mod (p k) 12,r_prime s (rows k) (e_odd s rows r hk)]
    rfl
  apply (ZMod.natCast_eq_natCast_iff _ _ 12).mp
  have q := congrArg (Nat.cast : ℕ → ZMod 12) (r_edge s (rows i))
  rw [(rows (i+1)).1.2.2.2,sigma_one_apply_prime_pow (rows i).1.2.1] at q
  simpa [Nat.cast_sum,h _ hi,h _ (by omega : a≤ i+1)] using q

lemma r_law (s : Chain x) (rows : ∀ i, Row (x i) (c i) (p i) (e i))
    (r : Returns c a) (hi : a≤ i) :
    c (i+1)+1 ≡ σ 1 (c i)*2 [MOD 12] := by
  obtain ⟨b,hb,q,t⟩ := simple_copy s rows r (i-a+2) a
  have z := r_residue s rows r (by omega : a≤ b+(i-a))
  have u := q (i-a) (by omega)
  have v := q (i-a+1) (by omega)
  rw [Nat.add_sub_of_le hi] at u
  rw [← Nat.add_assoc,Nat.add_sub_of_le hi,← Nat.add_assoc] at v
  rw [t _ (by omega),← u,← v] at z
  exact z

theorem r_mod (s : Chain x) (rows : ∀ i, Row (x i) (c i) (p i) (e i))
    (r : Returns c a) (hi : a≤ i) : e i % 12 = 1 := by
  have val := s.allowed (i+1) (c (i+1)) _ (rows (i+1)).1.2.2.2
    ((rows (i+1)).1.2.2.1.pow_right _)
  simp only [mem_insert,mem_singleton] at val
  have l := r_law s rows r hi
  have hm : (c (i+1)+1)%12=(σ 1 (c i)*2)%12 := l
  have h2 : Nat.Coprime 2 (σ 1 (c i)) := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))
  have h3 : Nat.Coprime 3 (σ 1 (c i)) := Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)
  have u : Nat.Coprime 12 (σ 1 (c i)) :=
    Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr ⟨h2,h2⟩,h3⟩
  have q : e i+1 ≡ 1+1 [MOD 12] := Nat.ModEq.cancel_left_of_coprime u
    ((r_residue s rows r hi).symm.trans l)
  exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl (n:=12) 1) q

#print axioms r_residue
#print axioms r_law
#print axioms r_mod
end
end SigmaUltralog

/-! Recover every finite state window, including nondeterministic forward edges. -/

namespace SigmaRecurrent
open Finset
noncomputable section

open scoped Classical

variable {A S : Type} [Fintype S] {w : ℕ → A} {s : ℕ → S} {a : ℕ}

def window (s : ℕ → S) (l : ℕ) (i : ℕ) : Fin l → S := fun j => s (i+j.val)

omit [Fintype S] in
lemma Back.window_lift (h : Back w s a) (l : ℕ) : Back w (window s l) a := by
  intro i j hi hj eq v
  funext k
  change s (i+k.val)=s (j+k.val)
  cases k with
  | mk n hn =>
    cases n with
    | zero => exact h i j hi hj eq (congrFun v ⟨0,hn⟩)
    | succ n =>
      have t : s (i+1+n)=s (j+1+n) := congrFun v ⟨n,by omega⟩
      change s (i+(n+1))=s (j+(n+1))
      simpa only [show i+1+n=i+(n+1) by omega,show j+1+n=j+(n+1) by omega] using t

theorem Returns.with_states (r : Returns w a) (h : Back w s a) :
    Returns (fun i => (w i,s i)) a := by
  intro l
  obtain ⟨b,hb,m,v⟩ := lift_return r (h.window_lift l) l
  exact ⟨b,hb,fun j hj => Prod.ext (m _ hj) (congrFun v ⟨j,hj⟩).symm⟩

#print axioms Returns.with_states

end
end SigmaRecurrent

/-! For each distinguished prime, backward uniqueness of residues must fail on a recurrent cofactor word. -/

namespace SigmaUltralog
noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma Classical
open SigmaRecurrent SigmaVojta.Sparse SigmaVojta.Orbit

variable {x c p e : ℕ → ℕ} {a b i j k l : ℕ}

theorem impossible_return (s : Chain x) (rows : ∀ i, Row (x i) (c i) (p i) (e i))
    (pr : 0< p a) (ret : Returns (fun i => (c i,state x (p a) pr i)) a) : False := by
  let w := fun i => (c i,state x (p a) pr i)
  obtain ⟨b,hb,m⟩ := ret 1
  have rt : Returns w b := by simpa only [Nat.add_sub_of_le hb.le] using ret.tail (b-a)
  apply no_marker s rows rt (fun _ _ _ _ h => congrArg Prod.fst h)
  intro i hi eq
  have q : w a=w i := (m 0 one_pos).trans eq
  have v : c a=c i := congrArg Prod.fst q
  have z : x i ≡ x a [MOD p a] := congrArg Fin.val (congrArg Prod.snd q.symm)
  have dv : p a ∣ x i := Nat.modEq_zero_iff_dvd.mp (z.trans
    (Nat.modEq_zero_iff_dvd.mpr (by
      rw [(rows a).1.2.2.2]
      exact dvd_mul_of_dvd_right (dvd_pow_self _ (rows a).2.2.2.ne') _)))
  apply (rows i).powerful.mpr
  by_contra! bad
  have ep := (rows i).2.2.2
  have u : x i=c a*p i := by rw [(rows i).1.2.2.2,v,show e i=1 by omega,pow_one]
  rw [u] at dv
  have t := (Nat.prime_dvd_prime_iff_eq (rows a).1.2.1 (rows i).1.2.1).mp
    ((rows a).1.2.2.1.symm.dvd_of_dvd_mul_left dv)
  have h := s.inc (hb.trans_le hi)
  rw [(rows a).1.2.2.2,u,← t] at h
  exact h.not_ge (Nat.mul_le_mul_left _ (Nat.le_self_pow (rows a).2.2.2.ne' _))

theorem collision (s : Chain x) (rows : ∀ i, Row (x i) (c i) (p i) (e i))
    (r : Returns c a) (hi : a≤ i) :
    ∃ j k : ℕ, i≤ j ∧ i≤ k ∧ c j=c k ∧ x (j+1) ≡ x (k+1) [MOD p i] ∧
      ¬ x j ≡ x k [MOD p i] := by
  by_contra! h
  have pr := (rows i).1.2.1.pos
  have rt : Returns c i := by simpa only [Nat.add_sub_of_le hi] using r.tail (i-a)
  apply impossible_return s rows pr
  apply rt.with_states
  intro j k hj hk eq z
  apply Fin.ext
  exact h j k hj hk eq (congrArg Fin.val z)

#print axioms impossible_return
#print axioms collision
end
end SigmaUltralog

/-! A recurrent cofactor word must detect every distinguished prime in a divisor sum or a nonzero correction. -/

namespace SigmaUltralog
noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma Classical
open SigmaRecurrent SigmaVojta.Sparse SigmaVojta.Orbit

variable {x c p e : ℕ → ℕ} {a b i j k l : ℕ}

def clean (p e q : ℕ) : Prop := σ 1 (p ^ e) ≡ p ^ e+1 [MOD q]

lemma affine (s : Chain x) (h : Row (x i) (c i) (p i) (e i))
    {q : ℕ} (g : clean (p i) (e i) q) :
    c i * (x (i+1)+1) ≡ σ 1 (c i) * (x i+c i) [MOD q] := by
  rw [r_edge s h,h.1.2.2.2]
  refine ((Nat.ModEq.mul_left (σ 1 (c i)) g).mul_left (c i)).trans ?_
  apply congrArg (fun v : ℕ => v % q)
  ring

lemma small_clean {p e q : ℕ} (pr : p.Prime) (h : e=1) : clean p e q := by
  apply congrArg (fun v : ℕ => v % q)
  rw [h,sigma_one_apply_prime_pow pr]
  simp [sum_range_succ,add_comm]

lemma own_clean {p e : ℕ} (pr : p.Prime) (h : 0< e) : clean p e p := by
  apply (ZMod.natCast_eq_natCast_iff _ _ p).mp
  rw [sigma_one_apply_prime_pow pr,Nat.cast_sum,Finset.sum_range_succ']
  simp [h.ne',pow_succ]

theorem defect (s : Chain x) (rows : ∀ i, Row (x i) (c i) (p i) (e i))
    (r : Returns c a) (hi : a≤ i) :
    (∃ j≥ i, p i ∣ σ 1 (c j)) ∨
    (∃ j≥ i, 13≤ e j ∧ p i≠p j ∧ ¬ clean (p j) (e j) (p i)) := by
  obtain ⟨j,k,hj,hk,eq,z,v⟩ := collision s rows r hi
  by_cases d : p i ∣ σ 1 (c j)
  · exact Or.inl ⟨j,hj,d⟩
  have aux (l : ℕ) (hl : i≤ l) (b : ¬ clean (p l) (e l) (p i)) :
      ∃ j≥ i, 13≤ e j ∧ p i≠p j ∧ ¬ clean (p j) (e j) (p i) := by
    have lo : e l≠1 := fun q => b (small_clean (rows l).1.2.1 q)
    have t := r_mod s rows r (hi.trans hl)
    refine ⟨l,hl,by omega,?_,b⟩
    intro u
    rw [u] at b
    exact b (own_clean (rows l).1.2.1 (rows l).2.2.2)
  right
  by_cases gj : clean (p j) (e j) (p i)
  · by_cases gk : clean (p k) (e k) (p i)
    · exfalso
      apply v
      apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl (n:=p i) (c j))
      apply Nat.ModEq.cancel_left_of_coprime ((rows i).1.2.1.coprime_iff_not_dvd.mpr d)
      apply (affine s (rows j) gj).symm.trans
      rw [eq]
      exact ((z.add_right 1).mul_left _).trans (affine s (rows k) gk)
    exact aux k hk gk
  exact aux j hj gj

#print axioms defect
end
end SigmaUltralog

/-! Necessary conditions for a bounded recurrent tail of unmarked cofactors in a counterexample. -/

namespace SigmaUltralog
noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma Classical
open SigmaRecurrent SigmaVojta.Sparse SigmaVojta.Orbit

variable {x c p e : ℕ → ℕ} {a b i j k l : ℕ}

theorem forced_high (s : Chain x) (rows : ∀ i, Row (x i) (c i) (p i) (e i))
    (r : Returns c a) {B : ℕ} (bound : ∀ i ≥ a, c i≤ B) (l T : ℕ) :
    ∃ i > T, Match c a i (l+1) ∧ (∀ k≤ l, e (i+k)=1) ∧ T< p i ∧
      ∃ j> i+l, 13≤ e j ∧ p i≠p j ∧ ¬ clean (p j) (e j) (p i) := by
  let M := ∑ n ∈ range (B+1), σ 1 n
  obtain ⟨i,hi,w,z⟩ := simple_copy s rows r (l+1) (a+T+B*(M+T))
  have ha : a≤ i := by omega
  have big : M+T< p i := by
    by_contra! bad
    have u := Nat.mul_le_mul (bound i ha) bad
    have u' := (rows i).1.2.2.2
    rw [show e i=1 from z 0 (by omega),pow_one] at u'
    have v : i≤ x i := s.inc.id_le i
    omega
  refine ⟨i,by omega,w,fun k hk => z k (by omega),by omega,?_⟩
  rcases defect s rows r ha with ⟨j,hj,dv⟩ | ⟨j,hj,he,ne,t⟩
  · have sm : σ 1 (c j) ≤ M := single_le_sum (f:=fun n => σ 1 n)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le (bound j (ha.trans hj))))
    have u := Nat.le_of_dvd (sigma_pos 1 _ (Nat.zero_lt_of_lt (rows j).1.1).ne') dv
    omega
  refine ⟨j,?_,he,ne,t⟩
  by_contra! bad
  have u := z (j-i) (by omega)
  rw [Nat.add_sub_of_le hj] at u
  omega

theorem recur (s : Chain x) (rows : ∀ i, Row (x i) (c i) (p i) (e i))
    (r : Returns c a) :
    (∀ i ≥ a, Odd (c i) ∧ p i%12=1 ∧ e i%12=1 ∧
      c (i+1)+1 ≡ σ 1 (c i)*2 [MOD 12]) ∧
    ((∀ B : ℕ, ∃ j ≥ a, B< c j) ∨
      (∀ T : ℕ, ∃ j> T, 13≤ e j)) := by
  refine ⟨fun i hi => ⟨c_odd s rows r hi,r_prime s (rows i) (e_odd s rows r hi),
    r_mod s rows r hi,r_law s rows r hi⟩,?_⟩
  by_cases h : ∀ B : ℕ, ∃ j≥ a, B< c j
  · exact .inl h
  push Not at h
  obtain ⟨B,hB⟩ := h
  right
  intro T
  obtain ⟨i,hi,_,_,_,j,hj,u,_⟩ := forced_high s rows r hB 1 T
  exact ⟨j,by omega,u⟩

#print axioms forced_high
#print axioms recur
end
end SigmaUltralog

/-! Recurrence obstructions under precisely the hypotheses of R2.H2. -/

namespace SigmaUltralog
noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma Classical
open SigmaRecurrent SigmaVojta.Sparse SigmaVojta.Orbit

theorem recurrence :
    ∀ n : ℕ, 1< n →
      (∀ i a b : ℕ, (fun m : ℕ => σ 1 m-1)^[i] n=a*b → a.Coprime b →
        a%12 ∈ ({0,1,4,9} : Finset ℕ)) →
      let x := fun i : ℕ => (fun m : ℕ => σ 1 m-1)^[i] n
      (∃ i, Squarefree (x i)) ∨
      (∃ c p e : ℕ → ℕ, ∀ i, Row (x i) (c i) (p i) (e i)) ∧
      (∀ c p e : ℕ → ℕ, (∀ i, Row (x i) (c i) (p i) (e i)) → ∀ a : ℕ,
        (Returns (labels c e) a →
          (∀ i ≥ a, e i=1 ∧ ∃ j ≥ i, p i ∣ σ 1 (c j)) ∧ ∀ B, ∃ j ≥ a, B< c j) ∧
        (Returns c a →
          (∀ i ≥ a, Odd (c i) ∧ p i%12=1 ∧ e i%12=1 ∧
            c (i+1)+1 ≡ σ 1 (c i)*2 [MOD 12]) ∧
          (∀ l T : ℕ, ∃ b > T, Match c a b l ∧ ∀ j< l, e (b+j)=1) ∧
          (∀ i ≥ a, ∃ j k : ℕ, i≤ j ∧ i≤ k ∧ c j=c k ∧ x (j+1) ≡ x (k+1) [MOD p i] ∧
            ¬ x j ≡ x k [MOD p i]) ∧
          (∀ B : ℕ, (∀ i ≥ a, c i ≤ B) → ∀ l T : ℕ,
            ∃ i > T, Match c a i (l+1) ∧ (∀ k≤ l, e (i+k)=1) ∧ T< p i ∧
              ∃ j> i+l, 13≤ e j ∧ p i≠p j ∧ ¬ clean (p j) (e j) (p i)))) := by
  intro n hn ok x
  by_cases done : ∃ i, Squarefree (x i)
  · exact Or.inl done
  have np (i : ℕ) : ¬ (x i).Prime := fun h => done ⟨i,h.squarefree⟩
  have step (i : ℕ) : x (i+1)=σ 1 (x i)-1 := Function.iterate_succ_apply' ..
  have gt (i : ℕ) : 1< x i := by
    induction i with
    | zero => exact hn
    | succ i ih => rw [step]; exact ih.trans (strict_step ih (np i))
  have inc : StrictMono x := strictMono_nat_of_lt_succ fun i => by
    rw [step]
    exact strict_step (gt i) (np i)
  have edge (i : ℕ) : x (i+1)+1=σ 1 (x i) := by
    rw [step,Nat.sub_add_cancel (sigma_pos 1 _ (Nat.zero_lt_of_lt (gt i)).ne')]
  have s : Chain x := ⟨gt,edge,ok,np,inc⟩
  choose c₀ p₀ e₀ row using s.row
  refine .inr ⟨⟨c₀,p₀,e₀,row⟩,?_⟩
  intro c p e rows a
  refine ⟨labels_force s rows,?_⟩
  intro r
  exact ⟨(recur s rows r).1,simple_copy s rows r,fun _ h => collision s rows r h,
    fun _ h => forced_high s rows r h⟩

#print axioms recurrence
end
end SigmaUltralog
