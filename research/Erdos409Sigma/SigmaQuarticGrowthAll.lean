import SigmaQuarticSumAll

/-! Recover the full height and cut hypotheses from ordinary arbitrarily long paths. -/

/- The residual integer controls all the reduced sizes in the split tail. -/

namespace SigmaQuarticGrowth
noncomputable section
open Filter OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Unbounded
open ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaQuarticUniform SigmaQuarticLocal
variable {v : FinPlace ℚ} {x y : ℚ} {u : Ultrafilter ℕ}
open SigmaQuarticSource SigmaQuarticSum
open SigmaPetrel (Point Path)
open SigmaAnhinga (size size_pos)
open SigmaKittiwake (translate segment)
open SigmaRedpoll (Splits skip margin)
open SigmaAlbatross (Range Tail ceiling)
variable {L G M : ℤ} {t i j k n r : ℕ} {X : ℕ → Point L t}
variable {s : ℕ → Sample}

lemma tail_size (x : Point L t) (a : 0< G) (b : 0< M) (q : L=G^4*M) (h : Splits G x) :
    size x ≤ M := by
  apply Int.le_of_dvd b
  apply SigmaGannet.from_primes (size_pos _).ne'
  intro p hp
  apply SigmaHazel.Deep.of_le
  rw [SigmaAnhinga.size_val (fun _ => x) 0]
  exact SigmaAnhinga.final_order x a.ne' b.ne' q h

lemma shift (w : Path X (n+2)) : Path (segment X 1) (n+1) := translate w (by omega)

lemma promote (h : Tail (segment X 1) i (n+1) G) : Tail X (i+1) (n+2) G := by
  intro j u v
  convert h (j-1) (by omega) (by omega) using 1
  unfold SigmaKittiwake.segment
  congr 2
  omega

structure Cut (X : ℕ → Point L t) (k j r : ℕ) (G M : ℤ) (R : ℚ) : Prop where
  posG : 0< G
  posM : 0< M
  split : L=G^4*M
  tail : Tail X j k G
  inside : j< k
  large : 2≤ R
  range : Range X k R
  small : R^r≤ (size (X 1):ℚ)
  cost : M^r≤ size (X 1)

#print axioms tail_size
#print axioms shift
#print axioms promote

end
end SigmaQuarticGrowth

/- Use the cost of the shifted path to control the unshifted range and all later sizes. -/

namespace SigmaQuarticGrowth
noncomputable section
open Filter OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Unbounded
open ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaQuarticUniform SigmaQuarticLocal
variable {v : FinPlace ℚ} {x y : ℚ} {u : Ultrafilter ℕ}
open SigmaQuarticSource SigmaQuarticSum
open SigmaPetrel (Point Path)
open SigmaAnhinga (size size_pos)
open SigmaKittiwake (translate segment)
open SigmaRedpoll (Splits skip margin)
open SigmaAlbatross (Range Tail ceiling)
variable {L G M : ℤ} {t i j k n r : ℕ} {X : ℕ → Point L t}
variable {s : ℕ → Sample}

theorem cut (r : ℕ) :
    ∃ N j : ℕ, ∀ {L : ℤ} {t k : ℕ} {X : ℕ → Point L t}, Path X k → N≤ k →
      ∃ G M R, Cut X k j r G M R := by
  obtain ⟨J,d⟩ := SigmaAnhinga.entry
  let f := skip (54*r+1)
  let j := f+4+1
  obtain ⟨V,hV⟩ := exists_nat_gt (ceiling j 1 ^ (2*r))
  refine ⟨max J (max (f+margin) (SigmaLoft.overhead V))+2,j,?_⟩
  intro L t k X w e
  obtain ⟨n,rfl⟩ : ∃ n, k=n+2 := ⟨k-2, by omega⟩
  have c := shift w
  have h : skip (54*r+1)+margin≤ n := by change f+margin≤ n;omega
  have p := SigmaRedpoll.sign c h
  have g : V < SigmaGannet.cost (segment X 1) n :=
    lt_of_not_ge fun b => (SigmaLoft.bounded c b).not_ge (show SigmaLoft.overhead V ≤ n by omega)
  have x : (SigmaGannet.cost (segment X 1) n:ℤ) ≤ size (X 1) := (d c (by omega)).le
  obtain ⟨G,M,a,q,z,v⟩ := SigmaAlbatross.tail c h
  have m : 0< M := pos_of_mul_pos_right (q ▸ p : 0< G^4*M) (pow_pos a _).le
  have b : j< n+2 := by
    have y : 5≤ margin := le_max_left ..
    unfold j
    omega
  have u : Tail X j (n+2) G := promote v
  obtain ⟨_,_,_,y,l⟩ := SigmaAlbatross.large j m
  refine ⟨G,M,ceiling j M,a,m,q,u,b,by linarith only [y,l],
    SigmaAlbatross.range_of_tail w b a m q u,?_,?_⟩
  · exact (SigmaAlbatross.cap_power m z (hV.le.trans (by exact_mod_cast g.le))).trans
      (by exact_mod_cast x)
  rw [abs_of_pos m] at z
  have y' : r≤ 2^(54*r+1) := (show r≤54*r+1 by omega).trans Nat.lt_two_pow_self.le
  exact (pow_le_pow_right₀ (show (1:ℤ)≤ M by omega) y').trans
    ((pow_le_pow_left₀ m.le (by linarith : M ≤ 1000*M) _).trans (z.trans x))

#print axioms cut

end
end SigmaQuarticGrowth

/- Normalize at the first interior point. Arbitrarily long paths would supply a sequence of samples at increasing precisions. -/

namespace SigmaQuarticGrowth
noncomputable section
open Filter OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Unbounded
open ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaQuarticUniform SigmaQuarticLocal
variable {v : FinPlace ℚ} {x y : ℚ} {u : Ultrafilter ℕ}
open SigmaQuarticSource SigmaQuarticSum
open SigmaPetrel (Point Path)
open SigmaAnhinga (size size_pos)
open SigmaKittiwake (translate segment)
open SigmaRedpoll (Splits skip margin)
open SigmaAlbatross (Range Tail ceiling)
variable {L G M : ℤ} {t i j k n r : ℕ} {X : ℕ → Point L t}
variable {s : ℕ → Sample}

def Arbitrary := ∀ N : ℕ, ∃ (L : ℤ) (t k : ℕ) (X : ℕ → Point L t), Path X k ∧ N≤ k

def Chosen (s : ℕ → Sample) := ∀ n, n≤(s n).length ∧
  ∃ j R, Cut (s n).X (s n).length j n (s n).G (s n).M R

theorem choose (a : Arbitrary) : ∃ s, Chosen s := by
  suffices h : ∀ n : ℕ, ∃ w : Sample, n≤ w.length ∧ ∃ j R, Cut w.X w.length j n w.G w.M R by
    exact Classical.axiomOfChoice h
  intro n
  obtain ⟨N,j,d⟩ := cut n
  obtain ⟨L,t,k,X,w,l⟩ := a (max N n)
  obtain ⟨G,M,R,g⟩ := d w (le_of_max_le_left l)
  exact ⟨⟨L,t,X,k,w,G,M,g.posG,g.posM,g.split,g.tail _ g.inside.le le_rfl⟩,
    le_of_max_le_right l,j,R,g⟩

lemma Chosen.long (c : Chosen s) (p : Tendsto id (u : Filter ℕ) atTop) : Long u s :=
  tendsto_atTop_mono (fun n => (c n).1) p

lemma mass_log (s : ℕ → Sample) (i n : ℕ) :
    mass s i n = log (size ((s n).X (i+1)):ℝ) := size_eq (s n).X (i+1)

lemma start_log (s : ℕ → Sample) (n : ℕ) :
    start s n = log (size ((s n).X 1):ℝ) := mass_log s 0 n

lemma log_cut {R : ℚ} (c : Cut X k j r G M R) :
    (r:ℝ)*realLog R≤ log (size (X 1):ℝ) ∧
    (r:ℝ)*log (M:ℝ)≤ log (size (X 1):ℝ) := by
  have a : (2:ℝ)≤ R := by exact_mod_cast c.large
  have b : (0:ℝ)< M := by exact_mod_cast c.posM
  constructor
  · unfold realLog
    rw [←Real.log_pow]
    apply Real.log_le_log (pow_pos (by linarith) _)
    exact_mod_cast c.small
  rw [←Real.log_pow]
  apply Real.log_le_log (pow_pos b _)
  exact_mod_cast c.cost

#print axioms choose
#print axioms Chosen.long
#print axioms mass_log
#print axioms start_log
#print axioms log_cut

end
end SigmaQuarticGrowth

/- The starting height grows at least linearly in the chosen precision. A power saving at every fixed exponent gives a vanishing ratio. -/

namespace SigmaQuarticGrowth
noncomputable section
open Filter OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Unbounded
open ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaQuarticUniform SigmaQuarticLocal
variable {v : FinPlace ℚ} {x y : ℚ} {u : Ultrafilter ℕ}
open SigmaQuarticSource SigmaQuarticSum
open SigmaPetrel (Point Path)
open SigmaAnhinga (size size_pos)
open SigmaKittiwake (translate segment)
open SigmaRedpoll (Splits skip margin)
open SigmaAlbatross (Range Tail ceiling)
variable {L G M : ℤ} {t i j k n r : ℕ} {X : ℕ → Point L t}
variable {s : ℕ → Sample}

lemma Chosen.scale (c : Chosen s) (n : ℕ) :
    (n:ℝ)*log 2 ≤ start s n := by
  obtain ⟨_,j,R,a⟩ := c n
  have h : (2:ℝ) ≤ R := by exact_mod_cast a.large
  rw [start_log]
  exact (mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) h) (Nat.cast_nonneg n)).trans
    (log_cut a).1

lemma Chosen.grow (c : Chosen s) (p : Tendsto id (u : Filter ℕ) atTop) :
    Tendsto (start s) u atTop := by
  have d : Tendsto (fun n : ℕ => (n:ℝ)) u atTop := tendsto_natCast_atTop_atTop.comp p
  exact tendsto_atTop_mono c.scale (d.atTop_mul_const (Real.log_pos (by norm_num : (1:ℝ)<2)))

lemma enough {ε : ℝ} (p : 0< ε) : ∃ r : ℕ, 0< r ∧ 1≤ (r:ℝ)*ε := by
  obtain ⟨r,h⟩ := exists_nat_gt (1/ε)
  have a : (0:ℝ)< r := (by positivity : (0:ℝ)<1/ε).trans h
  exact ⟨r,by exact_mod_cast a,((div_lt_iff₀ p).mp h).le⟩

lemma save {a b ε : ℝ} (p : 0< ε) (t : 1≤ (r:ℝ)*ε) (h : (r:ℝ)*a≤ b) (q : 0≤ b) :
    a≤ ε*b := by
  rcases le_total a 0 with e|e
  · exact e.trans (mul_nonneg p.le q)
  calc
    _ ≤ ((r:ℝ)*ε)*a := le_mul_of_one_le_left e t
    _ = ε*((r:ℝ)*a) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h p.le

lemma Chosen.small (c : Chosen s) (p : Tendsto id (u : Filter ℕ) atTop)
    {f : ℕ → ℝ} (h : ∀ᶠ n : ℕ in u, (n:ℝ)*f n ≤ start s n) : Low u (start s) f := by
  intro ε e
  obtain ⟨r,_,t⟩ := enough e
  filter_upwards [p.eventually (eventually_ge_atTop r),h,
    (c.grow p).eventually (eventually_ge_atTop 0)] with n l d q
  exact save e (t.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast l : (r:ℝ)≤ n) e.le)) d q

#print axioms Chosen.scale
#print axioms Chosen.grow
#print axioms enough
#print axioms save
#print axioms Chosen.small

end
end SigmaQuarticGrowth

/- The chosen factor is negligible. A second split at each fixed precision makes the reduced height arbitrarily small beyond a fixed row. -/

namespace SigmaQuarticGrowth
noncomputable section
open Filter OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Unbounded
open ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaQuarticUniform SigmaQuarticLocal
variable {v : FinPlace ℚ} {x y : ℚ} {u : Ultrafilter ℕ}
open SigmaQuarticSource SigmaQuarticSum
open SigmaPetrel (Point Path)
open SigmaAnhinga (size size_pos)
open SigmaKittiwake (translate segment)
open SigmaRedpoll (Splits skip margin)
open SigmaAlbatross (Range Tail ceiling)
variable {L G M : ℤ} {t i j k n r : ℕ} {X : ℕ → Point L t}
variable {s : ℕ → Sample}

lemma Chosen.aux (c : Chosen s) (p : Tendsto id (u : Filter ℕ) atTop) :
    Low u (start s) (fun n => volume (factor s n)) := by
  apply c.small p
  apply Eventually.of_forall
  intro n
  obtain ⟨_,j,R,a⟩ := c n
  unfold factor
  rw [volume_int,start_log]
  exact (log_cut a).2

lemma Chosen.cut (c : Chosen s) (p : Tendsto id (u : Filter ℕ) atTop)
    (ε : ℝ) (e : 0< ε) (i : ℕ) :
    ∃ k : ℕ, i< k ∧ ∀ᶠ n in u, mass s (k+1) n≤ ε*start s n := by
  obtain ⟨r,_,z⟩ := enough e
  obtain ⟨N,j,h⟩ := SigmaQuarticGrowth.cut r
  let k := max j (i+1)
  refine ⟨k,lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right ..),?_⟩
  filter_upwards [(c.long p).eventually (eventually_ge_atTop (max (k+2) N)),
    (c.grow p).eventually (eventually_ge_atTop 0)] with n v a
  obtain ⟨G,M,R,b⟩ := h (s n).path (le_of_max_le_right v)
  have x : j ≤ k := le_max_left ..
  have y := tail_size _ b.posG b.posM b.split
    (b.tail (k+2) (by omega) (le_of_max_le_left v))
  rw [mass_log]
  refine (Real.log_le_log (by exact_mod_cast size_pos _) (by exact_mod_cast y :
    (size ((s n).X (k+2)):ℝ) ≤ M)).trans (save e z ?_ a)
  rw [start_log]
  exact (log_cut b).2

#print axioms Chosen.aux
#print axioms Chosen.cut

end
end SigmaQuarticGrowth

/- Control both signs of the archimedean logarithms simultaneously at any fixed interior row. -/

namespace SigmaQuarticGrowth
noncomputable section
open Filter OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Unbounded
open ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaQuarticUniform SigmaQuarticLocal
variable {v : FinPlace ℚ} {x y : ℚ} {u : Ultrafilter ℕ}
open SigmaQuarticSource SigmaQuarticSum
open SigmaPetrel (Point Path)
open SigmaAnhinga (size size_pos)
open SigmaKittiwake (translate segment)
open SigmaRedpoll (Splits skip margin)
open SigmaAlbatross (Range Tail ceiling)
variable {L G M : ℤ} {t i j k n r : ℕ} {X : ℕ → Point L t}
variable {s : ℕ → Sample}

lemma two_sided {R : ℚ} (h : 1≤ R) (a : x≤ R) (b : 1≤ R*x) :
    |realLog x|≤ realLog R := by
  have t : (0:ℚ)< R := by linarith
  have e : 0< x := pos_of_mul_pos_right (by linarith : 0< R*x) t.le
  have g : (0:ℝ)< R := by exact_mod_cast t
  have z : (0:ℝ)< x := by exact_mod_cast e
  have k := Real.log_nonneg (by exact_mod_cast b : (1:ℝ) ≤ (R:ℝ)*x)
  rw [Real.log_mul g.ne' z.ne'] at k
  unfold realLog
  exact abs_le.mpr ⟨by linarith,Real.log_le_log z (by exact_mod_cast a)⟩

lemma Chosen.arch (c : Chosen s) (p : Tendsto id (u : Filter ℕ) atTop) (i : ℕ) :
    Low u (start s) (archB s i) ∧ Low u (start s) (archU s i) := by
  have f : ∀ᶠ n : ℕ in u, (n:ℝ)*archB s i n≤ start s n ∧ (n:ℝ)*archU s i n≤ start s n := by
    filter_upwards [(c.long p).eventually (eventually_gt_atTop (i+1))] with n h
    obtain ⟨_,j,R,a⟩ := c n
    obtain ⟨l,m⟩ := a.range.coef _ (Nat.succ_pos i) h.le
    obtain ⟨_,b,d⟩ := a.range.edge _ (Nat.succ_pos i) h
    rw [start_log]
    refine ⟨(mul_le_mul_of_nonneg_left (two_sided a.range.pos l m)
      (Nat.cast_nonneg n)).trans (log_cut a).1,?_⟩
    unfold archU Sample.row
    rw [read_weight]
    exact (mul_le_mul_of_nonneg_left (two_sided a.range.pos b d)
      (Nat.cast_nonneg n)).trans (log_cut a).1
  exact ⟨c.small p (f.mono fun _ z => z.1),c.small p (f.mono fun _ z => z.2)⟩

#print axioms two_sided
#print axioms Chosen.arch

end
end SigmaQuarticGrowth

/- The fourth power transition controls the slope. Thus actual unbounded paths would give all the required asymptotic data. -/

namespace SigmaQuarticGrowth
noncomputable section
open Filter OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Unbounded
open ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaQuarticUniform SigmaQuarticLocal
variable {v : FinPlace ℚ} {x y : ℚ} {u : Ultrafilter ℕ}
open SigmaQuarticSource SigmaQuarticSum
open SigmaPetrel (Point Path)
open SigmaAnhinga (size size_pos)
open SigmaKittiwake (translate segment)
open SigmaRedpoll (Splits skip margin)
open SigmaAlbatross (Range Tail ceiling)
variable {L G M : ℤ} {t i j k n r : ℕ} {X : ℕ → Point L t}
variable {s : ℕ → Sample}

lemma slope_log {A B : Row ℚ} (h : Step A B) :
    |realLog A.m| ≤ |realLog A.b|+|realLog B.b| := by
  have e : B.b≠0 := left_ne_zero_of_mul (h.lead ▸ h.b : B.b*A.m^4≠0)
  have j : (B.b:ℝ)≠0 := by exact_mod_cast e
  have m : (A.m:ℝ)≠0 := by exact_mod_cast h.m
  have z : realLog A.b = realLog B.b+4*realLog A.m := by
    unfold realLog
    rw [←h.lead]
    push_cast
    rw [Real.log_mul j (pow_ne_zero _ m),Real.log_pow]
    norm_num
  have a := abs_le.mp (le_refl |realLog A.b|)
  have b := abs_le.mp (le_refl |realLog B.b|)
  rw [abs_le]
  constructor <;> linarith [abs_nonneg (realLog A.b),abs_nonneg (realLog B.b)]

theorem Chosen.data (c : Chosen s) (p : Tendsto id (u : Filter ℕ) atTop) : Data u s := by
  refine ⟨c.long p,p,c.grow p,c.aux p,fun i => (c.arch p i).1,?_,
    fun i => (c.arch p i).2,c.cut p⟩
  intro i
  apply ((c.arch p i).1.add (c.arch p (i+1)).1).mono
  filter_upwards [(family (c.long p)).step i] with n h
  exact slope_log h

theorem produce (a : Arbitrary) : ∃ (u : Ultrafilter ℕ) (s : ℕ → Sample), Data u s := by
  obtain ⟨s,c⟩ := choose a
  exact ⟨Ultrafilter.of atTop,s,c.data (tendsto_id.mono_left (Ultrafilter.of_le _))⟩

#print axioms slope_log
#print axioms Chosen.data
#print axioms produce

end
end SigmaQuarticGrowth
