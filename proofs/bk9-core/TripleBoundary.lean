import TripleReturn

/-! The stationary boundary of a selector forest. See TRIANGLE_BOUNDARY.md. -/
namespace TripleBoundary
open Finset TripleReturn TripleCascade
open scoped Classical
local notation "C" => Fin 3

/-- A stationary row with colors c,c,b forbids exactly the turn fixing b
at either agreeing end. Moving only its third entry is harmless. -/
theorem forbidden (c b z : C) (ne : c ≠ b) :
    (View.good (flip z c) c b ↔ z ≠ b) ∧ View.good c c (flip z b) := by
  revert c b z
  decide

/-- Return through a doubled row when the owner's incoming color
is active. The mate of the selected row has the fixed color. -/
theorem together (z c p k : C) (leaf : Bool) (active : z ≠ 0)
    (selected : p = 1 → c = z ∨ leaf) (paint : k = z ↔ p = 1) :
    View.good (flip z c) (if leaf then flip z c else c) k := by
  revert z c p k leaf
  decide

/-- The owner reads 0 and the leaf turns fixing 0. Port 1 has
a 1 edge to the leaf. Its other doubled port is 2. -/
def turnPlan (u v w : Bool) (a b d : C) : Prop :=
  a ≠ b ∧ a ≠ d ∧ b ≠ d ∧ (u → a ≠ 0) ∧ b ≠ 0 ∧ ((v ∨ w) → d ≠ 0)

abbrev finalOK (u v w : Bool) (a b d : C) :=
  (u → a ≠ 0) ∧ a ≠ 2 ∧
  View.good 0 2 b ∧ View.good 2 1 b ∧
  View.good 0 (if v then 2 else 1) d ∧ View.good 2 (if w then 1 else 2) d

/-- u indicates an active contact on the single port, v,w contacts
with 1,2 on port 2. Color 1 has been chosen so it misses port 2
at the leaf if possible. If both ports send a 1, neither sends a 2.
The last choice changes the selector with the owner. -/
theorem delayed (u v w : Bool) (clear : u → ¬ v ∧ ¬ w) (dup : v → ¬ w) :
    ∃ a b d a' b' d' : C, turnPlan u v w a b d ∧
      (a' = a ∧ b' = b ∧ d' = d ∨ a' = flip 2 a ∧ b' = flip 2 b ∧ d' = flip 2 d) ∧
      finalOK u v w a' b' d' := by
  unfold turnPlan
  cases u <;> cases v <;> cases w <;>
    first | exact ⟨1,2,0,1,2,0,by decide⟩ | exact ⟨0,2,1,0,2,1,by decide⟩ |
      exact ⟨0,2,1,1,2,0,by decide⟩ | simp_all

/-- One extra active hit at an ancestor can occur on the unused
doubled port as well as on the single port. Let its color be the
original pair color until the owner moves, then follow the owner. -/
theorem side (z c : C) (ne : c ≠ 0) :
    ∃ a b : C, a ≠ 2 ∧ b ≠ 2 ∧
      View.good c (flip z c) a ∧ View.good (flip 2 c) (flip z c) b := by
  revert z c
  decide

variable {E L : Type}

/-- The selector edges at one outside vertex. The stationary
obstruction reads 0,0,1, with this vertex at one of the 0s.
Selector port 0 denotes the single port of an occupied guard. -/
structure Point (E L : Type) [Fintype E] where
  c : E → C
  p : E → C
  l : E → L
  used : L → Prop
  incoming : L → C
  double : ∀ e, used (l e) → p e ≠ 0 → c e ≠ incoming (l e)
  cap : ∀ i : C, (univ.filter fun e => c e = i).card ≤ if i = 0 then 1 else 2

namespace Point
variable [Fintype E] (P : Point E L)

def Dart (e : E) := P.used (P.l e) ∧ P.p e ≠ 0
noncomputable def darts := univ.filter P.Dart
noncomputable def active (z : C) := univ.filter fun e => P.c e ≠ z
noncomputable def onLabel (z : C) (h : L) := (P.active z).filter fun e => P.l e = h
def Covers (z : C) (h : L) := ∀ i : C, ∃ e ∈ P.onLabel z h, P.p e = i
def Live (z : C) := ∃ e ∈ P.active z, P.Dart e

/-- Choose the nearest active doubled edge. Every selector has
an available port and the parent has at most three active contacts. -/
def Clear (z : C) := P.Live z ∧ (∀ h, ¬ P.Covers z h) ∧
  ∀ h, (P.onLabel z h).card ≤ 3

/-- Go directly to this parent, allowing a single active contact
outside its label on the return path. -/
def Direct (z : C) := ∃ e ∈ P.active z, P.Dart e ∧ P.incoming (P.l e) ≠ z ∧
  ((P.active z).filter fun f => P.l f ≠ P.l e).card ≤ 1

theorem covers_three {z h} (a : P.Covers z h) : 3 ≤ (P.onLabel z h).card := by
  choose g mem eq using a
  have inj : Function.Injective g := Function.LeftInverse.injective (g := P.p) eq
  have := card_le_card_of_injOn (s := (univ : Finset C)) (t := P.onLabel z h)
    g (fun e _ => mem e) inj.injOn
  rwa [card_univ,Fintype.card_fin] at this

theorem two : (P.active 2).card ≤ 3 := by
  let S (i : C) := univ.filter fun e => P.c e = i
  have sub : P.active 2 ⊆ S 0 ∪ S 1 := by
    intro e he
    have := (mem_filter.mp he).2
    simp [S]
    omega
  have a : (S 0).card ≤ 1 := P.cap 0
  have b : (S 1).card ≤ 2 := P.cap 1
  have := card_le_card sub
  have := card_union_le (S 0) (S 1)
  omega

theorem live (n : 3 ≤ P.darts.card) : P.Live 2 := by
  by_contra no
  have sub : P.darts ⊆ univ.filter fun e => P.c e = 2 := by
    intro e he
    exact mem_filter.mpr ⟨mem_univ _,by
      by_contra ne
      exact no ⟨e,mem_filter.mpr ⟨mem_univ _,ne⟩,(mem_filter.mp he).2⟩⟩
  have := card_le_card sub
  have b : (univ.filter fun e => P.c e = 2).card ≤ 2 := P.cap 2
  omega

/-- Fix 2. If the two simple tests fail, the three active
incidences all belong to one owner whose incoming color is 2.
At least one of its doubled contacts reads 1. -/
theorem liveStar (n : P.Live 2) (cut : ¬ P.Clear 2) (sync : ¬ P.Direct 2) :
    ∃ h, P.Covers 2 h ∧ P.used h ∧ P.incoming h = 2 ∧ (∀ f, P.c f ≠ 2 → P.l f = h) ∧
      ∃ e, P.l e = h ∧ P.Dart e ∧ P.c e = 1 := by
  classical
  obtain ⟨e,ea,de⟩ := n
  have ex : ∃ h, P.Covers 2 h := by
    by_contra! no
    exact cut ⟨⟨e,ea,de⟩,no,fun h => (card_le_card (filter_subset _ _)).trans P.two⟩
  obtain ⟨h,hit⟩ := ex
  have eq : P.onLabel 2 h = P.active 2 := eq_of_subset_of_card_le
    (filter_subset _ _) (P.two.trans (P.covers_three hit))
  have same (f) (cf : P.c f ≠ 2) : P.l f = h := by
    have m : f ∈ P.active 2 := mem_filter.mpr ⟨mem_univ _,cf⟩
    rw [← eq] at m
    exact (mem_filter.mp m).2
  have l := same e (mem_filter.mp ea).2
  have used : P.used h := l ▸ de.1
  have incoming : P.incoming h = 2 := by
    by_contra ne
    apply sync
    refine ⟨e,ea,de,by rwa [l],?_⟩
    have empty : ((P.active 2).filter fun f => P.l f ≠ P.l e) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro f hf
      obtain ⟨m,neq⟩ := mem_filter.mp hf
      exact neq ((same _ (mem_filter.mp m).2).trans l.symm)
    simp [empty]
  refine ⟨h,hit,used,incoming,same,?_⟩
  have one (i : C) (ni : i ≠ 0) : ∃ f, P.l f = h ∧ P.Dart f ∧ P.c f ≠ 2 ∧ P.p f = i := by
    obtain ⟨f,hf,p⟩ := hit i
    obtain ⟨cf,lf⟩ := mem_filter.mp hf
    exact ⟨f,lf,⟨lf.symm ▸ used,fun a => ni (p.symm.trans a)⟩,(mem_filter.mp cf).2,p⟩
  obtain ⟨u,lu,du,cu,pu⟩ := one 1 (by decide)
  obtain ⟨v,lv,dv,cv,pv⟩ := one 2 (by decide)
  by_cases b : P.c u = 1
  · exact ⟨u,lu,du,b⟩
  refine ⟨v,lv,dv,?_⟩
  by_contra c
  have sub : ({u,v} : Finset E) ⊆ univ.filter fun e => P.c e = 0 := by
    intro e he
    simp only [mem_insert,mem_singleton] at he
    rcases he with rfl|rfl <;> exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  have bound := (card_le_card sub).trans (P.cap 0)
  have uv : u ≠ v := by rintro rfl; omega
  simp [uv] at bound

/-- If two incidences of color 2 lie outside h, they use up both
places of that color. Every label then has at most two active rows
when 0 is fixed. -/
theorem switch (h : L) (same : ∀ f, P.c f ≠ 2 → P.l f = h)
    (e : E) (le : P.l e = h) (de : P.Dart e) (ce : P.c e = 1) :
    P.Direct 0 ∨ P.incoming h = 0 ∨
      (P.Clear 0 ∧ ∀ k, ¬ P.Covers 0 k) := by
  classical
  by_cases eq : P.incoming h = 0
  · exact .inr (.inl eq)
  have active : e ∈ P.active 0 := mem_filter.mpr ⟨mem_univ _,by omega⟩
  let outside := (P.active 0).filter fun f => P.l f ≠ h
  by_cases small : outside.card ≤ 1
  · exact .inl ⟨e,active,de,by rwa [le],by rw [le]; exact small⟩
  let twos := univ.filter fun f => P.c f = 2
  have cap : twos.card ≤ 2 := P.cap 2
  have sub : outside ⊆ twos := by
    intro f hf
    exact mem_filter.mpr ⟨mem_univ _,by_contra fun n => (mem_filter.mp hf).2 (same f n)⟩
  have full := eq_of_subset_of_card_le sub (by omega)
  have size (k) : (P.onLabel 0 k).card ≤ 2 := by
    by_cases kn : k = h
    · apply le_trans _ (show (univ.filter fun f => P.c f = 1).card ≤ 2 from P.cap 1)
      apply card_le_card
      intro f m
      obtain ⟨a,l⟩ := mem_filter.mp m
      have z := (mem_filter.mp a).2
      have nz : P.c f ≠ 2 := by
        intro c
        have t : f ∈ twos := mem_filter.mpr ⟨mem_univ _,c⟩
        rw [← full] at t
        exact (mem_filter.mp t).2 (l.trans kn)
      exact mem_filter.mpr ⟨mem_univ _,by omega⟩
    · apply le_trans _ cap
      apply card_le_card
      intro f m
      obtain ⟨a,l⟩ := mem_filter.mp m
      exact sub (mem_filter.mpr ⟨a,fun g => kn (l.symm.trans g)⟩)
  have free (k) : ¬ P.Covers 0 k := fun hit => by
    have := size k
    have := P.covers_three hit
    omega
  exact .inr (.inr ⟨⟨⟨e,active,de⟩,free,fun k => (size k).trans (by decide)⟩,free⟩)

/-- For a nonterminal, a single forbidden turn can absorb at most
two doubled edges when earlier double contacts have been excluded. -/
theorem boundary (c2 : ¬ P.Clear 2) (d2 : ¬ P.Direct 2)
    (c0 : ¬ P.Clear 0) (d0 : ¬ P.Direct 0) : P.darts.card ≤ 2 := by
  by_contra! n
  obtain ⟨h,_,_,inc,same,e,le,de,ce⟩ := P.liveStar (P.live n) c2 d2
  rcases P.switch h same e le de ce with d | i | t
  · exact d0 d
  · omega
  · exact c0 t.1

/-- At a terminal, fixing 2 preserves its defect entry. The other
test is just the singleton cut fixing 0 at this terminal. -/
theorem terminal (c2 : ¬ P.Clear 2) (d2 : ¬ P.Direct 2)
    (block : ∃ k, P.Covers 0 k) (low : (P.active 0).card ≤ 3) : P.darts.card ≤ 2 := by
  by_contra! n
  obtain ⟨h,z,_,inc,same,_⟩ := P.liveStar (P.live n) c2 d2
  obtain ⟨k,hit⟩ := block
  have sub : P.darts ⊆ P.active 2 := by
    intro f m
    have df := (mem_filter.mp m).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro cf
    have l : P.l f ≠ h := fun lf =>
      P.double f df.1 df.2 (cf.trans (by rw [lf,inc]))
    have size : (P.onLabel 0 k).card ≤ 2 := by
      by_cases kh : k = h
      · have dis : f ∉ P.onLabel 0 k := fun w => l ((mem_filter.mp w).2.trans kh)
        have r : insert f (P.onLabel 0 k) ⊆ P.active 0 := by
          intro u hu
          rcases mem_insert.mp hu with rfl | a
          · exact mem_filter.mpr ⟨mem_univ _,by omega⟩
          · exact (mem_filter.mp a).1
        have bound := card_le_card r
        rw [card_insert_of_notMem dis] at bound
        omega
      · apply le_trans _ (show (univ.filter fun i => P.c i = 2).card ≤ 2 from P.cap 2)
        apply card_le_card
        intro j hj
        exact mem_filter.mpr ⟨mem_univ _,by_contra fun g =>
          kh ((mem_filter.mp hj).2.symm.trans (same j g))⟩
    have := P.covers_three hit
    omega
  have eq := eq_of_subset_of_card_le sub (P.two.trans n)
  obtain ⟨f,m,p⟩ := z 0
  have a := (mem_filter.mp m).1
  rw [← eq] at a
  exact (mem_filter.mp a).2.2 p
/-- A terminal receiving exactly two doubled edges must receive
both from the owner with incoming color 2. -/
theorem tight_terminal (n : P.darts.card = 2)
    (slot : (univ.filter fun e => P.c e = 2).card ≤ 1)
    (c2 : ¬ P.Clear 2) (d2 : ¬ P.Direct 2) :
    ∃ h, P.incoming h = 2 ∧ ∀ e ∈ P.darts, P.l e = h := by
  classical
  have live : P.Live 2 := by
    by_contra no
    have sub : P.darts ⊆ univ.filter fun e => P.c e = 2 := by
      intro e he
      exact mem_filter.mpr ⟨mem_univ _,by_contra fun ne =>
        no ⟨e,mem_filter.mpr ⟨mem_univ _,ne⟩,(mem_filter.mp he).2⟩⟩
    have := card_le_card sub
    omega
  obtain ⟨h,hit,used,inc,_,_⟩ := P.liveStar live c2 d2
  have get (i : C) (ni : i ≠ 0) : ∃ e ∈ P.darts, P.l e = h ∧ P.p e = i := by
    obtain ⟨e,m,p⟩ := hit i
    have l := (mem_filter.mp m).2
    exact ⟨e,mem_filter.mpr ⟨mem_univ _,l.symm ▸ used,fun z => ni (p.symm.trans z)⟩,l,p⟩
  obtain ⟨u,du,lu,pu⟩ := get 1 (by decide)
  obtain ⟨v,dv,lv,pv⟩ := get 2 (by decide)
  have uv : u ≠ v := by rintro rfl; omega
  have eq : ({u,v} : Finset E) = P.darts := eq_of_subset_of_card_le
    (by intro e a; simp only [mem_insert,mem_singleton] at a; rcases a with rfl|rfl <;> assumption) (by simp [uv,n])
  refine ⟨h,inc,?_⟩
  rw [← eq]
  simp [lu,lv]

/-- At a tight nonterminal every doubled row reads 2. If the
two belong to different owners then fixing 0 works. -/
theorem tight_other (n : P.darts.card = 2)
    (c2 : ¬ P.Clear 2) (d2 : ¬ P.Direct 2) (c0 : ¬ P.Clear 0) (d0 : ¬ P.Direct 0) :
    ∃ h, ∀ e ∈ P.darts, P.l e = h ∧ P.c e = 2 := by
  classical
  have same (e) (m : e ∈ P.darts) : P.c e = 2 := by
    by_contra ne
    have live : P.Live 2 := ⟨e,mem_filter.mpr ⟨mem_univ _,ne⟩,(mem_filter.mp m).2⟩
    obtain ⟨h,_,_,inc,all,f,lf,df,cf⟩ := P.liveStar live c2 d2
    rcases P.switch h all f lf df cf with d|i|t
    · exact d0 d
    · omega
    · exact c0 t.1
  obtain ⟨u,v,uv,ds⟩ := card_eq_two.mp n
  have du : u ∈ P.darts := by simp [ds]
  have dv : v ∈ P.darts := by simp [ds]
  have both (e) (d : P.Dart e) : e = u ∨ e = v := by
    have a : e ∈ P.darts := mem_filter.mpr ⟨mem_univ _,d⟩
    simpa [ds] using a
  by_cases eq : P.l u = P.l v
  · exact ⟨P.l v,fun e he => ⟨by rw [ds] at he; simp only [mem_insert,mem_singleton] at he; rcases he with rfl|rfl <;> simp [eq],same _ he⟩⟩
  have unique (h) (a b) (da : P.Dart a) (db : P.Dart b)
      (la : P.l a = h) (lb : P.l b = h) : a = b := by
    rcases both a da with rfl|rfl <;> rcases both b db with rfl|rfl <;> grind
  have used (h) (m : P.Covers 0 h) : P.used h := by
    by_contra no
    have empty : P.onLabel 0 h ⊆ univ.filter fun e => P.c e = 1 := by
      intro e he
      obtain ⟨a,l⟩ := mem_filter.mp he
      have nc := (mem_filter.mp a).2
      have all2 : P.darts = univ.filter fun e => P.c e = 2 :=
        eq_of_subset_of_card_le (fun e m => mem_filter.mpr ⟨mem_univ _,same e m⟩)
          ((P.cap 2).trans (by simp [n]))
      have c : P.c e ≠ 2 := fun b => no (l ▸
        (show P.Dart e from (mem_filter.mp (show e ∈ P.darts by
          rw [all2]; exact mem_filter.mpr ⟨mem_univ _,b⟩)).2).1)
      exact mem_filter.mpr ⟨mem_univ _,by omega⟩
    have b : (P.onLabel 0 h).card ≤ 2 := (card_le_card empty).trans (P.cap 1)
    have := P.covers_three m
    omega
  apply (c0 _).elim
  refine ⟨⟨u,mem_filter.mpr ⟨mem_univ _,by rw [same u du]; decide⟩,(mem_filter.mp du).2⟩,?_,?_⟩
  · intro h hit
    obtain ⟨a,ma,pa⟩ := hit 1
    obtain ⟨b,mb,pb⟩ := hit 2
    have la := (mem_filter.mp ma).2
    have lb := (mem_filter.mp mb).2
    have e := unique h a b ⟨la.symm ▸ used h hit,by omega⟩
      ⟨lb.symm ▸ used h hit,by omega⟩ la lb
    rw [e] at pa
    omega
  · intro h
    by_contra! large
    have outside : (P.onLabel 0 h).card < (P.active 0).card := by
      apply card_lt_card
      refine ⟨filter_subset _ _,?_⟩
      intro sub
      have inside (e) (m : e ∈ P.darts) : P.l e = h :=
        (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ _,by rw [same e m]; decide⟩))).2
      exact eq ((inside u du).trans (inside v dv).symm)
    have cap : (P.active 0).card ≤ 4 := by
      have sub : P.active 0 ⊆ (univ.filter fun e => P.c e = 1) ∪
          (univ.filter fun e => P.c e = 2) := by
        intro e he
        have := (mem_filter.mp he).2
        simp
        omega
      have le := (card_le_card sub).trans (card_union_le _ _)
      have a : (univ.filter fun e => P.c e = 1).card ≤ 2 := P.cap 1
      have b : (univ.filter fun e => P.c e = 2).card ≤ 2 := P.cap 2
      omega
    omega
end Point

/-- At a terminal of incoming color i, a retained stationary row
on color 0 forbids fixing 1. Unless i = 2 the terminal can turn
fixing 2: at most two selector edges are active. -/
theorem terminal_color (i : C) (remaining : ℕ)
    (slots : remaining + 1 + (if i = 2 then 0 else 1) ≤ 4)
    (blocked : i ≠ 2 → 3 ≤ remaining) : i = 2 := by
  by_contra ne
  simp only [ne,ite_false] at slots
  omega

/- For every internal forest edge charge its parent's original
single edge. Multiplicity is intentional: the total is at most
the number of owners minus the number of roots. -/
namespace Balance
variable {I V : Type} [Fintype I] (F : Forest I V)

noncomputable def inside := univ.filter fun a => ¬ F.Out (F.dst a)
noncomputable def outside [Fintype V] := univ.filter F.Out
noncomputable def paid (v : V) := (inside F).filter fun a => F.single a.1 = v

/-- If every outlet can be paid for, the stationary boundary has
weight at least four per root. -/
theorem balance [Fintype V] (r : ℕ) (cost : V → ℕ)
    (tree : (inside F).card + r ≤ Fintype.card I)
    (localBound : ∀ v, F.Out v →
      (F.branches v).card ≤ 3 * (paid F v).card + cost v) :
    4 * r ≤ ∑ v ∈ outside F, cost v := by
  classical
  have a := sum_le_sum (s := outside F) (fun v hv => localBound v (mem_filter.mp hv).2)
  unfold Forest.branches paid at a
  erw [sum_add_distrib, ← mul_sum, sum_card_fiberwise_eq_card_filter univ (outside F) F.dst,
    sum_card_fiberwise_eq_card_filter (inside F) (outside F) (fun e => F.single e.1)] at a
  have b := card_filter_le (inside F) (fun e => F.single e.1 ∈ outside F)
  have c := card_filter_add_card_filter_not (s := univ) (fun e => F.dst e ∈ outside F)
  have eq : (univ.filter fun e => F.dst e ∉ outside F) = inside F := by
    ext e
    simp [inside,outside]
  rw [eq,card_univ,Fintype.card_prod,Fintype.card_fin] at c
  omega

/-- No strict ancestor can cause a double contact in the one-forbidden
case at an outlet exceeding its allowance. -/
theorem noReturn {v : V}
    (excess : 3 * (paid F v).card + 2 < (F.branches v).card)
    (a : I × Fin 4) (internal : a ∈ inside F) (prior : F.single a.1 = v)
    (twoHits : (F.branches v).card + 2 ≤ 6) : False := by
  have pos : 0 < (paid F v).card := card_pos.mpr ⟨a,mem_filter.mpr ⟨internal,prior⟩⟩
  omega

/-- In the unmarked case the previous return proof only needs its
old pressure inequality if an actual double contact occurs. -/
theorem unmarked {v : V}
    (excess : 3 * (paid F v).card < (F.branches v).card)
    (a : I × Fin 4) (internal : a ∈ inside F) (prior : F.single a.1 = v)
    (slots : (F.branches v).card + (F.singles v).card + 1 ≤ 6) :
    3 * (F.singles v).card < (F.branches v).card := by
  have pos : 0 < (paid F v).card := card_pos.mpr ⟨a,mem_filter.mpr ⟨internal,prior⟩⟩
  omega
end Balance

/-- An exceptional stationary row contributes a ban at its two
agreeing ends only. Count repeated bans only once. -/
structure Marks (V R : Type) where
  left : R → V
  right : R → V
  third : R → C
  pair : R → C
  distinct : ∀ e, left e ≠ right e
  mixed : ∀ e, pair e ≠ third e

namespace Marks
variable {V R : Type} [Fintype R] (M : Marks V R)

def endAt (e : R) (v : V) := M.left e = v ∨ M.right e = v
noncomputable def bans (v : V) := (univ.filter fun e => M.endAt e v).image M.third
noncomputable def affected (t : C → V) := univ.filter fun i => (M.bans (t i)).Nonempty

theorem budget (U : Finset V) :
    ∑ v ∈ U, 2 * min 2 (M.bans v).card ≤ 4 * Fintype.card R := by
  classical
  have bound (v : V) : min 2 (M.bans v).card ≤
      (univ.filter fun e => M.left e = v).card + (univ.filter fun e => M.right e = v).card := by
    apply (min_le_right _ _).trans
    apply card_image_le.trans
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro e he
    simpa using (show M.left e = v ∨ M.right e = v from (mem_filter.mp he).2)
  have a := sum_le_sum (s := U) (fun v _ => bound v)
  erw [sum_add_distrib, sum_card_fiberwise_eq_card_filter univ U M.left,
    sum_card_fiberwise_eq_card_filter univ U M.right] at a
  have b := card_le_univ (univ.filter fun e => M.left e ∈ U)
  have c := card_le_univ (univ.filter fun e => M.right e ∈ U)
  rw [← mul_sum]
  omega

theorem one_terminal (t : C → V) (one : Fintype.card R = 1)
    (rigid : ∀ e i, M.endAt e (t i) → i ≠ M.pair e ∧ i ≠ M.third e) :
    (M.affected t).card ≤ 1 := by
  classical
  obtain ⟨r,hr⟩ := card_eq_one.mp (show (univ : Finset R).card = 1 by simpa)
  have endpt (i) (h : i ∈ M.affected t) : M.endAt r (t i) := by
    obtain ⟨_,a⟩ := (mem_filter.mp h).2
    obtain ⟨e,he,_⟩ := mem_image.mp a
    obtain ⟨u,j⟩ := mem_filter.mp he
    rw [hr,mem_singleton] at u
    exact u ▸ j
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨i1,i2⟩ := rigid r i (endpt i hi)
  obtain ⟨j1,j2⟩ := rigid r j (endpt j hj)
  have := M.mixed r
  omega
end Marks

variable {I V R : Type} [Fintype I] [Fintype R]
open Balance

/-- The old extension test with the smaller allowance. Only
strict ancestors are needed in the case of a paired contact. -/
theorem zero_case {F : Forest I V} {a : I × Fin 4} (T : Tip F a E L)
    (A : T.Stock) (first : F.First a)
    (prior : ∀ i ∈ T.earlier, T.Pair i →
      (∃ b ∈ inside F, b.1 = i) ∧
      (F.branches (F.dst a)).card + (F.singles (F.dst a)).card + 1 ≤ 6)
    (stuck : ¬ Repair T A) (maximal : ¬ Extend T) :
    (F.branches (F.dst a)).card ≤ 3 * (paid F (F.dst a)).card := by
  classical
  by_contra! lt
  have step : (∃ z, Exit T.b z ∧ T.Lifts z) ∨ ∃ h S, Tip.Pattern T.b h S := by
    by_cases hit : ∃ i ∈ T.earlier, T.Pair i
    · obtain ⟨i,hi,p⟩ := hit
      obtain ⟨⟨b,hb,eq⟩,slots⟩ := prior i hi p
      exact T.advance first (unmarked F lt b hb (eq.symm ▸ p.1) slots)
    right
    apply Tip.forced
    apply Exit.lock
    exact fun z exit => stuck (.inl ⟨z,exit,T.lift z (fun i hi p => (hit ⟨i,hi,p⟩).elim)⟩)
  rcases step with ok|⟨h,S,pat⟩
  · exact stuck (.inl ok)
  apply maximal
  refine ⟨h,S,pat,?_⟩
  rintro i rfl
  exact stuck (.inr ⟨i,pat.1,T.shared A pat,pat.2.2.2.1⟩)

/-- The two local tests depend on whether moving the vertex must
preserve its terminal color. All choices here concern the fixed
color at the outside vertex. -/
def Fails [Fintype E] (P : Point E L) :=
  ¬ P.Clear 2 ∧ ¬ P.Direct 2 ∧
    ((¬ P.Clear 0 ∧ ¬ P.Direct 0) ∨
      ((∃ k, P.Covers 0 k) ∧ (P.active 0).card ≤ 3))

/-- In the one-ban case we only need the tests at vertices
where no strict ancestor can have both single-port rows. -/
theorem one_case [Fintype E] (F : Forest I V) (v : V) (P : Point E L)
    (count : P.darts.card = (F.branches v).card)
    (trial : (¬ ∃ a ∈ inside F, F.single a.1 = v ∧
      (F.branches v).card + 2 ≤ 6) → Fails P) :
    (F.branches v).card ≤ 3 * (paid F v).card + 2 := by
  by_contra! n
  have clean : ¬ ∃ a ∈ inside F, F.single a.1 = v ∧ (F.branches v).card + 2 ≤ 6 := by
    rintro ⟨a,h,g,b⟩
    exact noReturn F n a h g b
  obtain ⟨c,d,other⟩ := trial clean
  have small : P.darts.card ≤ 2 := other.elim
    (fun q => P.boundary c d q.1 q.2) (fun q => P.terminal c d q.1 q.2)
  omega

/-- Local input records for a maximal forest in a trapped system.
The zero and one clauses can be supplied by zero_case and one_case.
Two different bans already consume at least two of the six slots. -/
structure Ledger (F : Forest I V) (M : Marks V R) (t : C → V) where
  roots : (inside F).card + (3 - (M.affected t).card) ≤ Fintype.card I
  zero : ∀ v, F.Out v → (M.bans v).card = 0 →
    (F.branches v).card ≤ 3 * (paid F v).card
  one : ∀ v, F.Out v → (M.bans v).card = 1 →
    (F.branches v).card ≤ 3 * (paid F v).card + 2
  many : ∀ v, F.Out v → 2 ≤ (M.bans v).card → (F.branches v).card ≤ 4

namespace Ledger
variable [Fintype V]
variable {F : Forest I V} {M : Marks V R} {t : C → V} (A : Ledger F M t)
include A

theorem weight :
    2 * (3 - (M.affected t).card) ≤ ∑ v ∈ outside F, min 2 (M.bans v).card := by
  have a := balance F _ (fun v => 2 * min 2 (M.bans v).card) A.roots
  have localBound (v) (o : F.Out v) :
      (F.branches v).card ≤ 3 * (paid F v).card + 2 * min 2 (M.bans v).card := by
    have := A.zero v o
    have := A.one v o
    have := A.many v o
    omega
  have b := a localBound
  rw [← mul_sum] at b
  omega

theorem threshold : 3 ≤ Fintype.card R + (M.affected t).card := by
  have a := M.budget (outside F)
  rw [← mul_sum] at a
  have := A.weight
  omega

theorem two_rows (few : Fintype.card R ≤ 2)
    (miss : ∀ e i, ¬ M.endAt e (t i)) : False := by
  have eq : M.affected t = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨_,a⟩ := (mem_filter.mp hi).2
    obtain ⟨e,he,_⟩ := mem_image.mp a
    exact miss e i (mem_filter.mp he).2
  have := A.threshold
  rw [eq,card_empty] at this
  omega

theorem one_row (one : Fintype.card R = 1)
    (rigid : ∀ e i, M.endAt e (t i) → i ≠ M.pair e ∧ i ≠ M.third e) : False := by
  have := M.one_terminal t one rigid
  have := A.threshold
  omega

end Ledger

variable [Fintype V]

/-- At equality a parent cannot have two children charging its single
edge. A marked vertex has no such charge at all. -/
theorem tight_charge (paid bans d : ℕ)
    (eq : d = 3 * paid + 2 * min 2 bans)
    (slots : d + bans + (if paid = 0 then 0 else 1) ≤ 6) :
    paid ≤ 1 ∧ (0 < bans → paid = 0) ∧ bans ≤ 2 := by
  split at slots <;> omega

/-- If some outlet has spare capacity the global inequality is strict.
At equality every individual allowance is attained. -/
theorem tight_balance (F : Forest I V) (r : ℕ) (w : V → ℕ)
    (tree : (inside F).card + r ≤ Fintype.card I)
    (localBound : ∀ v, F.Out v → (F.branches v).card ≤ 3 * (paid F v).card + w v)
    (limit : ∑ v ∈ outside F, w v ≤ 4 * r) (v : V) (out : F.Out v) :
    (F.branches v).card = 3 * (paid F v).card + w v := by
  classical
  apply (localBound v out).antisymm
  by_contra! large
  -- Sum the strict inequality directly, including the case w v = 0.
  have a := sum_lt_sum (s := outside F)
    (fun y hy => localBound y (mem_filter.mp hy).2)
    ⟨v,mem_filter.mpr ⟨mem_univ _,out⟩,large⟩
  unfold Forest.branches paid at a
  erw [sum_add_distrib, ← mul_sum, sum_card_fiberwise_eq_card_filter univ (outside F) F.dst,
    sum_card_fiberwise_eq_card_filter (inside F) (outside F) (fun e => F.single e.1)] at a
  have b := card_filter_le (inside F) (fun e => F.single e.1 ∈ outside F)
  have c := card_filter_add_card_filter_not (s := univ) (fun e => F.dst e ∈ outside F)
  have eq : (univ.filter fun e => F.dst e ∉ outside F) = inside F := by
    ext e
    simp [inside,outside]
  rw [eq,card_univ,Fintype.card_prod,Fintype.card_fin] at c
  omega

/-- Outlets reached by a root take a full even bundle from it.
The root therefore cannot have precisely one child. -/
theorem parity (F : Forest I V) (i : I)
    (one : ∀ v, F.Out v → (paid F v).card ≤ 1)
    (out : F.Out (F.single i))
    (even : ∀ v, F.Out v → Even ((F.branches v).filter fun a => a.1 = i).card) :
    ∀ j, F.Out (F.dst (i,j)) := by
  classical
  let all := univ.filter fun a : I × Fin 4 => a.1 = i
  have size : all.card = 4 := by
    have eq : all = (univ : Finset (Fin 4)).image (fun j => (i,j)) := by
      ext ⟨k,j⟩
      simp [all,eq_comm]
    rw [eq,card_image_of_injective _ (by intro a b h; exact (Prod.mk.inj h).2)]
    simp
  have e : Even ((all.filter fun a => F.dst a ∈ outside F).card) := by
    erw [← sum_card_fiberwise_eq_card_filter all (outside F) F.dst]
    refine Finset.sum_induction _ Even (fun a b h k => ?_) ⟨0,rfl⟩ ?_
    · obtain ⟨u,hu⟩ := h
      obtain ⟨v,hv⟩ := k
      exact ⟨u+v,by omega⟩
    intro v hv
    have eq : (all.filter fun a => F.dst a = v) =
        ((F.branches v).filter fun a => a.1 = i) := by
      ext
      simp [all, Forest.branches,and_comm]
    rw [eq]
    exact even v (mem_filter.mp hv).2
  have le : (all.filter fun a => F.dst a ∉ outside F).card ≤ 1 := by
    apply le_trans _ (one _ out)
    apply card_le_card
    intro a ha
    obtain ⟨m,n⟩ := mem_filter.mp ha
    have eq := (mem_filter.mp m).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun h => n
      (mem_filter.mpr ⟨mem_univ _,h⟩)⟩,congrArg F.single eq⟩
  intro j
  by_contra n
  have nonempty : 0 < (all.filter fun a => F.dst a ∉ outside F).card := by
    apply card_pos.mpr
    exact ⟨(i,j),by simp [all,outside,n]⟩
  obtain ⟨k,hk⟩ := e
  have := card_filter_add_card_filter_not (s := all) (fun a => F.dst a ∈ outside F)
  omega

namespace Point
variable [Fintype E] (P : Point E L)

/-- Four doubled edges and two stationary bans leave no other
selector contact. If the remaining turn fails, all four edges
come from one owner and are active. -/
theorem tight_four (z : C) (n : P.darts.card = 4) (all : ∀ e, P.Dart e)
    (fail : ¬ P.Clear z) :
    ∃ h, ∀ e, P.l e = h ∧ P.c e ≠ z := by
  classical
  have eq : P.darts = univ := by ext e; simp [darts,all]
  rw [eq] at n
  have live : P.Live z := by
    by_contra no
    have sub : univ ⊆ univ.filter fun e => P.c e = z := fun e _ =>
      mem_filter.mpr ⟨mem_univ _,by_contra fun ne =>
        no ⟨e,mem_filter.mpr ⟨mem_univ _,ne⟩,all e⟩⟩
    have := (card_le_card sub).trans (P.cap z)
    split at this <;> omega
  have free : ∀ h, ¬ P.Covers z h := by
    intro h hit
    obtain ⟨e,_,pe⟩ := hit 0
    exact (all e).2 pe
  have large : ∃ h, 3 < (P.onLabel z h).card := by
    by_contra! no
    exact fail ⟨live,free,no⟩
  obtain ⟨h,large⟩ := large
  have full := eq_of_subset_of_card_le (subset_univ (P.onLabel z h)) (by omega)
  refine ⟨h,?_⟩
  intro e
  have m : e ∈ P.onLabel z h := full.symm ▸ mem_univ e
  exact ⟨(mem_filter.mp m).2,(mem_filter.mp (mem_filter.mp m).1).2⟩

/-- Two doubled edges from a root at a one-ban nonterminal.
They both read 2. A failed clear test needs a 1 on the single
port, necessarily on the sixth edge if the root reads 0. -/
theorem sixth (h : L) (n : P.darts.card = 2)
    (pair : ∀ e ∈ P.darts, P.l e = h ∧ P.c e = 2)
    (fail : ¬ P.Clear 0) :
    ∃ f, P.l f = h ∧ P.p f = 0 ∧ P.c f = 1 := by
  classical
  have eq : P.darts = univ.filter fun e => P.c e = 2 :=
    eq_of_subset_of_card_le (fun e m => mem_filter.mpr ⟨mem_univ _,(pair e m).2⟩)
      ((P.cap 2).trans (by simp [n]))
  obtain ⟨u,du⟩ := card_pos.mp (show 0 < P.darts.card by omega)
  have used : P.used h := (pair u du).1 ▸ (mem_filter.mp du).2.1
  have live : P.Live 0 :=
    ⟨u,mem_filter.mpr ⟨mem_univ _,by rw [(pair u du).2]; decide⟩,(mem_filter.mp du).2⟩
  have other (k) (ne : k ≠ h) : (P.onLabel 0 k).card ≤ 2 := by
    apply le_trans _ (show (univ.filter fun e => P.c e = 1).card ≤ 2 from P.cap 1)
    apply card_le_card
    intro e he
    obtain ⟨a,l⟩ := mem_filter.mp he
    have z := (mem_filter.mp a).2
    have b : P.c e ≠ 2 := fun c => ne (l.symm.trans (pair e (by
      rw [eq]; exact mem_filter.mpr ⟨mem_univ _,c⟩)).1)
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  by_contra! no
  have only (e) (a : e ∈ P.onLabel 0 h) : e ∈ P.darts := by
    obtain ⟨m,l⟩ := mem_filter.mp a
    have nz := (mem_filter.mp m).2
    refine mem_filter.mpr ⟨mem_univ _,l.symm ▸ used,?_⟩
    intro p
    have c := no e l p
    have d : e ∈ P.darts := by rw [eq]; exact mem_filter.mpr ⟨mem_univ _,by omega⟩
    exact (mem_filter.mp d).2.2 p
  have small (k) : (P.onLabel 0 k).card ≤ 2 := by
    by_cases kh : k = h
    · subst k
      exact (card_le_card (show P.onLabel 0 h ⊆ P.darts from fun e m => only e m)).trans n.le
    exact other k kh
  apply fail
  refine ⟨live,?_,fun k => (small k).trans (by decide)⟩
  exact fun k hit => by have := P.covers_three hit; have := small k; omega

end Point

/-- Two different doubled colors of one root would require two
different colors on the same sixth edge. -/
theorem opposite (r x y q : C) (rx : r ≠ x) (ry : r ≠ y) (xy : x ≠ y)
    (qr : q ≠ r) (qx : q ≠ x) (qy : q ≠ y) : False := by
  revert r x y q
  decide

/-- Sufficient local data to exclude equality. In a forest without
children, a light outlet forces the color of the sixth edge. A heavy
outlet uses all four doubled edges of a root and has two stationary
pairs of its incoming color. -/
structure Geometry (F : Forest I V) (M : Marks V R) where
  root : I → Prop
  origin : root F.root
  marked : ∀ v, 0 < (M.bans v).card → F.Out v
  outgoing : ∀ i, root i → F.Out (F.single i)
  bundles : ∀ i, root i → ∀ v, F.Out v →
    Even ((F.branches v).filter fun a => a.1 = i).card
  rooted : (∀ i, root i → ∀ j, F.Out (F.dst (i,j))) → ∀ i, root i
  color : I → C
  unique : ∀ i j, root i → root j → color i = color j → i = j
  edge : I → Fin 4 → C
  double : ∀ i j, color i ≠ edge i j
  both : ∀ i, ∃ a b, edge i a ≠ edge i b
  sixth : I → C
  light : (∀ i, root i) → ∀ i a, (M.bans (F.dst (i,a))).card < 2 →
    sixth i ≠ color i ∧ sixth i ≠ edge i a
  heavy : (∀ i, root i) → ∀ i a, 2 ≤ (M.bans (F.dst (i,a))).card →
    (∀ b, F.dst (i,a) = F.dst (i,b)) ∧
    ∀ e, M.endAt e (F.dst (i,a)) → M.pair e = color i

def Exact (F : Forest I V) (M : Marks V R) :=
  ∀ v, F.Out v → (F.branches v).card = 3 * (paid F v).card + 2 * min 2 (M.bans v).card

theorem Geometry.impossible {F : Forest I V} {M : Marks V R} (G : Geometry F M)
    (eq : Exact F M) (one : ∀ v, F.Out v → (paid F v).card ≤ 1) : False := by
  have leaves := fun i h => parity F i one (G.outgoing i h) (G.bundles i h)
  have roots := G.rooted leaves
  have full (i) : ∃ a, 2 ≤ (M.bans (F.dst (i,a))).card := by
    by_contra! small
    obtain ⟨a,b,ne⟩ := G.both i
    obtain ⟨r,x⟩ := G.light roots i a (small a)
    exact opposite _ _ _ _ (G.double i a) (G.double i b) ne r x (G.light roots i b (small b)).2
  have readAt (i a e) (u : M.endAt e (F.dst (i,a))) : M.pair e = G.color i := by
    obtain ⟨b,h⟩ := full i
    obtain ⟨same,hit⟩ := G.heavy roots i b h
    exact hit e (by rwa [same a])
  obtain ⟨a,h⟩ := full F.root
  obtain ⟨_,m⟩ := card_pos.mp (show 0 < (M.bans (F.dst (F.root,a))).card by omega)
  obtain ⟨e,he,_⟩ := mem_image.mp m
  have u := (mem_filter.mp he).2
  have other : ∃ w, w ≠ F.dst (F.root,a) ∧ M.endAt e w := by
    rcases u with l|r
    · exact ⟨M.right e,fun g => M.distinct e (l.trans g.symm),.inr rfl⟩
    · exact ⟨M.left e,fun g => M.distinct e (g.trans r.symm),.inl rfl⟩
  obtain ⟨w,nw,atw⟩ := other
  have pos : 0 < (M.bans w).card := card_pos.mpr
    ⟨_,mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,atw⟩,rfl⟩⟩
  have out := G.marked w pos
  have b := eq w out
  obtain ⟨⟨j,k⟩,m⟩ := card_pos.mp (show 0 < (F.branches w).card by omega)
  have atj : F.dst (j,k) = w := (mem_filter.mp m).2
  have same := G.unique _ _ G.origin (roots j)
    ((readAt _ _ _ u).symm.trans (readAt j k e (by rwa [atj])))
  subst j
  exact nw (atj.symm.trans ((G.heavy roots F.root a h).1 k).symm)

/-- The alternative before applying the local equality tests.
No hypotheses on the placement of the marks beyond the ledger. -/
theorem strict_or_exact {F : Forest I V} {M : Marks V R} {t : C → V} (A : Ledger F M t) :
    (2 * (3 - (M.affected t).card) < ∑ v ∈ outside F, min 2 (M.bans v).card ∧
      4 ≤ Fintype.card R + (M.affected t).card) ∨ Exact F M := by
  by_cases lt : 2 * (3 - (M.affected t).card) < ∑ v ∈ outside F, min 2 (M.bans v).card
  · have cost := M.budget (outside F)
    rw [← mul_sum] at cost
    exact .inl ⟨lt,by omega⟩
  right
  apply tight_balance F _ _ A.roots
  · intro v hv
    have := A.zero v hv
    have := A.one v hv
    have := A.many v hv
    omega
  · rw [← mul_sum]
    omega

end TripleBoundary

#print axioms TripleBoundary.zero_case
#print axioms TripleBoundary.one_case
#print axioms TripleBoundary.Ledger.weight
#print axioms TripleBoundary.Ledger.one_row
#print axioms TripleBoundary.Ledger.two_rows
#print axioms TripleBoundary.delayed
#print axioms TripleBoundary.side
#print axioms TripleBoundary.forbidden
#print axioms TripleBoundary.together
#print axioms TripleBoundary.terminal_color
#print axioms TripleBoundary.Point.tight_terminal
#print axioms TripleBoundary.Point.tight_other
#print axioms TripleBoundary.tight_balance
#print axioms TripleBoundary.parity
#print axioms TripleBoundary.Point.tight_four
#print axioms TripleBoundary.Point.sixth
#print axioms TripleBoundary.Geometry.impossible
#print axioms TripleBoundary.strict_or_exact

namespace TripleBoundary
open Finset
open scoped Classical
local notation "C" => Fin 3

/-- If every effective ban uses the terminal's own color on the pair,
there is at most one such row. With one, the other turn needs three
active selector incidences but the pair and the defect leave two.
With none, both turns need the full five-edge pattern. -/
theorem assign (effective allRows selectorEdges activeEdges : ℕ)
    (marked : 1 ≤ allRows) (capacity : selectorEdges + allRows ≤ 5)
    (none : effective = 0 → 5 ≤ selectorEdges)
    (one : effective = 1 → 3 ≤ activeEdges ∧ activeEdges + 2 ≤ 4)
    (own : effective ≤ 1) : False := by omega

/-- A row assigned to a terminal must omit its color and hence
cannot be assigned twice. -/
theorem Marks.inject {V R : Type} [Fintype R] (M : Marks V R) (t : C → V)
    (choice : ∀ i ∈ M.affected t, ∃ e, M.endAt e (t i) ∧ i ≠ M.pair e ∧ i ≠ M.third e) :
    (M.affected t).card ≤ Fintype.card R := by
  classical
  let T := ↥(M.affected t)
  choose f hf using (fun i : T => choice i.val i.property)
  have inj : Function.Injective f := by
    intro i j eq
    apply Subtype.ext
    obtain ⟨_,a,b⟩ := hf i
    obtain ⟨_,c,d⟩ := hf j
    rw [eq] at a b
    have := M.mixed (f j)
    omega
  simpa [T] using Fintype.card_le_of_injective f inj

end TripleBoundary

#print axioms TripleBoundary.Marks.inject
#print axioms TripleBoundary.assign
