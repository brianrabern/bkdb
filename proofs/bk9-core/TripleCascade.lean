import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-! A second exchange at a neighbor of a terminal. See docs/TRIANGLE_CASCADE.md. -/
namespace TripleCascade
open Finset
open scoped Classical
local notation "C" => Fin 3
variable {E L : Type}

/-- Local coordinates at one of the four doubled rows of a terminal.
The terminal reads 0. The selected row reads 1 and uses guard port 1.
The other doubled port is 2. Edges retain their identities. -/
structure View (E L : Type) where
  c : E → C
  p : E → C
  l : E → L
  g : L
  t : E → Prop
  d : E → Prop
  a : E
  entry : d a ∧ t a ∧ c a = 1 ∧ p a = 1
  root : ∀ e, t e → l e = g
  double : ∀ e, l e = g → p e ≠ 0 → t e ∧ c e ≠ 0
  second : ∀ e f, l e = g → p e = 2 → c e = 2 → l f = g → p f = 2 → c f = 2 → e = f
  unique : ∀ e, l e = g → p e = 1 → c e = 1 → e = a
  cap : ∀ e f k, d e → d f → d k → c e = c f → c e = c k →
    e ≠ f → k = e ∨ k = f

namespace View
variable (B : View E L)

/-- A simultaneous turn fixing z. The selector port receiving z
is arbitrary. Only a crossing row can fail. -/
def Stuck (z : C) := ∀ pick : L → C, ∃ e,
  (B.t e ↔ ¬ B.d e) ∧ B.c e ≠ z ∧ B.p e = pick (B.l e)

abbrev good (x y s : C) := x = y ∨ x = s ∨ y = s
def turn (x : C) : C := if x = 0 then 1 else if x = 1 then 0 else 2
def first (x : C) : C := if x = 1 then 2 else if x = 2 then 1 else 0

/-- Each end is read at its original color unless it moves. If
both flags are true the row joins the two moving vertices. -/
noncomputable def after (e : E) (f h : C → C) (s : L → C → C) :=
  good (if B.t e then f (B.c e) else B.c e)
       (if B.d e then h (B.c e) else B.c e) (s (B.l e) (B.p e))

/-- Necessary tests for a trap. Both simultaneous swaps are blocked,
and no selector assignment allows D to move first and T second. -/
def Locked := B.Stuck 2 ∧ B.Stuck 1 ∧
  ¬ ∃ s : L → C → C, (∀ l, Function.Bijective (s l)) ∧
    (∀ e, B.after e id first s) ∧ (∀ e, B.after e turn first s)

def Hit (z : C) (h : L) := ∀ i : C, ∃ e,
  B.d e ∧ B.l e = h ∧ B.p e = i ∧ B.c e ≠ z

theorem force {z i : C} (trap : B.Stuck z)
    (clear : ∀ e, B.l e = B.g → B.p e = i → B.c e ≠ z → (B.t e ↔ B.d e)) :
    ∃ h, h ≠ B.g ∧ B.Hit z h := by
  classical
  by_contra! no
  have free : ∀ h, ∃ j, (h = B.g → j = i) ∧
      (h ≠ B.g → ∀ e, B.d e → B.l e = h → B.p e = j → B.c e = z) := by
    intro h
    by_cases eq : h = B.g
    · exact ⟨i,fun _ => rfl,fun n => (n eq).elim⟩
    have n := no h eq
    unfold Hit at n
    push Not at n
    obtain ⟨j,hj⟩ := n
    exact ⟨j,fun a => (eq a).elim,fun _ => hj⟩
  choose pick hp using free
  obtain ⟨e,cr,n,pe⟩ := trap pick
  by_cases g : B.l e = B.g
  · have := clear e g (pe.trans ((hp _).1 g)) n
    tauto
  · have nt : ¬ B.t e := fun a => g (B.root e a)
    exact n ((hp _).2 g e (by tauto) rfl pe)

def At (h : L) (x : C) (e : E) := B.d e ∧ B.l e = h ∧ B.c e = x
def Two (h : L) (x : C) := ∃ e f, B.At h x e ∧ B.At h x f ∧ e ≠ f

/-- An incoming x edge leaves room for one x and two y edges.
A blocker on the other three ports must use exactly these colors. -/
theorem fill {x y z : C} {a : E} {h : L} (da : B.d a) (ga : B.l a = B.g)
    (ca : B.c a = x) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (ne : h ≠ B.g) (hit : B.Hit z h) : (∃ e, B.At h x e) ∧ B.Two h y := by
  choose f df lf pf cf using hit
  have inj : Function.Injective f := fun i j eq =>
    (pf i).symm.trans ((congrArg B.p eq).trans (pf j))
  have other (i) (n : B.c (f i) ≠ x) : B.c (f i) = y := by
    have := cf i
    omega
  have ex : ∃ i, B.c (f i) = x := by
    by_contra! allY
    have all := fun i => other i (allY i)
    have := B.cap _ _ _ (df 0) (df 1) (df 2) ((all 0).trans (all 1).symm)
      ((all 0).trans (all 2).symm) (inj.ne (by decide))
    rcases this with e|e <;> have := inj e <;> contradiction
  obtain ⟨i,ci⟩ := ex
  have na (j) : f j ≠ a := fun eq => ne ((lf j).symm.trans (eq.symm ▸ ga : B.l (f j) = B.g))
  have rest (j) (n : j ≠ i) : B.At h y (f j) := by
    refine ⟨df j,lf j,other j fun e => ?_⟩
    exact (B.cap _ _ _ (df i) da (df j) (ci.trans ca.symm) (ci.trans e.symm)
      (na i)).elim (inj.ne n) (na j)
  have : ∃ j k : C, j ≠ i ∧ k ≠ i ∧ j ≠ k := (by decide : ∀ r : C, ∃ j k : C, j ≠ r ∧ k ≠ r ∧ j ≠ k) i
  obtain ⟨j,k,n,m,w⟩ := this
  exact ⟨⟨_,df i,lf i,ci⟩,_,_,rest j n,rest k m,inj.ne w⟩

theorem single {h : L} {e f : E} {x : C} (ne : h ≠ B.g)
    (a : B.At h x f) (de : B.d e) (ge : B.l e = B.g) (ce : B.c e = x)
    {k : E} (dk : B.d k) (ck : B.c k = x) : k = e ∨ B.l k = h := by
  have := B.cap _ _ _ de a.1 dk (ce.trans a.2.2.symm) (ce.trans ck.symm)
    (by intro eq; exact ne (a.2.1.symm.trans (eq ▸ ge)))
  rcases this with eq | eq
  · exact .inl eq
  · exact .inr (eq.symm ▸ a.2.1)

theorem sync (lock : B.Locked) :
    ∃ h, h ≠ B.g ∧ (∃ e, B.At h 1 e) ∧ B.Two h 0 := by
  obtain ⟨da,ta,ca,_⟩ := B.entry
  have cl : ∀ e, B.l e = B.g → B.p e = 1 → B.c e ≠ 2 → (B.t e ↔ B.d e) := by
    intro e g p n
    have := (B.double e g (by omega)).2
    rw [B.unique e g p (by omega)]
    exact iff_of_true ta da
  obtain ⟨h,ne,hit⟩ := B.force lock.1 cl
  exact ⟨h,ne,B.fill (y := 0) da (B.root _ ta) ca (by decide) (by decide) (by decide) ne hit⟩



/-- Even an arbitrary sixth row on port 0 cannot block both choices
of where to put color 0. If it could, use the other doubled row. -/
theorem spare (lock : B.Locked) : ∃ q : C, q ≠ 1 ∧
    ∀ e, B.d e → B.l e = B.g → B.p e = q → B.c e = 0 := by
  obtain ⟨h,ne,⟨f,hf⟩,_⟩ := B.sync lock
  obtain ⟨da,ta,ca,pa⟩ := B.entry
  have two (e) (de : B.d e) (ge : B.l e = B.g) (p : B.p e ≠ 1) (c : B.c e ≠ 0) :
      B.c e = 2 := by
    by_contra n
    rcases B.single ne hf da (B.root _ ta) ca de (by omega) with eq|eq
    · exact p (eq.symm ▸ pa)
    · exact ne (eq.symm.trans ge)
  by_contra! bad
  obtain ⟨u,du,gu,pu,cu⟩ := bad 0 (by decide)
  obtain ⟨v,dv,gv,pv,cv⟩ := bad 2 (by decide)
  have u2 := two u du gu (by omega) cu
  have v2 := two v dv gv (by omega) cv
  have cl : ∀ e, B.l e = B.g → B.p e = 2 → B.c e ≠ 1 → (B.t e ↔ B.d e) := by
    intro e g p n
    obtain ⟨te,nz⟩ := B.double e g (by omega)
    have eq := B.second e v g p (by omega) gv pv v2
    exact iff_of_true te (eq.symm ▸ dv)
  obtain ⟨k,nk,hit⟩ := B.force lock.2.1 cl
  obtain ⟨⟨b,hb⟩,_⟩ := B.fill (y := 0) dv gv v2 (by decide) (by decide) (by decide) nk hit
  rcases B.single nk hb dv gv v2 du u2 with eq|eq
  · rw [eq] at pu
    omega
  · exact nk (eq.symm.trans gu)

def perm (q p : C) : C := if p = q then 0 else if p = 1 then 2 else 1
def put (q p : C) : C := if p = q then 0 else if p = 0 then q else p

private theorem perms (q : C) : (q ≠ 1 → Function.Bijective (perm q)) ∧
    Function.Bijective (put q) := by
  unfold Function.Bijective Function.Injective Function.Surjective
  revert q
  decide

private theorem checkGuard (c p q : C) (t d : Bool) :
    q ≠ 1 → (d → p = q → c = 0) → (d → c = 1 → p = 1) →
    (p = 1 → c ≠ 0) → (p = 1 → c = 1 → d) →
    good c (if d then first c else c) (perm q p) ∧
    good (if t then turn c else c) (if d then first c else c) (perm q p) := by
  revert c p q t d
  decide

private theorem checkOther (c p q : C) (d : Bool) (ok : d → p = q → c = 0) :
    good c (if d then first c else c) (put q p) := by
  revert c p q d
  decide

theorem alternate (lock : B.Locked) : ∃ k, k ≠ B.g ∧ B.Hit 0 k := by
  classical
  obtain ⟨q,nq,clear⟩ := B.spare lock
  obtain ⟨h,ne,⟨f,hf⟩,_⟩ := B.sync lock
  obtain ⟨da,ta,ca,pa⟩ := B.entry
  by_contra! no
  have free : ∀ k, ∃ j, k ≠ B.g → ∀ e, B.d e → B.l e = k → B.p e = j → B.c e = 0 := by
    intro k
    by_cases eq : k = B.g
    · exact ⟨0,fun n => (n eq).elim⟩
    have n := no k eq
    unfold Hit at n
    push Not at n
    obtain ⟨j,hj⟩ := n
    exact ⟨j,fun _ => hj⟩
  choose j hj using free
  let s (l : L) := if l = B.g then perm q else put (j l)
  have ok (e) : B.after e id first s ∧ B.after e turn first s := by
    by_cases g : B.l e = B.g
    · have chk := checkGuard (B.c e) (B.p e) q (decide (B.t e)) (decide (B.d e)) nq
      simp only [decide_eq_true_eq] at chk
      simp only [after, id, ite_self, s, g]
      apply chk (fun de => clear e de g)
      · intro de c
        rcases B.single ne hf da (B.root _ ta) ca de c with eq|eq
        · exact eq.symm ▸ pa
        · exact (ne (eq.symm.trans g)).elim
      · exact fun p => (B.double e g (by omega)).2
      · exact fun p c => (B.unique e g p c).symm ▸ da
    · have nt : ¬ B.t e := fun a => g (B.root e a)
      have chk := checkOther (B.c e) (B.p e) (j (B.l e)) (decide (B.d e))
      simp only [decide_eq_true_eq] at chk
      have a := chk (fun de => hj _ g e de rfl)
      simp only [after, nt, s, g]
      exact ⟨a,a⟩
  apply lock.2.2
  refine ⟨s,?_,fun e => (ok e).1,fun e => (ok e).2⟩
  intro l
  unfold s
  split
  · exact (perms q).1 nq
  · exact (perms _).2

theorem crowded (lock : B.Locked) {e : E} (de : B.d e) (ge : B.l e = B.g)
    (ce : B.c e = 1) : e = B.a := by
  obtain ⟨h,ne,⟨f,hf⟩,_⟩ := B.sync lock
  obtain ⟨da,ta,ca,_⟩ := B.entry
  exact (B.single ne hf da (B.root _ ta) ca de ce).resolve_right
    (fun a => ne (a.symm.trans ge))

/-- Both trials must use the unique remaining 1, hence the same selector. -/
theorem cascade (lock : B.Locked) :
    ∃ h, h ≠ B.g ∧ B.Two h 0 ∧ (∃ b, B.At h 1 b) ∧ B.Two h 2 ∧
      ∀ e, B.d e → e ≠ B.a → B.l e = h := by
  obtain ⟨h,ne,⟨f,hf⟩,u,v,hu,hv,uv⟩ := B.sync lock
  obtain ⟨k,nk,hit⟩ := B.alternate lock
  obtain ⟨da,ta,ca,_⟩ := B.entry
  obtain ⟨⟨b,hb⟩,w,r,hw,hr,wr⟩ := B.fill (y := 2) da (B.root _ ta)
    ca (by decide) (by decide) (by decide) nk hit
  have eq := B.single ne hf da (B.root _ ta) ca hb.1 hb.2.2
  have kh : k = h := hb.2.1.symm.trans (eq.resolve_left
    (fun e => nk (hb.2.1.symm.trans (e.symm ▸ B.root _ ta))))
  subst k
  refine ⟨h,ne,⟨u,v,hu,hv,uv⟩,⟨f,hf⟩,⟨w,r,hw,hr,wr⟩,?_⟩
  intro e de na
  have cover {x : C} {m n : E} (hm : B.At h x m) (hn : B.At h x n)
      (mn : m ≠ n) (c : B.c e = x) : B.l e = h := by
    rcases B.cap _ _ _ hm.1 hn.1 de (hm.2.2.trans hn.2.2.symm)
      (hm.2.2.trans c.symm) mn with a|a
    · exact a.symm ▸ hm.2.1
    · exact a.symm ▸ hn.2.1
  by_cases c : B.c e = 1
  · exact (B.single ne hf da (B.root _ ta) ca de c).resolve_left na
  by_cases z : B.c e = 0
  · exact cover hu hv uv z
  exact cover hw hr wr (by omega)

theorem five (lock : B.Locked) :
    ∃ h, h ≠ B.g ∧ (∀ e, B.d e → e ≠ B.a → B.l e = h) ∧
      (∀ c, ∃ e, B.At h c e) ∧ ∃ S : Finset E, S.card = 5 ∧
        ∀ e ∈ S, B.d e ∧ B.l e = h := by
  classical
  obtain ⟨h,ne,⟨u,v,hu,hv,uv⟩,⟨f,hf⟩,⟨w,r,hw,hr,wr⟩,rest⟩ := B.cascade lock
  refine ⟨h,ne,rest,?_,{u,v,f,w,r},?_,?_⟩
  · intro c
    fin_cases c
    · exact ⟨u,hu⟩
    · exact ⟨f,hf⟩
    · exact ⟨w,hw⟩
  · have diff {x y : C} {i j : E} (a : B.At h x i) (b : B.At h y j) (n : x ≠ y) :
        i ≠ j := fun e => n (a.2.2.symm.trans ((congrArg B.c e).trans b.2.2))
    simp [uv, wr, diff hu hf (by decide), diff hu hw (by decide), diff hu hr (by decide),
      diff hv hf (by decide), diff hv hw (by decide), diff hv hr (by decide),
      diff hf hw (by decide), diff hf hr (by decide)]
  · intro e he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl|rfl|rfl|rfl|rfl
    · exact ⟨hu.1,hu.2.1⟩
    · exact ⟨hv.1,hv.2.1⟩
    · exact ⟨hf.1,hf.2.1⟩
    · exact ⟨hw.1,hw.2.1⟩
    · exact ⟨hr.1,hr.2.1⟩
end View


/-- One normalized view per doubled row. They share the original
row names, selector names, endpoints and colors up to renaming.
The four doubled rows of a guard use two colors. At most two
of its rows are outside the family. No distinctness of the far
vertices is assumed. -/
structure Family (I V E L : Type) where
  b : I → View E L
  v : I → V
  ends : E → Finset V
  edge : ∀ e, (ends e).card ≤ 2
  label : E → L
  color : E → C
  lab : ∀ i e, (b i).l e = label e
  same : ∀ i e f, (b i).c e = (b i).c f ↔ color e = color f
  touch : ∀ i e, (b i).d e ↔ v i ∈ ends e
  distinct : Function.Injective (fun i => (b i).a)
  far : ∀ i j, (b i).d (b j).a → v i = v j
  missing : ∀ i, ∃ c, ∀ j, (b j).g = (b i).g → color (b j).a ≠ c
  rest : ∀ i, ∃ R : Finset E, R.card ≤ 2 ∧
    ∀ e, label e = (b i).g → (¬ ∃ j, (b j).a = e) → e ∈ R

namespace Family
variable {I V : Type} (F : Family I V E L)

def Trap := ∀ i, (F.b i).Locked
def Extra (l : L) := (∀ i, l ≠ (F.b i).g) ∧ ∀ c, ∃ e, F.label e = l ∧ F.color e = c

theorem entry (i : I) : F.label (F.b i).a = (F.b i).g :=
  (F.lab i _).symm.trans ((F.b i).root _ (F.b i).entry.2.1)

/-- At most two doubled edges of a given terminal can meet the
same far vertex. Its guard has at most two other edges. -/
theorem few (lock : F.Trap) (i j : I) (S : Finset E)
    (rows : ∀ e ∈ S, (F.b i).d e ∧ F.label e = (F.b j).g) : S.card ≤ 4 := by
  classical
  obtain ⟨c,miss⟩ := F.missing j
  obtain ⟨R,bound,rest⟩ := F.rest j
  let corner (e : E) := ∃ k, (F.b k).a = e
  have small : (S.filter corner).card ≤ (univ.erase c).card := by
    apply card_le_card_of_injOn F.color
    · intro e he
      obtain ⟨es,k,rfl⟩ := mem_filter.mp he
      exact mem_erase.mpr ⟨miss k ((F.entry k).symm.trans (rows _ es).2),mem_univ _⟩
    · intro e he f hf eq
      obtain ⟨es,k,rfl⟩ := mem_filter.mp he
      obtain ⟨fs,_⟩ := mem_filter.mp hf
      have ik := F.far i k (rows _ es).1
      have dk := (F.touch k f).mpr (ik ▸ (F.touch i f).mp (rows f fs).1)
      exact ((F.b k).crowded (lock k) dk
        ((F.lab k f).trans ((rows f fs).2.trans ((rows _ es).2.symm.trans (F.entry k))))
        (((F.same k _ _).mpr eq.symm).trans (F.b k).entry.2.2.1)).symm
  have small' : (S.filter (fun e => ¬ corner e)).card ≤ R.card := by
    apply card_le_card
    intro e he
    obtain ⟨es,n⟩ := mem_filter.mp he
    exact rest e (rows _ es).2 n
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at small
  have := card_filter_add_card_filter_not (s := S) corner
  omega

/-- Neither a terminal guard nor a repeated far vertex can pay for the five. -/
theorem bundle (lock : F.Trap) (i : I) : ∃ h, F.Extra h ∧ (∀ e, (F.b i).d e → e ≠ (F.b i).a → F.label e = h) ∧
    ∃ S : Finset E, S.card = 5 ∧ (∀ e ∈ S, (F.b i).d e ∧ F.label e = h) ∧
    (∀ j, F.v i = F.v j → i = j) := by
  classical
  obtain ⟨h,_,only,all,S,sz,rows⟩ := (F.b i).five (lock i)
  have foreign (j) : h ≠ (F.b j).g := by
    intro eq
    have := F.few lock i j S fun e he =>
      ⟨(rows e he).1,(F.lab i e).symm.trans ((rows e he).2.trans eq)⟩
    omega
  have palette : ∀ c, ∃ e, F.label e = h ∧ F.color e = c := by
    choose f hf using all
    have inj : Function.Injective (fun c => F.color (f c)) :=
      fun a b eq => (hf a).2.2.symm.trans (((F.same i _ _).mpr eq).trans (hf b).2.2)
    intro c
    obtain ⟨a,ha⟩ := (Finite.surjective_of_injective inj) c
    exact ⟨f a,(F.lab i _).symm.trans (hf a).2.1,ha⟩
  refine ⟨h,⟨foreign,palette⟩,fun e d n => (F.lab i e).symm.trans (only e d n),S,sz,?_,?_⟩
  · intro e he
    have eq := (F.lab i e).symm.trans (rows e he).2
    exact ⟨(rows e he).1,eq⟩
  · intro j eq
    by_contra ne
    have dj := (F.touch j _).mp (F.b j).entry.1
    rw [← eq] at dj
    have lab := only _ ((F.touch i _).mpr dj) (F.distinct.ne (Ne.symm ne))
    exact foreign j (lab.symm.trans ((F.lab i _).trans (F.entry j)))

section Counting
variable [Fintype I]

/-- Count the (row, far vertex) incidences without conflating parallel rows. -/
theorem bill (lock : F.Trap) (R : Finset E)
    (cover : ∀ e, F.Extra (F.label e) → e ∈ R) :
    Fintype.card I * 5 ≤ R.card * 2 := by
  classical
  choose h ex _ S size rows fresh using F.bundle lock
  let f : (Σ _ : I, E) → (Σ _ : E, V) := fun a => ⟨a.2,F.v a.1⟩
  have bound : (univ.sigma (fun i => S i)).card ≤
      (R.sigma (fun e => F.ends e)).card := by
    apply card_le_card_of_injOn f
    · rintro ⟨i,e⟩ he
      have a := rows i e (mem_sigma.mp he).2
      exact mem_sigma.mpr ⟨cover e (a.2.symm ▸ ex i),(F.touch i _).mp a.1⟩
    · rintro ⟨i,e⟩ _ ⟨j,d⟩ _ eq
      have a : e = d := congrArg Sigma.fst eq
      have b : F.v i = F.v j := congrArg (fun k : (Σ _ : E, V) => k.2) eq
      have := fresh i j b
      subst j d
      rfl
  rw [card_sigma,card_sigma] at bound
  simp only [size, sum_const, card_univ] at bound
  exact bound.trans (sum_le_card_nsmul R _ 2 (fun e _ => F.edge e))

theorem five_extras (lock : F.Trap) (n : Fintype.card I = 12)
    (X : Finset L) (cover : ∀ l, F.Extra l → l ∈ X)
    (rows : L → Finset E) (mem : ∀ e, e ∈ rows (F.label e))
    (six : ∀ l ∈ X, (rows l).card ≤ 6) : 5 ≤ X.card := by
  classical
  have bill := F.bill lock (X.biUnion rows) (fun e ex =>
    mem_biUnion.mpr ⟨F.label e,cover _ ex,mem e⟩)
  have := card_biUnion_le_card_mul X rows 6 six
  omega


end Counting

/-- The cut around the first terminal and the two far vertices.
Choose port 1 at the terminal guard. Row a is internal. -/
def Blocked := ∀ i j : I, i ≠ j → ∀ pick : L → C, pick (F.b i).g = 1 →
  ∃ e, ((F.b i).t e ∨ (F.b i).d e ∨ (F.b j).d e) ∧
    e ≠ (F.b i).a ∧ ¬ ((F.b i).d e ∧ (F.b j).d e) ∧
    (F.b i).c e ≠ 2 ∧ (F.b i).p e = pick (F.label e)

/-- A selector cannot occur at both far vertices on five rows each.
At least four rows are shared, so one port is exhausted internally. -/
theorem separate (more : F.Blocked) (i j : I) (ij : i ≠ j) (h : L)
    (foreign : ∀ k, h ≠ (F.b k).g)
    (left : ∀ e, (F.b i).d e → e ≠ (F.b i).a → F.label e = h)
    (right : ∀ e, (F.b j).d e → e ≠ (F.b j).a → F.label e = h)
    (S T : Finset E) (s : S.card = 5) (t : T.card = 5)
    (ds : ∀ e ∈ S, (F.b i).d e ∧ F.label e = h)
    (dt : ∀ e ∈ T, (F.b j).d e ∧ F.label e = h)
    (six : ∀ U : Finset E, (∀ e ∈ U, F.label e = h) → U.card ≤ 6)
    (port : ∀ e f k, F.label e = h → F.label f = h → F.label k = h →
      (F.b i).p e = (F.b i).p f → (F.b i).p e = (F.b i).p k → e ≠ f →
        k = e ∨ k = f) : False := by
  classical
  have union := six (S ∪ T) fun e he => (mem_union.mp he).elim
    (fun a => (ds _ a).2) (fun a => (dt _ a).2)
  have four := card_union_add_card_inter S T
  have dup : ∃ e ∈ S ∩ T, ∃ f ∈ S ∩ T, e ≠ f ∧ (F.b i).p e = (F.b i).p f := by
    by_contra! no
    have bound : (S ∩ T).card ≤ (univ : Finset C).card := by
      apply card_le_card_of_injOn (F.b i).p (fun _ _ => mem_univ _)
      exact fun e he f hf eq => by_contra fun ne => no e he f hf ne eq
    rw [card_univ,Fintype.card_fin] at bound
    omega
  obtain ⟨e,he,f,hf,ne,p⟩ := dup
  let pick (l : L) : C := if l = h then (F.b i).p e else if l = (F.b i).g then 1
    else if (F.b i).p (F.b j).a = 0 then 1 else 0
  obtain ⟨k,whereK,nk,cross,active,chosen⟩ := more i j ij pick (by simp [pick,(foreign i).symm])
  have avoid : F.label k ≠ (F.b i).g := by
    intro g
    have pk : (F.b i).p k = 1 := by simpa [pick,g,(foreign i).symm] using chosen
    have l := (F.lab i k).trans g
    have := ((F.b i).double k l (by omega)).2
    exact nk ((F.b i).unique k l pk (by omega))
  have lab : F.label k = h := by
    rcases whereK with a|a|a
    · exact (avoid ((F.lab i k).symm.trans ((F.b i).root k a))).elim
    · exact left k a nk
    · apply right k a
      rintro rfl
      rw [F.entry] at avoid
      simp only [pick, F.entry, (foreign j).symm, avoid, ite_false] at chosen
      split at chosen <;> omega
  have pk : (F.b i).p e = (F.b i).p k := by simpa [pick,lab] using chosen.symm
  have internal (r) (a : r ∈ S ∩ T) : (F.b i).d r ∧ (F.b j).d r :=
    ⟨(ds _ (mem_inter.mp a).1).1,(dt _ (mem_inter.mp a).2).1⟩
  apply cross
  rcases port e f k (ds _ (mem_inter.mp he).1).2 (ds _ (mem_inter.mp hf).1).2 lab p pk ne
    with rfl|rfl
  · exact internal _ he
  · exact internal _ hf


/-- One new three-color selector per doubled terminal row. -/
theorem distinct_extras (lock : F.Trap) (more : F.Blocked)
    (six : ∀ h, ∀ U : Finset E, (∀ e ∈ U, F.label e = h) → U.card ≤ 6)
    (port : ∀ i h e f k, F.label e = h → F.label f = h → F.label k = h →
      (F.b i).p e = (F.b i).p f → (F.b i).p e = (F.b i).p k → e ≠ f →
        k = e ∨ k = f) :
    ∃ h : I → L, Function.Injective h ∧ ∀ i, F.Extra (h i) ∧
      ∃ S : Finset E, S.card = 5 ∧ ∀ e ∈ S, F.label e = h i := by
  classical
  choose h ex other S size rows _ using F.bundle lock
  refine ⟨h,?_,fun i => ⟨ex i,S i,size i,fun e a => (rows i e a).2⟩⟩
  intro i j eq
  by_contra ij
  apply F.separate more i j ij (h i) (ex i).1 (other i) _ (S i) (S j)
    (size i) (size j) (rows i) _ (six _) (port i _)
  · rw [eq]
    exact other j
  · rw [eq]
    exact rows j

end Family

/-- Numerical corollary of two generations of demand deletions.
Each missing sixth use buys at least one further ordinary guard. -/
theorem count (missing ordinary background rows selectors stationary : ℕ)
    (guards : 24 + missing ≤ ordinary) (omitCount : 6 ≤ 2 * background)
    (rowCount : 15 * 6 + 6 * ordinary + 6 * background ≤ rows + missing)
    (selCount : 15 + ordinary + background ≤ selectors)
    (ends : 2 * rows + 3 ≤ 6 * stationary) :
    252 + 5 * missing ≤ rows ∧ 42 ≤ selectors ∧ 85 ≤ stationary ∧
    127 ≤ selectors + stationary := by omega

end TripleCascade

#print axioms TripleCascade.Family.five_extras
#print axioms TripleCascade.Family.distinct_extras
#print axioms TripleCascade.count
