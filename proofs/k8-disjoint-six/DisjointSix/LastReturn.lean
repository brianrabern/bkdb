import DisjointSix.Regularity
import DisjointSix.RowReduction
import DisjointSix.Motion

/-! ## MoonEnd.Final -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof.Walk
variable {V : Type} [DecidableEq V] {Q U A B C I J : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {x y z w h i j k l p q r t a b g : V} {P T : Fin 2 ↪ V}

theorem endgame [Fintype V] (h : Minimal4 E Q N) (l : LastStep E Q N) : False := by
  obtain ⟨P,T,x,A,B,s⟩ := seed h.1
  have finish {P T : Fin 2 ↪ V} (e : FinishAt E Q N P T) : False := by
    obtain ⟨U,B,o,k⟩ := e
    obtain ⟨a,b,r⟩ := Situated.groups h.1 o (k.resolve_left (l.clear h.1 o))
    obtain ⟨c,d,p,_⟩ := o.alternate
    exact l.count h.1 p r
  exact (l s).elim finish finish

end Moon.InnerProof.Walk

end

/-! ## MoonInner.Barrier -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof.Walk
variable {V : Type} [DecidableEq V] {Q A B C I : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {x y z h : V} {P T : Fin 2 ↪ V}

variable {J K L : Finset V} {a b : V}

def Mixed (E : Finset (Finset V)) (N : V → Finset V) (P : Fin 2 ↪ V) (U : Finset V) :=
  ∀ i, ∃ v ∈ mark E N P U, v ∈ N (P i)

structure Arrival (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V)
    (P : Fin 2 ↪ V) (h : V) (A : Finset V) : Prop where
  tight : Tight E Q N P (insert h A)
  first : Near E N P (insert h A) h
  miss : h ∉ A
  low : Low4 E Q N h

def Plain (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V)
    (P : Fin 2 ↪ V) (h : V) (A : Finset V) : Prop :=
  ¬ Mixed E N P (insert h A) ∧ (h ∈ onPins N P ∨ Ring E Q N P (insert h A))

/-- A closed set I may be entered only by one of the vertices in J.
    The extra condition is used for the initial walk only. -/
def Barrier (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V)
    (P : Fin 2 ↪ V) (d : Bool) (I J : Finset V) : Prop :=
  ∀ h A, Arrival E Q N P h A → (d = true → Plain E Q N P h A) →
    I ⊆ A → Shut E A I → (∃ v ∈ I, Near E N P (insert h A) v) → h ∈ J

variable {d : Bool}

theorem emptyBarrier : Barrier E Q N P d ∅ J := by
  rintro _ _ _ _ _ _ ⟨v,hv,_⟩
  exact (notMem_empty v hv).elim

theorem emptyShut : Shut E A ∅ := by
  rintro _ _ ⟨v,_,hv⟩
  exact (notMem_empty v hv).elim

theorem Barrier.relax (w : Barrier E Q N P d I J) (hj : J ⊆ L) : Barrier E Q N P d I L :=
  fun x A ar hp sub sh hit => hj (w x A ar hp sub sh hit)

theorem Shut.restrict (sh : Shut E A I) (_h : I ⊆ B) (hb : B ⊆ A) : Shut E B I := by
  intro e he
  exact sh e (mem_inside.mpr ⟨(mem_inside.mp he).1,(mem_inside.mp he).2.trans hb⟩)

theorem Shut.extend (sh : Shut E A I) (t : Tight E Q N P (insert h A))
    (hr : Near E N P (insert h A) h) (hd : Disjoint I (mark E N P (insert h A))) :
    Shut E (insert h A) I := by
  rintro e he ⟨v,hv,hI⟩
  have heh : h ∉ e := fun hm => disjoint_left.mp hd hI (t.closed he hm hr hv)
  exact sh e (mem_inside.mpr ⟨(mem_inside.mp he).1,fun x hx =>
    (mem_insert.mp ((mem_inside.mp he).2 hx)).resolve_left (fun eq => heh (eq ▸ hx))⟩) ⟨_,hv,hI⟩

theorem Shut.union (si : Shut E A I) (sj : Shut E A J) : Shut E A (I ∪ J) := by
  rintro e he ⟨v,hv,hm⟩
  rcases mem_union.mp hm with h|h
  · exact (si e he ⟨v,hv,h⟩).trans subset_union_left
  exact (sj e he ⟨v,hv,h⟩).trans subset_union_right

theorem Shut.inside (si : Shut E A I) (sj : Shut E B J) (ij : I ⊆ J) (ja : J ⊆ A) :
    Shut E B I := by
  rintro e he ⟨v,hv,hm⟩
  have eJ := sj e he ⟨v,hv,ij hm⟩
  exact si e (mem_inside.mpr ⟨(mem_inside.mp he).1,eJ.trans ja⟩) ⟨_,hv,hm⟩

theorem Barrier.add (wi : Barrier E Q N P d I J) (wk : Barrier E Q N P d K L)
    (si : Shut E A I) (sk : Shut E A K) (ia : I ⊆ A) (ka : K ⊆ A) :
    Barrier E Q N P d (I ∪ K) (J ∪ L) := by
  rintro h B ar hp sub sh ⟨v,hv,hm⟩
  rcases mem_union.mp hv with hi|hk
  · exact mem_union_left _ (wi _ _ ar hp (subset_union_left.trans sub)
      (si.inside sh subset_union_left (union_subset ia ka)) ⟨_,hi,hm⟩)
  exact mem_union_right _ (wk _ _ ar hp (subset_union_right.trans sub)
    (sk.inside sh subset_union_right (union_subset ia ka)) ⟨_,hk,hm⟩)

theorem Barrier.avoid (w : Barrier E Q N P d I J) (ar : Arrival E Q N P x A)
    (hp : d = true → Plain E Q N P x A) (hi : I ⊆ A) (si : Shut E A I) (hn : x ∉ J) :
    Disjoint I (mark E N P (insert x A)) :=
  disjoint_left.mpr fun _ hx hm => hn (w _ _ ar hp hi si ⟨_,hx,mem_mark.mp hm⟩)

theorem not_mixed {i j : Fin 2} (hn : ¬ Mixed E N P A)
    (hx : Near E N P A x) (hy : Near E N P A y)
    (xi : x ∈ N (P i)) (yj : y ∈ N (P j)) : i = j := by
  by_contra ne
  apply hn
  intro k
  by_cases he : i = k
  · exact ⟨x,mem_mark.mpr hx,he ▸ xi⟩
  have : j = k := by omega
  exact ⟨y,mem_mark.mpr hy,this ▸ yj⟩

theorem pin_barrier (t : Tight E Q N P (insert x A)) (hx : Near E N P (insert x A) x)
    (hn : x ∉ A) (xp : x ∈ onPins N P) (old : ¬ Mixed E N P (insert x A)) :
    Barrier E Q N P true (path E N P x A) {x} := by
  rintro h B ar plain hs _ ⟨v,hv,hm⟩
  have lock := t.lock hx xp (mem_mark.mp (mem_erase.mp hv).2) (mem_erase.mp hv).1
  rw [erase_insert hn] at lock
  let I := path E N P x A ∩ mark E N P (insert h B)
  have shut : Shut E A I := by
    rintro e he ⟨u,hu,hi⟩
    have sub := path_closed t hn _ he ⟨u,hu,(mem_inter.mp hi).1⟩
    exact subset_inter sub (ar.tight.closed
      (mem_inside.mpr ⟨(mem_inside.mp he).1,sub.trans (hs.trans (subset_insert _ _))⟩)
      hu (mem_mark.mp (mem_inter.mp hi).2))
  obtain ⟨w,hw,hpin⟩ := not_disjoint_iff.mp
    (lock.2 I (inter_subset_left.trans path_in) (mem_inter.mpr ⟨hv,mem_mark.mpr hm⟩) shut)
  obtain ⟨hk,hm'⟩ := mem_inter.mp hw
  obtain ⟨hmix,harr⟩ := plain rfl
  have hit := harr.resolve_right fun r => disjoint_left.mp r.empty hm' hpin
  obtain ⟨i,hi⟩ := onPins_iff.mp hpin
  obtain ⟨j,hj⟩ := onPins_iff.mp xp
  obtain ⟨k,hk'⟩ := onPins_iff.mp hit
  have e1 := not_mixed old (mem_mark.mp (mem_erase.mp hk).2) hx hi hj
  have e2 := not_mixed hmix (mem_mark.mp hm') ar.first hi hk'
  rw [mem_singleton]
  by_contra hne
  exact (t.rows.size _ (t.valid i)).not_gt (two_lt_card_iff.mpr ⟨w,x,h,hi,e1.symm ▸ hj,
    e2.symm ▸ hk',(mem_erase.mp hk).1,fun eq => ar.miss (eq ▸ hs hk),Ne.symm hne⟩)

end Moon.InnerProof.Walk

end

/-! ## MoonInner.Record -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof.Walk
variable {V : Type} [DecidableEq V] {Q A B C I : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {x y z h : V} {P T : Fin 2 ↪ V}

noncomputable def owed (E : Finset (Finset V)) (N : V → Finset V)
    (P : Fin 2 ↪ V) (h : V) (A : Finset V) :=
  insert h (if h ∈ onPins N P then mark E N P (insert h A) \ onPins N P else ∅)

def Eligible (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V)
    (P : Fin 2 ↪ V) (A : Finset V) (x : V) :=
  Near E N P A x ∧ Low4 E Q N x ∧ ∃ z, Near E N P A z ∧ Low4 E Q N z ∧ OAdj E x z

variable [Fintype V]

theorem Pos.arrival (s : Pos E Q N P T x A B) : Arrival E Q N P x A :=
  ⟨s.tight,s.best.first,s.best.miss,s.low⟩

theorem Best.depart (s : Best E Q N P T x A B) (b : Four E Q N)
    (r : Ring E Q N P (insert x A)) :
    ∃ y, y ≠ x ∧ Eligible E Q N P (insert x A) y := by
  obtain ⟨y,z,hy,hz,ly,lz,eyz⟩ := s.lowEdge b r
  by_cases h : y = x
  · exact ⟨z,fun h' => eyz.1 (h.trans h'.symm),hz,lz,y,hy,ly,eyz.symm⟩
  exact ⟨y,h,hy,ly,z,hz,lz,eyz⟩

omit [Fintype V] in
theorem pinnedLow (b : Four E Q N) (valid : ∀ i, P i ∈ Q)
    (can : Can E Q N 4 x) (hit : x ∈ onPins N P) : Low4 E Q N x := by
  obtain ⟨i,hi⟩ := onPins_iff.mp hit
  exact ⟨can,le_antisymm (b.low _ can (mem_biUnion.mpr ⟨_,valid i,hi⟩))
    (lower b.wf b.rows b.fail can)⟩

theorem Fine.pinned_depart (s : Fine E Q N P T x A B) (b : Four E Q N)
    (t : Tight E Q N P (insert x A)) (hp : x ∈ onPins N P) :
    ∃ y, y ≠ x ∧ Near E N P (insert x A) y ∧ Low4 E Q N y ∧ y ∈ onPins N P := by
  have h := (t.pinBound ⟨x,mem_inter.mpr ⟨mem_mark.mpr s.first,hp⟩⟩).1
  obtain ⟨y,hy,hne⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x} : Finset V).card < (markedPins E N P (insert x A)).card by simp; omega)
  obtain ⟨hm,hp⟩ := mem_inter.mp hy
  have hr := mem_mark.mp hm
  exact ⟨y,fun hh => hne (mem_singleton.mpr hh),hr,pinnedLow b s.pair.fst
    (s.toState.move hr).can hp,hp⟩

theorem Pos.eligibleBarrier {d : Bool} (s : Pos E Q N P T x A B)
    (mn : Minimal4 E Q N) (tri : NoTriple E Q N)
    (rx : Ring E Q N P (insert x A)) (go : Eligible E Q N P (insert x A) x)
    (sf : d = true → Fine E Q N P T x A B) (sb : d = false → Ring E Q N T (insert x B)) :
    Barrier E Q N P d (path E N P x A)
      (if d then owed E N T x B else {x}) := by
  obtain ⟨_,_,z,hz,lz,xz⟩ := go
  have exz := mem_inside.mpr ⟨xz.2,pair_subset_of_mem s.best.first.1 hz.1⟩
  obtain ⟨p,pz,px,hp,exp'⟩ := rx.other s.best.first exz xz.1.symm
  have xp : OAdj E x p := ⟨px.symm,(mem_inside.mp exp').1⟩
  rintro y C ar _ hs sh hit
  by_cases eq : y = x
  · subst y
    cases d <;> simp [owed]
  have w : Waiting E Q N P x A C := ⟨rx,s.best.first,hs,sh⟩
  have km : z ∈ path E N P x A := mem_erase.mpr ⟨xz.1.symm,mem_mark.mpr hz⟩
  have yz := w.reconnect ar.tight ar.miss ar.first hit km exz
  have yp := w.reconnect ar.tight ar.miss ar.first hit
    (mem_erase.mpr ⟨px,mem_mark.mpr hp⟩) exp'
  have yB : y ∈ B := by
    have ym : y ∈ A ∪ B := by rw [s.best.cover]; exact mem_erase.mpr ⟨eq,mem_univ _⟩
    refine (mem_union.mp ym).resolve_left ?_
    intro yA
    have my := hit_pair s.tight hz (mem_insert_of_mem yA) yz.symm
    exact ar.miss (hs (mem_erase.mpr ⟨eq,mem_mark.mpr my⟩))
  obtain ⟨xy,zp⟩ := s.triangle rx hz hp pz.symm lz yB ar.low xz xp yz yp
  cases d
  · exact (s.standard mn tri (sb rfl) hz hp lz yB ar.low xy xz yz xp yp zp).elim
  have hh := hit_pair s.swap.tight s.swap.best.first (mem_insert_of_mem yB) xy
  have hn : y ∉ onPins N T := by
    intro hpin
    exact s.again (sf rfl) mn tri rx hz hp pz.symm lz yB ar.low xz xp yz yp
      (fun h => (h hpin).elim)
  have hitx : x ∈ onPins N T := by
    by_contra hn'
    exact s.standard mn tri ((sf rfl).swap.ring s.swap.tight hn') hz hp lz yB ar.low xy xz yz xp yp zp
  change y ∈ owed E N T x B
  rw [owed,ite_eq_left hitx]
  exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_mark.mpr hh,hn⟩)

end Moon.InnerProof.Walk

end

/-! ## MoonInner.Advance -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof.Walk
variable {V : Type} [DecidableEq V] {Q A B C I : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {x y z h : V} {P T : Fin 2 ↪ V}

variable {J K : Finset V} {d : Bool}

noncomputable def pending (E : Finset (Finset V)) (N : V → Finset V)
    (P : Fin 2 ↪ V) (d : Bool) (h : V) (A : Finset V) :=
  if d then owed E N P h A else {h}

/-- Closed parts already left on both sides of the walk. The most recent
    departure is allowed to be a possible return until its next move. -/
structure Keep (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V)
    (P T : Fin 2 ↪ V) (d : Bool) (x : V) (A B I J : Finset V) : Prop where
  ia : I ⊆ A
  jb : J ⊆ B
  ish : Shut E A I
  jsh : Shut E B J
  iwall : Barrier E Q N P d I J
  jwall : Barrier E Q N T d J (I ∪ pending E N P d x A)

theorem emptyKeep : Keep E Q N P T d x A B ∅ ∅ :=
  ⟨empty_subset _,empty_subset _,emptyShut,emptyShut,emptyBarrier,emptyBarrier⟩

noncomputable def trail (E : Finset (Finset V)) (N : V → Finset V)
    (P : Fin 2 ↪ V) (x : V) (A : Finset V) (y : V) :=
  (mark E N P (insert x A)).erase y

theorem trail_eq (hy : Near E N P (insert x A) y) :
    trail E N P x A y = path E N P y ((insert x A).erase y) := by
  rw [path,insert_erase hy.1,trail]

theorem trail_sub : trail E N P x A y ⊆ (insert x A).erase y := by
  intro z hz
  obtain ⟨hn,hm⟩ := mem_erase.mp hz
  exact mem_erase.mpr ⟨hn,(mem_mark.mp hm).1⟩

theorem trail_shut (t : Tight E Q N P (insert x A)) (hy : Near E N P (insert x A) y) :
    Shut E ((insert x A).erase y) (trail E N P x A y) := by
  rw [trail_eq hy]
  exact path_closed (by rw [insert_erase hy.1]; exact t) (notMem_erase _ _)

theorem pending_sub (ar : Arrival E Q N P x A) (hne : y ≠ x)
    (hp : d = true → x ∈ onPins N P → y ∈ onPins N P) :
    pending E N P d x A ⊆ trail E N P x A y := by
  have hx : x ∈ trail E N P x A y := mem_erase.mpr ⟨hne.symm,mem_mark.mpr ar.first⟩
  unfold pending owed
  split_ifs with hd h
  · refine insert_subset hx ?_
    intro v hv
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hv
    exact mem_erase.mpr ⟨fun eq => hn (eq.symm ▸ hp hd h),hm⟩
  · exact insert_subset hx (empty_subset _)
  exact singleton_subset_iff.mpr hx

variable [Fintype V]

theorem Keep.avoid (k : Keep E Q N P T d x A B I J)
    (s : Pos E Q N P T x A B) (pl : d = true → Plain E Q N P x A) :
    Disjoint I (mark E N P (insert x A)) :=
  k.iwall.avoid s.arrival pl k.ia k.ish (fun hx => s.swap.best.miss (k.jb hx))

theorem Keep.next (k : Keep E Q N P T d x A B I J) (s : Pos E Q N P T x A B)
    (pl : d = true → Plain E Q N P x A)
    (hy : Near E N P (insert x A) y) (hne : y ≠ x)
    (hp : d = true → x ∈ onPins N P → y ∈ onPins N P)
    (wall : Barrier E Q N P d (path E N P y ((insert x A).erase y)) (pending E N T d y B)) :
    Keep E Q N T P d y B ((insert x A).erase y) J (I ∪ trail E N P x A y) := by
  have hd := k.avoid s pl
  have sub : I ⊆ (insert x A).erase y := fun v hv => mem_erase.mpr ⟨fun eq =>
    disjoint_left.mp hd hv (eq.symm ▸ mem_mark.mpr hy),mem_insert_of_mem (k.ia hv)⟩
  have si := (k.ish.extend s.tight s.best.first hd).restrict sub (erase_subset _ _)
  have sk := trail_shut s.tight hy
  rw [← trail_eq hy] at wall
  exact ⟨k.jb,union_subset sub trail_sub,k.jsh,si.union sk,
    k.jwall.relax (union_subset_union (Subset.refl _) (pending_sub s.arrival hne hp)),
    k.iwall.add wall si sk sub trail_sub⟩

theorem Keep.grow (k : Keep E Q N P T d x A B I J)
    (s : Pos E Q N P T x A B) (ne : y ≠ x) :
    I.card + J.card < J.card + (I ∪ trail E N P x A y).card := by
  have ss : I ⊂ I ∪ trail E N P x A y :=
    (ssubset_iff_of_subset subset_union_left).mpr ⟨x,
      mem_union_right _ (mem_erase.mpr ⟨ne.symm,mem_mark.mpr s.best.first⟩),
      fun h => s.best.miss (k.ia h)⟩
  have := card_lt_card ss
  omega

end Moon.InnerProof.Walk

end

/-! ## MoonInner.Mixed -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof.Walk
variable {V : Type} [DecidableEq V] {Q A B C I : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {x y z h : V} {P T : Fin 2 ↪ V}

variable [Fintype V]

def Witness (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V)
    (P T : Fin 2 ↪ V) : Prop :=
  ∃ x A B, Fine E Q N P T x A B ∧ Low4 E Q N x ∧ Mixed E N P (insert x A)

theorem Fine.shiftSame (s : Fine E Q N P T x A B)
    (t : Tight E Q N P (insert x A)) (hy : Near E N P (insert x A) y)
    (same : x ∈ onPins N P ↔ y ∈ onPins N P) :
    Fine E Q N P T y ((insert x A).erase y) B :=
  s.shift hy ((t.eq _ hy).trans (t.eq _ s.first).symm) (by simp only [pin,same])

theorem Fine.chooseLow (s : Fine E Q N P T x A B) (b : Four E Q N)
    (t : Tight E Q N P (insert x A)) : ∃ y C, Fine E Q N P T y C B ∧ Low4 E Q N y := by
  by_cases hp : x ∈ onPins N P
  · exact ⟨x,A,s,pinnedLow b s.pair.fst s.can hp⟩
  have r := s.ring t hp
  obtain ⟨y,_,hy,ly,_⟩ := s.toBest.depart b r
  have hn := disjoint_left.mp r.empty (mem_mark.mpr hy)
  exact ⟨y,_,s.shiftSame t hy (iff_of_false hp hn),ly⟩

theorem firstWalk {I J : Finset V} (mn : Minimal4 E Q N) (tri : NoTriple E Q N)
    (s : Pos E Q N P T x A B) (sf : Fine E Q N P T x A B)
    (k : Keep E Q N P T true x A B I J) :
    Witness E Q N P T ∨ Witness E Q N T P := by
  classical
  suffices ∀ n : ℕ, ∀ {P T : Fin 2 ↪ V} {x : V} {A B I J : Finset V},
      Fintype.card V * 2 < n + (I.card + J.card) →
      Pos E Q N P T x A B → Fine E Q N P T x A B →
      Keep E Q N P T true x A B I J → Witness E Q N P T ∨ Witness E Q N T P from
    this (Fintype.card V * 2 + 1) (by omega) s sf k
  intro n
  induction n with
  | zero =>
    intro P T x A B I J hn
    have := card_le_univ I
    have := card_le_univ J
    omega
  | succ n ih =>
    intro P T x A B I J hn s sf k
    by_cases hm : Mixed E N P (insert x A)
    · exact Or.inl ⟨x,A,B,sf,s.low,hm⟩
    have pl : Plain E Q N P x A :=
      ⟨hm,or_iff_not_imp_left.mpr fun h => sf.ring s.tight h⟩
    have go : ∀ y, y ≠ x → Near E N P (insert x A) y → Low4 E Q N y →
        (x ∈ onPins N P ↔ y ∈ onPins N P) →
        (Fine E Q N P T y ((insert x A).erase y) B →
          Barrier E Q N P true (path E N P y ((insert x A).erase y)) (pending E N T true y B)) →
        Witness E Q N P T ∨ Witness E Q N T P := by
      intro y ne hy ly he wall
      have sf' := sf.shiftSame s.tight hy he
      have k' := k.next s (fun _ => pl) hy ne (fun _ => he.mp) (wall sf')
      have := k.grow s ne
      exact (ih (by omega) (s.send hy ly) sf'.swap k').symm
    by_cases hp : x ∈ onPins N P
    · obtain ⟨y,ne,hy,ly,py⟩ := sf.pinned_depart s.b s.tight hp
      refine go y ne hy ly (iff_of_true hp py) (fun f => ?_)
      have t' : Tight E Q N P (insert y ((insert x A).erase y)) := by rw [insert_erase hy.1]; exact s.tight
      refine (pin_barrier t' f.first f.miss py (by rwa [insert_erase hy.1])).relax ?_
      exact singleton_subset_iff.mpr (mem_insert_self _ _)
    have r := sf.ring s.tight hp
    obtain ⟨y,ne,go'⟩ := s.best.depart s.b r
    have py := disjoint_left.mp r.empty (mem_mark.mpr go'.1)
    refine go y ne go'.1 go'.2.1 (iff_of_false hp py) (fun f => ?_)
    have pos : Pos E Q N P T y ((insert x A).erase y) B := ⟨s.b,f.toBest,go'.2.1⟩
    exact pos.eligibleBarrier mn tri (by rwa [insert_erase go'.1.1])
      (by rwa [insert_erase go'.1.1]) (fun _ => f) (by simp)

theorem mixed_exists (mn : Minimal4 E Q N) (tri : NoTriple E Q N)
    (s : State E Q N P T x A B) : Witness E Q N P T ∨ Witness E Q N T P := by
  obtain ⟨h,C,D,f⟩ := fine_exists s
  have h1 := mn.1.degree _ f.can
  have h2 := f.rank_le mn.1
  by_cases h : rank E N P (insert h C) h ≤ 2
  · obtain ⟨y,A',g,ly⟩ := f.chooseLow mn.1 (f.tight mn.1 h)
    exact firstWalk mn tri ⟨mn.1,g.toBest,ly⟩ g emptyKeep
  obtain ⟨y,B',g,ly⟩ := f.swap.chooseLow mn.1 (f.swap.tight mn.1 (by omega))
  exact (firstWalk mn tri ⟨mn.1,g.toBest,ly⟩ g emptyKeep).symm

end Moon.InnerProof.Walk

end

/-! ## MoonInner.Protect -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof.Walk
variable {V : Type} [DecidableEq V] {Q A B C I : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {x y z h : V} {P T : Fin 2 ↪ V}

variable {J K L : Finset V}

def Guard (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V)
    (P : Fin 2 ↪ V) (I J : Finset V) : Prop :=
  ∀ h A, Arrival E Q N P h A → Ring E Q N P (insert h A) →
    I ⊆ A → Shut E A I → (∃ v ∈ I, Near E N P (insert h A) v) → h ∈ J

theorem Guard.relax (g : Guard E Q N P I J) (hj : J ⊆ K) : Guard E Q N P I K :=
  fun _ _ ar r hi si hh => hj (g _ _ ar r hi si hh)

theorem Guard.add (wi : Guard E Q N P I J) (wk : Guard E Q N P K L)
    (si : Shut E A I) (sk : Shut E A K) (ia : I ⊆ A) (ka : K ⊆ A) :
    Guard E Q N P (I ∪ K) (J ∪ L) := by
  rintro h B ar hp sub sh ⟨v,hv,hm⟩
  rcases mem_union.mp hv with hi|hk
  · exact mem_union_left _ (wi _ _ ar hp (subset_union_left.trans sub)
      (si.inside sh subset_union_left (union_subset ia ka)) ⟨_,hi,hm⟩)
  exact mem_union_right _ (wk _ _ ar hp (subset_union_right.trans sub)
    (sk.inside sh subset_union_right (union_subset ia ka)) ⟨_,hk,hm⟩)

theorem Barrier.guard (w : Barrier E Q N P true I J) : Guard E Q N P I J := by
  intro h A ar r
  refine w _ _ ar (fun _ => ⟨?_,Or.inr r⟩)
  intro mix
  obtain ⟨u,hu,hp⟩ := mix 0
  exact disjoint_left.mp r.empty hu (onPins_iff.mpr ⟨_,hp⟩)

theorem Tight.guard (t : Tight E Q N P (insert x A)) (hn : x ∉ A) (hr : Near E N P (insert x A) x)
    (hp : x ∈ onPins N P) : Guard E Q N P (path E N P x A) J := by
  rintro h B ar r hs _ ⟨v,hv,hm⟩
  have lock := t.lock hr hp (mem_mark.mp (mem_erase.mp hv).2) (mem_erase.mp hv).1
  rw [erase_insert hn] at lock
  have sh : Shut E A (path E N P x A ∩ mark E N P (insert h B)) := by
    rintro e he ⟨u,hu,hi⟩
    have sub := path_closed t hn _ he ⟨u,hu,(mem_inter.mp hi).1⟩
    exact subset_inter sub (ar.tight.closed
      (mem_inside.mpr ⟨(mem_inside.mp he).1,sub.trans (hs.trans (subset_insert _ _))⟩)
      hu (mem_mark.mp (mem_inter.mp hi).2))
  exact (lock.2 _ (inter_subset_left.trans path_in) (mem_inter.mpr ⟨hv,mem_mark.mpr hm⟩) sh
    (r.empty.mono_left inter_subset_right)).elim

structure Protected (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V)
    (P T : Fin 2 ↪ V) (x : V) (A B I J : Finset V) : Prop where
  ia : I ⊆ A
  jb : J ⊆ B
  ish : Shut E A I
  jsh : Shut E B J
  iwall : Guard E Q N P I J
  jwall : Guard E Q N T J (I ∪ owed E N P x A)

theorem emptyProtected : Protected E Q N P T x A B ∅ ∅ := by
  have w : ∀ (P : Fin 2 ↪ V) (J : Finset V), Guard E Q N P ∅ J :=
    fun _ _ => (emptyBarrier (d := true)).guard
  exact ⟨empty_subset _,empty_subset _,emptyShut,emptyShut,w _ _,w _ _⟩

variable [Fintype V]
theorem Protected.avoid (k : Protected E Q N P T x A B I J)
    (s : Pos E Q N P T x A B) (r : Ring E Q N P (insert x A)) :
    Disjoint I (mark E N P (insert x A)) :=
  disjoint_left.mpr fun _ hi hm => s.swap.best.miss (k.jb
    (k.iwall _ _ s.arrival r k.ia k.ish ⟨_,hi,mem_mark.mp hm⟩))

theorem Protected.pinAvoid (k : Protected E Q N P T x A B I J)
    (s : Pos E Q N P T x A B) (hp : x ∈ onPins N P) (hn : Disjoint I (onPins N P)) :
    Disjoint I (mark E N P (insert x A)) := by
  refine disjoint_left.mpr fun v hi hm => ?_
  have lv := s.tight.lock s.best.first hp (mem_mark.mp hm) (fun he => s.best.miss (he ▸ k.ia hi))
  rw [erase_insert s.best.miss] at lv
  exact lv.2 _ k.ia hi k.ish hn

theorem Protected.next (k : Protected E Q N P T x A B I J) (s : Pos E Q N P T x A B)
    (hd : Disjoint I (mark E N P (insert x A)))
    (hy : Near E N P (insert x A) y) (hne : y ≠ x)
    (hp : x ∈ onPins N P → y ∈ onPins N P)
    (wall : Guard E Q N P (path E N P y ((insert x A).erase y)) (owed E N T y B)) :
    Protected E Q N T P y B ((insert x A).erase y) J (I ∪ trail E N P x A y) := by
  have sub : I ⊆ (insert x A).erase y := fun v hv => mem_erase.mpr ⟨fun eq =>
    disjoint_left.mp hd hv (eq.symm ▸ mem_mark.mpr hy),mem_insert_of_mem (k.ia hv)⟩
  have si := (k.ish.extend s.tight s.best.first hd).restrict sub (erase_subset _ _)
  have sk := trail_shut s.tight hy
  rw [← trail_eq hy] at wall
  exact ⟨k.jb,union_subset sub trail_sub,k.jsh,si.union sk,
    k.jwall.relax (union_subset_union (Subset.refl _) (pending_sub (d := true) s.arrival hne (fun _ => hp))),
    k.iwall.add wall si sk sub trail_sub⟩

theorem Protected.grow (k : Protected E Q N P T x A B I J)
    (s : Pos E Q N P T x A B) (ne : y ≠ x) :
    I.card + J.card < J.card + (I ∪ trail E N P x A y).card := by
  have ss : I ⊂ I ∪ trail E N P x A y :=
    (ssubset_iff_of_subset subset_union_left).mpr ⟨x,
      mem_union_right _ (mem_erase.mpr ⟨ne.symm,mem_mark.mpr s.best.first⟩),
      fun h => s.best.miss (k.ia h)⟩
  have := card_lt_card ss
  omega

end Moon.InnerProof.Walk

end

/-! ## MoonInner.Visit -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof.Walk
variable {V : Type} [DecidableEq V] {Q A B C I : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {x y z h : V} {P T : Fin 2 ↪ V}

variable {J K L U D : Finset V} {i j k l p q r t a b w u v : V}
variable [Fintype V]

theorem State.cov (s : State E Q N P T x A B) : insert x A ∪ B = univ := by
  rw [Finset.insert_union,s.cover,insert_erase (mem_univ _)]

theorem State.dis (s : State E Q N P T x A B) : Disjoint (insert x A) B :=
  disjoint_insert_left.mpr ⟨s.swap.miss,s.sep⟩

structure Spare (Q : Finset V) (P T : Fin 2 ↪ V) (i : V) : Prop where
  row : i ∈ Q
  np : i ∉ ends P
  nt : i ∉ ends T

omit [Fintype V] in
theorem spare_exists (b : Four E Q N) (P T : Fin 2 ↪ V) : ∃ i, Spare Q P T i := by
  have s := card_union_le (ends P) (ends T)
  rw [end_size,end_size] at s
  have := b.size
  obtain ⟨i,m,n⟩ := exists_mem_notMem_of_card_lt_card (show (ends P ∪ ends T).card < Q.card by omega)
  exact ⟨i,m,by simp at n; exact n.1,by simp at n; exact n.2⟩

theorem Spare.stay (sp : Spare Q P T i) (s : Pos E Q N P T x A B) (na : N i ⊆ A)
    (hy : Near E N P (insert x A) y) : N i ⊆ (insert x A).erase y := by
  have h := absent s.b s.best.pair s.best.cov s.best.dis s.best.snd sp.row sp.np sp.nt
  exact fun v hv => mem_erase.mpr ⟨fun e => disjoint_left.mp h hv (e.symm ▸ mem_mark.mpr hy),
    mem_insert_of_mem (na hv)⟩

theorem Spare.ring (sp : Spare Q P T i) (s : Pos E Q N T P x B A) (na : N i ⊆ A) :
    Ring E Q N T (insert x B) :=
  s.tight.ring s.best.first
    (no_pin s.b s.best.pair s.best.cov s.best.dis s.best.snd s.tight sp.row sp.nt sp.np na)

theorem Protected.step (k : Protected E Q N P T x A B I J) (mn : Minimal4 E Q N)
    (tri : NoTriple E Q N) (s : Pos E Q N P T x A B) (sf : Fine E Q N P T x A B)
    (r : Ring E Q N P (insert x A)) :
    ∃ y D L, Pos E Q N T P y B D ∧ Fine E Q N T P y B D ∧
      Protected E Q N T P y B D J L ∧ insert x I ⊆ L ∧
      D ∩ onPins N P = A ∩ onPins N P ∧
      (Disjoint I (onPins N P) → Disjoint L (onPins N P)) ∧
      (∀ i, Spare Q P T i → N i ⊆ A → N i ⊆ D) ∧ I.card < L.card := by
  obtain ⟨y,ne,go⟩ := s.best.depart s.b r
  have py := disjoint_left.mp r.empty (mem_mark.mpr go.1)
  have px := disjoint_left.mp r.empty (mem_mark.mpr s.best.first)
  have f := sf.shiftSame s.tight go.1 (iff_of_false px py)
  have pos : Pos E Q N P T y ((insert x A).erase y) B := ⟨s.b,f.toBest,go.2.1⟩
  have wall := (pos.eligibleBarrier (d := true) mn tri (by rwa [insert_erase go.1.1])
      (by rwa [insert_erase go.1.1]) (fun _ => f) (by simp)).guard
  have g := k.grow s ne
  refine ⟨y,_,_,pos.swap,f.swap,k.next s (k.avoid s r) go.1 ne (fun h => (px h).elim) wall,
    insert_subset (mem_union_right _ (mem_erase.mpr ⟨ne.symm,mem_mark.mpr s.best.first⟩))
      subset_union_left,?_,?_,fun _ sp na => sp.stay s na go.1,by omega⟩
  · ext v
    simp only [mem_inter,mem_erase,mem_insert]
    grind
  intro h
  exact disjoint_union_left.mpr ⟨h,r.empty.mono_left (erase_subset _ _)⟩

theorem visit (mn : Minimal4 E Q N) (tri : NoTriple E Q N) (sp : Spare Q P T i)
    (s : Pos E Q N T P x B A) (sf : Fine E Q N T P x B A) (na : N i ⊆ A)
    (k : Protected E Q N T P x B A I J) :
    ∃ r C D K L, Pos E Q N P T r C D ∧ Fine E Q N P T r C D ∧
      Protected E Q N P T r C D K L ∧ r ∈ onPins N P ∧
      C ∩ onPins N P = A ∩ onPins N P ∧ N i ⊆ C ∧ insert x I ⊆ L ∧ J ⊆ K ∧
      (Disjoint J (onPins N P) → Disjoint K (onPins N P)) := by
  suffices ∀ n : ℕ, ∀ {x : V} {A B I J : Finset V}, Fintype.card V < n + I.card →
      Pos E Q N T P x B A → Fine E Q N T P x B A → N i ⊆ A → Protected E Q N T P x B A I J →
      ∃ r C D K L, Pos E Q N P T r C D ∧ Fine E Q N P T r C D ∧
        Protected E Q N P T r C D K L ∧ r ∈ onPins N P ∧
        C ∩ onPins N P = A ∩ onPins N P ∧ N i ⊆ C ∧ insert x I ⊆ L ∧ J ⊆ K ∧
        (Disjoint J (onPins N P) → Disjoint K (onPins N P)) from
    this (Fintype.card V + 1) (by omega) s sf na k
  intro n
  induction n with
  | zero =>
    intro x A B I J h
    have := card_le_univ I
    omega
  | succ n ih =>
    intro x A B I J h s sf na k
    obtain ⟨y,D,L,sy,fy,ky,xi,_,_,_,il⟩ := k.step mn tri s sf (sp.ring s na)
    by_cases py : y ∈ onPins N P
    · exact ⟨y,A,D,J,L,sy,fy,ky,py,rfl,na,xi,Subset.rfl,id⟩
    obtain ⟨z,C,K,sz,fz,kz,yj,eq,dis,stay,_⟩ := ky.step mn tri sy fy (fy.ring sy.tight py)
    obtain ⟨r,U,W,M,R,sr,fr,kr,pr,e,nc,zl,km,d⟩ := ih (by omega) sz fz (stay i sp na) kz
    exact ⟨r,U,W,M,R,sr,fr,kr,pr,e.trans eq,nc,xi.trans ((subset_insert _ _).trans zl),
      (subset_insert _ _).trans (yj.trans km),fun h => d (dis h)⟩

end Moon.InnerProof.Walk

end

/-! ## MoonInner.Opening -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof.Walk
variable {V : Type} [DecidableEq V] {Q A B C I : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {x y z h : V} {P T : Fin 2 ↪ V}

variable {J K L U D : Finset V} {i j k l p q r t a b w u v : V}
variable [Fintype V]

theorem two_returns (mn : Minimal4 E Q N) (tri : NoTriple E Q N)
    (s : Pos E Q N P T x A B) (sf : Fine E Q N P T x A B) (mx : Mixed E N P (insert x A)) :
    ∃ r ∈ B, ∃ t ∈ B, r ≠ t ∧ r ∈ onPins N P ∧ t ∈ onPins N P := by
  obtain ⟨i,sp⟩ := spare_exists s.b P T
  have h := (unused_on s.b s.best.pair s.best.cov s.best.dis s.best.snd s.tight mx
    i sp.row sp.np sp.nt).2
  have na : N i ⊆ A := by
    intro u hu
    obtain ⟨m,n⟩ := mem_sdiff.mp (h hu)
    exact (mem_insert.mp m).resolve_left fun eq => n (eq.symm ▸ mem_mark.mpr s.best.first)
  obtain ⟨r,C,D,K,L,sr,fr,kr,pr,ce,nc,xi,_,d⟩ := visit mn tri sp s.swap sf.swap na emptyProtected
  have loc (v) (pv : v ∈ onPins N P) (ne : v ≠ x) (out : v ∉ C) : v ∈ B := by
    have hh : v ∈ A ∪ B := by rw [s.best.cover]; exact mem_erase.mpr ⟨ne,mem_univ _⟩
    exact (mem_union.mp hh).resolve_left fun a => out (mem_inter.mp
      (show v ∈ C ∩ onPins N P by rw [ce]; exact mem_inter.mpr ⟨a,pv⟩)).1
  have xl := xi (mem_insert_self _ _)
  have rb := loc r pr (fun e => sr.swap.best.miss (e.symm ▸ kr.jb xl)) sr.best.miss
  obtain ⟨u,ne,hu,lu,pu⟩ := fr.pinned_depart sr.b sr.tight pr
  have fu := fr.shiftSame sr.tight hu (iff_of_true pr pu)
  have tu : Tight E Q N P (insert u ((insert r C).erase u)) := by rw [insert_erase hu.1]; exact sr.tight
  have ku := kr.next sr (kr.pinAvoid sr pr (d (disjoint_empty_left _))) hu ne (fun _ => pu)
    (tu.guard fu.miss fu.first pu)
  obtain ⟨t,U,W,M,R,st,_,kt,pt,te,_,ul,_,_⟩ :=
    visit mn tri sp (sr.send hu lu) fu.swap (sp.stay sr nc hu) ku
  have outside : t ∉ (insert r C).erase u := fun he => st.best.miss
    (mem_inter.mp (show t ∈ U ∩ onPins N P by rw [te]; exact mem_inter.mpr ⟨he,pt⟩)).1
  have nt : ∀ v ∈ insert u L, t ≠ v := fun v hv e => st.swap.best.miss (e.symm ▸ kt.jb (ul hv))
  have tu' := nt _ (mem_insert_self _ _)
  have notin : t ∉ insert r C := fun h => outside (mem_erase.mpr ⟨tu',h⟩)
  exact ⟨r,rb,t,loc t pt (nt _ (mem_insert_of_mem xl)) (fun h => notin (mem_insert_of_mem h)),
    fun e => notin (mem_insert.mpr (Or.inl e.symm)),pr,pt⟩

omit [Fintype V] in
theorem two_full {S : Finset V} (sz : S.card ≤ 2) (hr : r ∈ S) (ht : t ∈ S) (ne : r ≠ t) :
    S = {r,t} := by
  have sub := pair_subset_of_mem hr ht
  exact (eq_of_subset_of_card_le sub (by simp [ne]; exact sz)).symm

theorem to_opening (mn : Minimal4 E Q N) (tri : NoTriple E Q N)
    (s : Pos E Q N P T x A B) (sf : Fine E Q N P T x A B) (mx : Mixed E N P (insert x A)) :
    Opening E Q N P T (insert x A) B := by
  obtain ⟨r,rb,t,tb,ne,pr,pt⟩ := two_returns mn tri s sf mx
  obtain ⟨a,ra⟩ := onPins_iff.mp pr
  obtain ⟨b,tb'⟩ := onPins_iff.mp pt
  have ex (j) (v) (vb : v ∈ B) (vj : v ∈ N (P j)) :
      ∃ w ∈ mark E N P (insert x A), N (P j) = {w,v} := by
    obtain ⟨w,wm,wn⟩ := mx j
    exact ⟨w,wm,two_full (s.b.rows.size _ (s.best.pair.fst j)) wn vj
      (fun h => s.dis vb (h ▸ (mem_mark.mp wm).1))⟩
  have ab : a ≠ b := by
    intro eq
    subst b
    obtain ⟨w,m,e⟩ := ex a r rb ra
    rw [e] at tb'
    rcases mem_insert.mp tb' with h|h
    · exact s.dis tb (h.symm ▸ (mem_mark.mp m).1)
    exact ne (mem_singleton.mp h).symm
  apply make_opening s.b s.best.pair s.best.cov s.best.dis s.best.snd s.tight
  intro j
  rcases show j = a ∨ j = b by omega with rfl|rfl
  · obtain ⟨w,m,e⟩ := ex j r rb ra
    exact ⟨w,m,r,rb,e⟩
  obtain ⟨w,m,e⟩ := ex j t tb tb'
  exact ⟨w,m,t,tb,e⟩

end Moon.InnerProof.Walk

end

/-! ## Assembly -/

section
open Finset BK9 BK9.Hyper BK9.Reverse BK9.K6Free

namespace Moon.InnerProof.Walk

def Positions : Prop :=
  ∀ (V : Type) [DecidableEq V] [Fintype V] (E : Finset (Finset V)) (Q : Finset V)
    (N : V → Finset V) (P T : Fin 2 ↪ V) (x : V) (A B : Finset V),
    Minimal4 E Q N → NoTriple E Q N → Pos E Q N P T x A B →
    Fine E Q N P T x A B → Mixed E N P (insert x A) → Opening E Q N P T (insert x A) B →
    Peak E Q N P ∨ Situated E Q N P (insert x A) B

theorem eliminate (step : Positions) {V : Type} [DecidableEq V] [Fintype V]
    {E : Finset (Finset V)} {Q : Finset V} {N : V → Finset V}
    (m : Minimal4 E Q N) : False := by
  have tri := noTriple m
  have finish {P T : Fin 2 ↪ V} (w : Witness E Q N P T) : FinishAt E Q N P T := by
    obtain ⟨x,A,B,s,l,c⟩ := w
    have p : Pos E Q N P T x A B := ⟨m.1,s.toBest,l⟩
    have o := to_opening m tri p s c
    exact ⟨_,_,o,step _ _ _ _ _ _ _ _ _ m tri p s c o⟩
  exact endgame m (fun s => (mixed_exists m tri s).imp finish finish)

theorem four_of_positions (step : Positions) : FourStatement := by
  intro V _ _ E Q N h
  suffices ∀ n : ℕ, ∀ D : Finset (Finset V), (verts D).card = n → Four D Q N → Outcome D Q N from
    this _ E rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro D hn hD
    by_contra bad
    exact eliminate step ⟨hD,bad,fun F lt => ih (verts F).card (hn ▸ lt) F rfl⟩

end Moon.InnerProof.Walk

namespace Moon
open InnerProof.Walk

theorem disjoint_of_positions (step : Positions)
    {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (g : Minimum G) {Q : Finset V} (h : G.IsNClique 8 Q) :
    ∃ K, G.IsNClique 6 K ∧ Disjoint Q K :=
  disjoint_of_four (four_of_positions step) g h

end Moon

end

/-! ## MoonInner.Local -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof.Walk
variable {V : Type} [DecidableEq V] {Q A B C I : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {x y z h : V} {P T : Fin 2 ↪ V}

variable {M U : Finset V} {e : Finset V} {v w : V}

theorem Tight.pairSize (s : Tight E Q N P U) (hx : Near E N P U x)
    (few : (markedPins E N P U).card ≤ 2)
    (he : e ∈ inside E U) (hm : x ∈ e) : e.card = 2 := by
  by_cases hp : Disjoint (mark E N P U) (onPins N P)
  · obtain ⟨a,ne,rfl⟩ := (s.ring hx hp).pair hx he hm
    exact card_pair ne.symm
  exact (s.pinBound (not_disjoint_iff_nonempty_inter.mp hp)).2 few _ (touches_at (mem_mark.mpr hx)
    (mem_filter.mpr ⟨he,hm⟩))

theorem Tight.pairAt (s : Tight E Q N P U) (hx : Near E N P U x)
    (few : (markedPins E N P U).card ≤ 2)
    (he : e ∈ inside E U) (hm : x ∈ e) : ∃ a, a ≠ x ∧ e = {x,a} := by
  obtain ⟨ha,ne⟩ := pick_spec (s.wf _ (mem_inside.mp he).1) hm
  exact ⟨_,ne,two_full (s.pairSize hx few he hm).le hm ha ne.symm⟩

theorem Shut.complement (sh : Shut E A M) : Shut E A (A \ M) := by
  rintro e he ⟨x,hx,m⟩ v hv
  exact mem_sdiff.mpr ⟨(mem_inside.mp he).2 hv,fun h => (mem_sdiff.mp m).2 (sh e he ⟨_,hv,h⟩ hx)⟩

theorem Arrival.confine (ar : Arrival E Q N P h C) (sub : M ⊆ C) (sh : Shut E C M)
    (pins : C ∩ onPins N P ⊆ M) (few : (M ∩ onPins N P).card ≤ 2)
    (hit : ∃ v ∈ M, Near E N P (insert h C) v) :
    ¬ Side E N P (insert h M) := by
  have no : Disjoint (C \ M) (onPins N P) := disjoint_left.mpr fun _ m p =>
    (mem_sdiff.mp m).2 (pins (mem_inter.mpr ⟨(mem_sdiff.mp m).1,p⟩))
  have outside (v) (m : Near E N P (insert h C) v) (vn : v ≠ h) (hp : h ∈ onPins N P) : v ∈ M := by
    have lock := ar.tight.lock ar.first hp m vn
    rw [erase_insert ar.miss] at lock
    exact by_contra fun n => lock.2 _ sdiff_subset (mem_sdiff.mpr ⟨lock.1,n⟩) sh.complement no
  have size (hp : h ∉ onPins N P) : (markedPins E N P (insert h C)).card ≤ 2 := by
    apply le_trans _ few
    apply card_le_card
    intro u hu
    obtain ⟨m,p⟩ := mem_inter.mp hu
    have cu := (mem_insert.mp (mem_mark.mp m).1).resolve_left (fun e => hp (e ▸ p))
    exact mem_inter.mpr ⟨pins (mem_inter.mpr ⟨cu,p⟩),p⟩
  have within (e) (he : e ∈ inside E (insert h C)) (v) (hv : v ∈ e) (vm : v ∈ M) :
      e ⊆ insert h M := by
    by_cases hh : h ∈ e
    · by_cases hp : h ∈ onPins N P
      · intro u hu
        exact mem_insert.mpr (or_iff_not_imp_left.mpr fun ne =>
          outside u (mem_mark.mp (ar.tight.closed he hh ar.first hu)) ne hp)
      have ne : h ≠ v := fun e => ar.miss (e.symm ▸ sub vm)
      rw [two_full (ar.tight.pairSize ar.first (size hp) he hh).le hh hv ne]
      exact pair_subset_of_mem (mem_insert_self _ _) (mem_insert_of_mem vm)
    have ec : e ⊆ C := fun u hu => (mem_insert.mp ((mem_inside.mp he).2 hu)).resolve_left
      (fun g => hh (g ▸ hu))
    exact (sh e (mem_inside.mpr ⟨(mem_inside.mp he).1,ec⟩) ⟨v,hv,vm⟩).trans (subset_insert _ _)
  obtain ⟨v,vm,_,c,bc,ec,_⟩ := hit
  rintro ⟨d,bd,ed,nd⟩
  let f := fun x => if c h = d h then c x else 1 - c x
  have bf (x) : f x < 2 := by unfold f; have := bc x; split <;> omega
  have eq : f h = d h := by unfold f; have := bc h; have := bd h; split <;> omega
  let g := fun x => if x ∈ insert h M then d x else f x
  refine ar.tight.fail ⟨g,fun x => by unfold g; split; exact bd x; exact bf x,?_,?_⟩
  · intro e he
    by_cases d' : Disjoint e M
    · have hv : e ⊆ (insert h C).erase v := fun u hu => mem_erase.mpr
        ⟨fun e => disjoint_left.mp d' hu (e.symm ▸ vm),(mem_inside.mp he).2 hu⟩
      have fg (x) (m : x ∈ e) : g x = f x := by
        by_cases h' : x = h
        · simp [g,h',eq]
        simp [g,h',disjoint_left.mp d' m]
      obtain ⟨a,ha,b,hb,ne⟩ := ec _ (mem_inside.mpr ⟨(mem_inside.mp he).1,hv⟩)
      refine ⟨a,ha,b,hb,?_⟩
      rw [fg _ ha,fg _ hb]
      have := bc a
      have := bc b
      unfold f; split <;> omega
    obtain ⟨u,ue,um⟩ := not_disjoint_iff.mp d'
    have es := within e he u ue um
    obtain ⟨a,ha,b,hb,ne⟩ := ed _ (mem_inside.mpr ⟨(mem_inside.mp he).1,es⟩)
    exact ⟨a,ha,b,hb,by simp only [g,es ha,es hb,ite_true]; exact ne⟩
  intro i x m p
  have xm : x ∈ insert h M := mem_insert.mpr ((mem_insert.mp m).imp_right fun u =>
    pins (mem_inter.mpr ⟨u,onPins_iff.mpr ⟨i,p⟩⟩))
  simpa only [g,xm,ite_true] using (show d x ≠ i.val from nd i x xm p)

theorem Arrival.localRank (ar : Arrival E Q N P h C) (sub : M ⊆ C) (sh : Shut E C M)
    (pins : C ∩ onPins N P ⊆ M) (few : (M ∩ onPins N P).card ≤ 2)
    (hit : ∃ v ∈ M, Near E N P (insert h C) v) :
    2 ≤ rank E N P (insert h M) h := by
  apply le_of_not_gt
  intro hn
  apply ar.confine sub sh pins few hit
  have side := ar.first.2
  rw [erase_insert ar.miss] at side
  exact side_restore ar.tight.wf ar.tight.rows ar.tight.valid (side.mono (by
    rw [erase_insert (show h ∉ M from fun hv => ar.miss (sub hv))]
    exact sub)) hn

theorem deficit (old : Tight E Q N P U) (few : (markedPins E N P U).card ≤ 2)
    (ar : Arrival E Q N P h C) (sub : (mark E N P U).erase x ⊆ C)
    (he : e ∈ inside E (insert h C)) (hh : h ∈ e) (hv : v ∈ e)
    (m : v ∈ (mark E N P U).erase x) : OAdj E x v := by
  obtain ⟨ne,vm⟩ := mem_erase.mp m
  have fresh := mem_mark.mp (ar.tight.closed he hh ar.first hv)
  by_contra no
  let F := (inside E U).filter fun f => v ∈ f
  have hs : F ⊆ inside E (insert h C) := by
    intro f hf
    obtain ⟨hf,hvf⟩ := mem_filter.mp hf
    refine mem_inside.mpr ⟨(mem_inside.mp hf).1,fun u hu => mem_insert_of_mem (sub (mem_erase.mpr
      ⟨?_,old.closed hf hvf (mem_mark.mp vm) hu⟩))⟩
    intro eq
    have fx : x ∈ f := eq ▸ hu
    exact no ⟨ne.symm,by rw [← two_full (old.pairSize (mem_mark.mp vm) few hf hvf).le fx hvf ne.symm]; exact (mem_inside.mp hf).1⟩
  have em : e ∉ F := by
    intro hm
    obtain ⟨hf,hvf⟩ := mem_filter.mp hm
    have hn : h ≠ x := by
      intro hx
      exact no ⟨ne.symm,by rw [← two_full (old.pairSize (mem_mark.mp vm) few hf hvf).le
        (show x ∈ e from hx ▸ hh) hvf ne.symm]; exact (mem_inside.mp hf).1⟩
    exact ar.miss (sub (mem_erase.mpr ⟨hn,old.closed hf hvf (mem_mark.mp vm) hh⟩))
  have less := hdeg_succ_le hs he em hv
  have hf : hdeg F v = hdeg (inside E U) v := by simp [F,hdeg,filter_filter]
  have a := ar.tight.eq v fresh
  have b := old.eq v (mem_mark.mp vm)
  unfold rank at a b
  omega

end Moon.InnerProof.Walk

end

/-! ## MoonInner.Frame -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof.Walk
variable {V : Type} [DecidableEq V] {Q A B C I : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {x y z h : V} {P T : Fin 2 ↪ V}

variable {J K L M : Finset V} {F G R : V → Prop}

def Clear (Q : Finset V) (N : V → Finset V) (P : Fin 2 ↪ V) (x : V) :=
  x ∈ Q.biUnion N → x ∈ onPins N P

def Wall (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V) (P : Fin 2 ↪ V)
    (I J : Finset V) (R : V → Prop) : Prop :=
  ∀ h C, Arrival E Q N P h C → Clear Q N P h → I ⊆ C → Shut E C I →
    C ∩ onPins N P ⊆ I → (∃ v ∈ I, Near E N P (insert h C) v) → h ∈ J ∨ R h

theorem Wall.relax (w : Wall E Q N P I J F) (s : ∀ z, z ∈ J ∨ F z → z ∈ L ∨ G z) :
    Wall E Q N P I L G :=
  fun h C ar cl m a b c => s _ (w h C ar cl m a b c)

theorem Wall.append (w : Wall E Q N P I J F) (b : Barrier E Q N P false M K)
    (si : Shut E A I) (sm : Shut E A M) (ia : I ⊆ A) (ma : M ⊆ A)
    (f : Disjoint M (onPins N P)) (kj : K ⊆ J) : Wall E Q N P (I ∪ M) J F := by
  rintro h C ar cl sub sh p ⟨v,hv,hm⟩
  rcases mem_union.mp hv with hi|hk
  · have pi : C ∩ onPins N P ⊆ I := fun x hx =>
      (mem_union.mp (p hx)).resolve_right (fun n => disjoint_left.mp f n (mem_inter.mp hx).2)
    exact w _ _ ar cl (subset_union_left.trans sub)
      (si.inside sh subset_union_left (union_subset ia ma)) pi ⟨_,hi,hm⟩
  exact Or.inl (kj (b _ _ ar (by simp) (subset_union_right.trans sub)
    (sm.inside sh subset_union_right (union_subset ia ma)) ⟨_,hk,hm⟩))

def never (V : Type) : V → Prop := fun _ => False

theorem emptyWall : Wall E Q N P ∅ J R := by
  rintro _ _ _ _ _ _ _ ⟨v,hv,_⟩
  exact (notMem_empty v hv).elim

theorem Wall.ring (w : Wall E Q N P I J F) (ar : Arrival E Q N P x A)
    (cl : Clear Q N P x ∨ I = ∅) (ia : I ⊆ A) (sh : Shut E A I) (p : A ∩ onPins N P ⊆ I)
    (nj : x ∉ J) (nf : ¬F x) :
    Ring E Q N P (insert x A) ∧ Disjoint I (mark E N P (insert x A)) := by
  have dis : Disjoint I (mark E N P (insert x A)) := disjoint_left.mpr fun v m h =>
    (w _ _ ar (cl.resolve_right (fun e => notMem_empty v (e ▸ m))) ia sh p ⟨_,m,mem_mark.mp h⟩).elim nj nf
  refine ⟨ar.tight.ring ar.first (disjoint_left.mpr fun v m h => ?_),dis⟩
  have sub : markedPins E N P (insert x A) ⊆ {x} := by
    intro z hz
    obtain ⟨l,n⟩ := mem_inter.mp hz
    exact mem_singleton.mpr ((mem_insert.mp (mem_mark.mp l).1).resolve_right
      (fun a => disjoint_left.mp dis (p (mem_inter.mpr ⟨a,n⟩)) l))
  have h2 := (ar.tight.pinBound ⟨_,mem_inter.mpr ⟨m,h⟩⟩).1.trans (card_le_card sub)
  simp at h2

variable [Fintype V]

structure Frame (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V)
    (P T : Fin 2 ↪ V) (x : V) (A B I J : Finset V) (F G : V → Prop) : Prop where
  pos : Pos E Q N P T x A B
  ring : Ring E Q N P (insert x A)
  ia : I ⊆ A
  jb : J ⊆ B
  ish : Shut E A I
  jsh : Shut E B J
  ip : A ∩ onPins N P ⊆ I
  jp : B ∩ onPins N T ⊆ J
  iw : Wall E Q N P I J F
  jw : Wall E Q N T J (insert x I) G
  dis : Disjoint I (mark E N P (insert x A))

theorem Frame.fresh (s : Frame E Q N P T x A B I J F G) : path E N P x A ⊆ A \ I :=
  fun _ h => mem_sdiff.mpr ⟨path_in h,fun m => disjoint_left.mp s.dis m (mem_erase.mp h).2⟩

theorem Frame.next (s : Frame E Q N P T x A B I J F G)
    (mn : Minimal4 E Q N) (tri : NoTriple E Q N) (ne : y ≠ x)
    (go : Eligible E Q N P (insert x A) y) (ng : ¬ G y) :
    Frame E Q N T P y B ((insert x A).erase y) J (I ∪ trail E N P x A y) G F := by
  have ny : y ∉ insert x I := fun m => disjoint_left.mp s.dis ((mem_insert.mp m).resolve_left ne)
    (mem_mark.mpr go.1)
  have sy := s.pos.send go.1 go.2.1
  have cl : Clear Q N T y := fun h => (sy.best.hole_pin sy.b h).resolve_right
    (disjoint_left.mp s.ring.empty (mem_mark.mpr go.1))
  obtain ⟨r,dis⟩ := s.jw.ring sy.arrival (Or.inl cl) s.jb s.jsh s.jp ny ng
  have sub : I ⊆ (insert x A).erase y := fun v hv => mem_erase.mpr ⟨fun eq =>
    disjoint_left.mp s.dis hv (eq.symm ▸ mem_mark.mpr go.1),mem_insert_of_mem (s.ia hv)⟩
  have si := (s.ish.extend s.pos.tight s.pos.best.first s.dis).restrict sub (erase_subset _ _)
  have sk := trail_shut s.pos.tight go.1
  have bar : Barrier E Q N P false (trail E N P x A y) {y} := by
    rw [trail_eq go.1]
    exact sy.swap.eligibleBarrier mn tri (by rw [insert_erase go.1.1]; exact s.ring)
      (by rwa [insert_erase go.1.1]) (by simp) (fun _ => r)
  refine ⟨sy,r,s.jb,union_subset sub trail_sub,s.jsh,si.union sk,s.jp,?_,?_,?_,dis⟩
  · intro z hz
    obtain ⟨m,p⟩ := mem_inter.mp hz
    have za := (mem_insert.mp (mem_erase.mp m).2).resolve_left fun e =>
      disjoint_left.mp s.ring.empty (mem_mark.mpr s.pos.best.first) (e ▸ p)
    exact mem_union_left _ (s.ip (mem_inter.mpr ⟨za,p⟩))
  · have e : insert x I ⊆ I ∪ trail E N P x A y := insert_subset
      (mem_union_right _ (mem_erase.mpr ⟨ne.symm,mem_mark.mpr s.pos.best.first⟩)) subset_union_left
    exact s.jw.relax (fun _ => Or.imp_left (fun h => e h))
  exact (s.iw.relax (L := insert y J) (G := F) (fun _ => Or.imp_left (fun h => mem_insert_of_mem h))).append
    bar si sk sub trail_sub (s.ring.empty.mono_left (erase_subset _ _))
      (singleton_subset_iff.mpr (mem_insert_self _ _))

end Moon.InnerProof.Walk

end

/-! ## MoonInner.Journey -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof.Walk
variable {V : Type} [DecidableEq V] {Q A B C I : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {x y z h : V} {P T : Fin 2 ↪ V}

variable {J K L U D : Finset V} {i j k l p q r t a b w u v : V}
variable [Fintype V]

variable {R : V → Prop} {M : Finset V}

omit [Fintype V] in
theorem Shut.trans (sh : Shut E A I) (sj : Shut E B J) (ib : I ⊆ B) (ji : J ⊆ I) :
    Shut E A J := by
  rintro e he ⟨v,hv,hj⟩
  exact sj e (mem_inside.mpr ⟨(mem_inside.mp he).1,
    (sh _ he ⟨_,hv,ji hj⟩).trans ib⟩) ⟨_,hv,hj⟩

omit [Fintype V] in
theorem Shut.inter (sh : Shut E A I) (sj : Shut E A J) : Shut E A (I ∩ J) := by
  rintro e he ⟨v,hv,hj⟩
  exact subset_inter (sh _ he ⟨_,hv,(mem_inter.mp hj).1⟩) (sj _ he ⟨_,hv,(mem_inter.mp hj).2⟩)

structure Passage (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V)
    (T : Fin 2 ↪ V) (A I C K : Finset V) : Prop where
  more : I ⊆ K
  rest : C \ K ⊆ A \ I
  shut : Shut E A (C \ K)
  fixed : ∀ v ∈ A, Tall E Q N v ∨ v ∈ onPins N T → v ∈ C

omit [Fintype V] in
theorem Passage.refl (sh : Shut E A I) : Passage E Q N T A I A I :=
  ⟨Subset.rfl,Subset.rfl,sh.complement,fun _ h _ => h⟩

omit [Fintype V] in
theorem Passage.trans (s : Passage E Q N T A I B J) (u : Passage E Q N T B J C K) :
    Passage E Q N T A I C K :=
  ⟨s.more.trans u.more,u.rest.trans s.rest,s.shut.trans u.shut sdiff_subset u.rest,
   fun v m n => u.fixed v (s.fixed v m n) n⟩

theorem Frame.pass {F G : V → Prop} (s : Frame E Q N P T x A B I J F G)
    (ne : y ≠ x) (go : Eligible E Q N P (insert x A) y)
    (r : Ring E Q N T (insert y B)) :
    Passage E Q N T A I ((insert x A).erase y) (I ∪ trail E N P x A y) := by
  have mn := mem_mark.mpr s.pos.best.first
  have yn := mem_mark.mpr go.1
  have eq : (insert x A).erase y \ (I ∪ trail E N P x A y) =
      (A \ I) ∩ (A \ path E N P x A) := by
    ext v
    have miss := s.pos.best.miss
    simp only [mem_sdiff,mem_inter,mem_union,mem_erase,mem_insert,trail,path]
    grind
  refine ⟨subset_union_left,by rw [eq]; exact inter_subset_left,?_,?_⟩
  · rw [eq]
    exact s.ish.complement.inter (path_closed s.pos.tight s.pos.best.miss).complement
  intro v va fix
  refine mem_erase.mpr ⟨?_,mem_insert_of_mem va⟩
  rintro rfl
  rcases fix with high|pin
  · have := high.2
    have := go.2.1.2
    omega
  exact disjoint_left.mp r.empty (mem_mark.mpr (s.pos.send go.1 go.2.1).best.first) pin

structure Route (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V)
    (P T : Fin 2 ↪ V) (x : V) (A B I J : Finset V) (R : V → Prop)
    (u y : V) (C D K L : Finset V) : Prop where
  frame : Frame E Q N P T u C D K L (never V) R
  left : Passage E Q N T A I C K
  right : Passage E Q N P B J D L
  back : (u = x ∧ C = A ∧ D = B) ∨ x ∈ K
  ne : y ≠ u
  go : Eligible E Q N P (insert u C) y
  hit : R y

theorem Route.fromA (s : Route E Q N P T x A B I J R u y C D K L) : y ∈ A \ I :=
  s.left.rest (s.frame.fresh (mem_erase.mpr ⟨s.ne,mem_mark.mpr s.go.1⟩))

theorem journey (mn : Minimal4 E Q N) (tri : NoTriple E Q N)
    (s : Frame E Q N P T x A B I J (never V) R) :
    ∃ u y C D K L, Route E Q N P T x A B I J R u y C D K L := by
  suffices ∀ n : ℕ, ∀ {x : V} {A B I J : Finset V}, Fintype.card V < n + I.card →
      Frame E Q N P T x A B I J (never V) R →
      ∃ u y C D K L, Route E Q N P T x A B I J R u y C D K L from
    this (Fintype.card V + 1) (by omega) s
  intro n
  induction n with
  | zero =>
    intro x A B I J h
    have := card_le_univ I
    omega
  | succ n ih =>
    intro x A B I J h f
    obtain ⟨j,ne,go⟩ := f.pos.best.depart f.pos.b f.ring
    by_cases hj : R j
    · exact ⟨x,j,A,B,I,J,f,Passage.refl f.ish,Passage.refl f.jsh,Or.inl ⟨rfl,rfl,rfl⟩,ne,go,hj⟩
    have fj := f.next mn tri ne go hj
    obtain ⟨k,nk,gk⟩ := fj.pos.best.depart fj.pos.b fj.ring
    have fk := fj.next mn tri nk gk id
    have member : x ∈ I ∪ trail E N P x A j :=
      mem_union_right _ (mem_erase.mpr ⟨ne.symm,mem_mark.mpr f.pos.best.first⟩)
    have less := card_lt_card ((ssubset_iff_of_subset (show I ⊆ I ∪ trail E N P x A j
      from subset_union_left)).mpr ⟨x,member,fun h => f.pos.best.miss (f.ia h)⟩)
    obtain ⟨u,y,C,D,K,L,r⟩ := ih (by omega) fk
    exact ⟨u,y,C,D,K,L,r.frame,(f.pass ne go fj.ring).trans r.left,(fj.pass nk gk fk.ring).trans r.right,
      Or.inr (r.left.more member),r.ne,r.go,r.hit⟩

end Moon.InnerProof.Walk

end

/-! ## MoonEnd.Stripe -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof.Walk
variable {V : Type} [DecidableEq V] {Q U A B C I J : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {x y z w h i j k l p q r t a b g : V} {P T : Fin 2 ↪ V}

structure Stripe (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V)
    (T : Fin 2 ↪ V) (B K : Finset V) : Prop where
  sub : K ⊆ B
  shut : Shut E B K
  free : Disjoint K (onPins N T)
  typeOf : ∀ v ∈ K, Low4 E Q N v ∨ Tall E Q N v
  alt : ∀ e ∈ inside E K, ∃ u ∈ e, ∃ v ∈ e, Low4 E Q N u ∧ Tall E Q N v

def HitsHigh (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V)
    (h : V) (K : Finset V) : Prop :=
  ∃ g ∈ E, h ∈ g ∧ 2 ≤ (g.erase h).card ∧ ∀ u ∈ g.erase h, u ∈ K ∧ Tall E Q N u

end Moon.InnerProof.Walk

end

/-! ## MoonEnd.BaseLast -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof.Walk
variable {V : Type} [DecidableEq V] {Q U A B C I J : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {x y z w h i j k l p q r t a b g : V} {P T : Fin 2 ↪ V}

variable {u v : V}
structure Last [Fintype V] (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V)
    (P T : Fin 2 ↪ V) (x y : V) (A B : Finset V) : Prop where
  pos : Pos E Q N P T x A B
  ring : Ring E Q N P (insert x A)
  ne : y ≠ x
  go : Eligible E Q N P (insert x A) y
  only : ∀ z, Eligible E Q N P (insert x A) z → z ≠ x → z = y

variable [Fintype V]
namespace Last
variable (s : Last E Q N P T x y A B)
include s

theorem adj : OAdj E x y := by
  obtain ⟨z,m,l,k⟩ := s.go.2.2
  have zx : z = x := by
    by_contra n
    exact k.1 (s.only z ⟨m,l,y,s.go.1,s.go.2.1,k.symm⟩ n).symm
  exact zx ▸ k.symm

theorem waiting : Waiting E Q N P x A A := s.ring.wait s.pos.best.first s.pos.best.miss

theorem ym : y ∈ path E N P x A := mem_erase.mpr ⟨s.ne,mem_mark.mpr s.go.1⟩

theorem types (h : Near E N P (insert x A) v) : Low4 E Q N v ∨ Tall E Q N v := by
  have a := s.pos.b
  have r := (s.pos.best.toState.move h).can
  have := lower a.wf a.rows a.fail r
  have := a.degree _ r
  by_cases l : deg E Q N v = 4
  · exact .inl ⟨r,l⟩
  exact .inr ⟨r,by omega⟩

theorem noLL (m : v ∈ path E N P x A) (n : u ∈ path E N P x A)
    (a : Low4 E Q N v) (b : Low4 E Q N u) (e : OAdj E v u) : False := by
  obtain ⟨i,l⟩ := mem_erase.mp m
  obtain ⟨j,k⟩ := mem_erase.mp n
  have av := mem_mark.mp l
  have au := mem_mark.mp k
  exact e.1 ((s.only v ⟨av,a,u,au,b,e⟩ i).trans (s.only u ⟨au,b,v,av,a,e.symm⟩ j).symm)

theorem stripe : Stripe E Q N P A (path E N P x A) := by
  have w := s.waiting
  have m (z) (k : z ∈ path E N P x A) := mem_mark.mp (mem_erase.mp k).2
  refine ⟨w.sub,w.shut,s.ring.empty.mono_left (erase_subset _ _),fun z h => s.types (m _ h),?_⟩
  intro e l
  obtain ⟨h,k⟩ := mem_inside.mp l
  obtain ⟨a,p⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (s.pos.b.wf _ h))
  have he := mem_inside.mpr ⟨h,k.trans (w.sub.trans (subset_insert x A))⟩
  obtain ⟨b,ne,eq⟩ := s.ring.pair (m a (k p)) he p
  have q : b ∈ e := by rw [eq]; simp
  have t : OAdj E a b := ⟨ne.symm,eq ▸ h⟩
  rcases s.types (m _ (k p)) with al|al <;> rcases s.types (m _ (k q)) with bl|bl
  · exact (s.noLL (k p) (k q) al bl t).elim
  · exact ⟨a,p,b,q,al,bl⟩
  · exact ⟨b,q,a,p,bl,al⟩
  exact (s.pos.b.indep a b al.1 bl.1 al.2 bl.2 t).elim

theorem triangle (a : OAdj E x v) (b : OAdj E y v) (m : v ∈ path E N P x A) :
    path E N P x A = {y,v} := by
  refine Subset.antisymm ?_ (insert_subset s.ym (singleton_subset_iff.mpr m))
  intro z n
  by_contra bad
  simp at bad
  obtain ⟨zx,hz⟩ := mem_erase.mp n
  obtain ⟨c,k,d,_⟩ := (mem_mark.mp hz).2
  have ax : x ∈ (insert x A).erase z := mem_erase.mpr ⟨zx.symm,mem_insert_self _ _⟩
  have ay : y ∈ (insert x A).erase z := mem_erase.mpr ⟨Ne.symm bad.1,s.go.1.1⟩
  have av : v ∈ (insert x A).erase z := mem_erase.mpr
    ⟨Ne.symm bad.2,(mem_mark.mp (mem_erase.mp m).2).1⟩
  have xy := col_pair d (mem_inside.mpr ⟨s.adj.2,pair_subset_of_mem ax ay⟩)
  have xv := col_pair d (mem_inside.mpr ⟨a.2,pair_subset_of_mem ax av⟩)
  have yv := col_pair d (mem_inside.mpr ⟨b.2,pair_subset_of_mem ay av⟩)
  have := k x; have := k y; have := k v
  omega
end Last
end Moon.InnerProof.Walk

end

/-! ## MoonEnd.Last -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof.Walk
variable {V : Type} [DecidableEq V] {Q U A B C I J : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {x y z w h i j k l p q r t a b g : V} {P T : Fin 2 ↪ V}

variable {u v : V}
variable [Fintype V]
namespace Last
variable (s : Last E Q N P T x y A B)
include s

theorem short (h : v ∈ path E N P x A)
    (_hi : Tall E Q N v) (one : ∀ u ∈ path E N P x A, Tall E Q N u → u = v) :
    path E N P x A = {y,v} ∧ OAdj E x v ∧ OAdj E y v := by
  have a := s.pos.best.first
  have b := s.go.1
  obtain ⟨j,jy,jx,jm,je⟩ := s.ring.other a
    (mem_inside.mpr ⟨s.adj.2,pair_subset_of_mem a.1 b.1⟩) s.ne
  have ex : OAdj E x j := ⟨jx.symm,(mem_inside.mp je).1⟩
  have tj : Tall E Q N j := (s.types jm).resolve_left
    (fun l => jy (s.only j ⟨jm,l,x,a,s.pos.low,ex.symm⟩ jx))
  have jv := one j (mem_erase.mpr ⟨jx,mem_mark.mpr jm⟩) tj
  subst j
  obtain ⟨k,kx,ky,km,ke⟩ := s.ring.other b
    (mem_inside.mpr ⟨s.adj.symm.2,pair_subset_of_mem b.1 a.1⟩) s.ne.symm
  have ey : OAdj E y k := ⟨ky.symm,(mem_inside.mp ke).1⟩
  have tk : Tall E Q N k := (s.types km).resolve_left
    (fun l => ky (s.only k ⟨km,l,y,b,s.go.2.1,ey.symm⟩ kx))
  have kv := one k (mem_erase.mpr ⟨kx,mem_mark.mpr km⟩) tk
  subst k
  exact ⟨s.triangle ex ey h,ex,ey⟩

theorem long (h : v ∈ path E N P x A)
    (hi : Tall E Q N v) (l : u ∈ path E N P x A) (hu : Tall E Q N u) (ne : v ≠ u) :
    ∃ j w, j ≠ x ∧ j ≠ y ∧ v ≠ w ∧ Near E N P (insert x A) j ∧
      Near E N P (insert x A) w ∧ Low4 E Q N j ∧ Tall E Q N w ∧ OAdj E j v ∧ OAdj E j w := by
  have mv := mem_mark.mp (mem_erase.mp h).2
  obtain ⟨a,b,n,av,bv,ma,mb,ea,eb,_⟩ := s.ring.pairs mv
  have va : OAdj E v a := ⟨av.symm,(mem_inside.mp ea).1⟩
  have vb : OAdj E v b := ⟨bv.symm,(mem_inside.mp eb).1⟩
  have no (e : OAdj E x v) (k : OAdj E y v) : False := by
    rw [s.triangle e k h] at l
    have uy : u ≠ y := by rintro rfl; have := s.go.2.1.2; have := hu.2; omega
    simp [uy,ne.symm] at l
  obtain ⟨j,jx,jy,mj,e⟩ : ∃ j, j ≠ x ∧ j ≠ y ∧ Near E N P (insert x A) j ∧ OAdj E j v := by
    by_cases z : a = x ∨ a = y
    · by_cases t : b = x ∨ b = y
      · rcases z with rfl|rfl <;> rcases t with rfl|rfl
        · contradiction
        · exact (no va.symm vb.symm).elim
        · exact (no vb.symm va.symm).elim
        contradiction
      exact ⟨b,by grind,by grind,mb,vb.symm⟩
    exact ⟨a,by grind,by grind,ma,va.symm⟩
  have low := (s.types mj).resolve_right (fun high =>
    s.pos.b.indep _ _ high.1 hi.1 high.2 hi.2 e)
  obtain ⟨w,wv,wj,mw,edge⟩ := s.ring.other mj
    (mem_inside.mpr ⟨e.2,pair_subset_of_mem mj.1 mv.1⟩) e.1.symm
  have k : OAdj E j w := ⟨wj.symm,(mem_inside.mp edge).1⟩
  exact ⟨j,w,jx,jy,wv.symm,mj,mw,low,(s.types mw).resolve_left
    (fun lw => jy (s.only j ⟨mj,low,w,mw,lw,k⟩ jx)),e,k⟩

theorem onlyEnd (h : v ∈ path E N P x A)
    (lo : Low4 E Q N v) (a : ∀ u ∈ path E N P x A, OAdj E v u → u = w) : v = y := by
  obtain ⟨vx,l⟩ := mem_erase.mp h
  have m := mem_mark.mp l
  obtain ⟨i,j,ne,n,k,r,t,u,z,_⟩ := s.ring.pairs m
  have e : OAdj E v i := ⟨n.symm,(mem_inside.mp u).1⟩
  have d : OAdj E v j := ⟨k.symm,(mem_inside.mp z).1⟩
  by_cases ix : i = x
  · subst i; exact s.only v ⟨m,lo,x,r,s.pos.low,e⟩ vx
  by_cases jx : j = x
  · subst j; exact s.only v ⟨m,lo,x,t,s.pos.low,d⟩ vx
  exact (ne ((a i (mem_erase.mpr ⟨ix,mem_mark.mpr r⟩) e).trans
    (a j (mem_erase.mpr ⟨jx,mem_mark.mpr t⟩) d).symm)).elim
end Last
end Moon.InnerProof.Walk

end
