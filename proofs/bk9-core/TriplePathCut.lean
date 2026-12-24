import TripleSaturated

/-! The small cut in TRIANGLE_CHANNELS.md, on the original labeled board. -/
namespace TripleSaturated.Board
open Finset
open scoped Classical
variable {V E U : Type} {D : Board V E U}
variable {K : Finset U} {S : Finset V} {d m t : V} {g h : U}

/-- A chosen port of the demand's guard has just the edges dm, mt. -/
structure PathPort (D : Board V E U) (K : Finset U) (d m t : V) (g : U) where
  guard : D.Guard K d g
  port : C
  last : E
  dm : d ≠ m
  tm : t ≠ m
  firstM : guard.row port ∈ D.inc m
  lastM : last ∈ D.inc m
  lastT : last ∈ D.inc t
  distinct : guard.row port ≠ last
  edges : D.slot g port = {guard.row port, last}

namespace PathPort
variable (a : D.PathPort K d m t g)

def Blocks (D : Board V E U) (d m t : V) (h : U) :=
  ∀ p, ∃ e ∈ D.slot h p, ∃ u ∈ ({d,m,t} : Finset V), ∃ v ∉ ({d,m,t} : Finset V),
    e ∈ D.inc u ∧ e ∈ D.inc v

include a

theorem other_label (b : Blocks D d m t h) : h ≠ g := by
  rintro rfl
  obtain ⟨e,he,u,_,v,hv,hu,ev⟩ := b a.port
  rw [a.edges,mem_insert,mem_singleton] at he
  have vn : v ≠ m := by rintro rfl; simp at hv
  have em : e ∈ D.inc m := by rcases he with rfl|rfl; exact a.firstM; exact a.lastM
  have f := D.ends m v e em ev vn
  rcases he with rfl|rfl
  · have dm := a.dm
    rw [D.ends m d _ a.firstM (a.guard.touch _) dm] at f
    simp [← f] at hv
  · have tm := a.tm
    rw [D.ends m t _ a.lastM a.lastT tm] at f
    simp [← f] at hv

omit a in
theorem forced (group : D.Together K S) (hd : d ∈ S)
    (out : ∃ y ∈ S, y ∉ ({d,m,t} : Finset V)) :
    ∃ h ∈ K, Blocks D d m t h := by
  let A : Finset V := {d,m,t}
  by_contra! bad
  have clear : D.Clear K (fun v => decide (v ∈ A)) := by
    intro i hi
    have no := bad i hi
    unfold Blocks at no
    push Not at no
    obtain ⟨p,hp⟩ := no
    refine ⟨p,fun e he u v eu ev => ?_⟩
    by_cases x : u ∈ A <;> by_cases y : v ∈ A
    · simp [x,y]
    · exact (hp e he u x v y eu ev).elim
    · exact (hp e he v y u x ev eu).elim
    · simp [x,y]
  obtain ⟨y,hy,ey⟩ := out
  have z := group _ clear _ hd _ hy
  change y ∉ A at ey
  have ed : d ∈ A := by simp [A]
  simp [ed,ey] at z

theorem three (live : h ∈ K) (b : Blocks D d m t h)
    (P : E → Prop) [DecidablePred P] (hp : ∀ e, D.label e = h → P e) :
    3 ≤ ((D.inc m).filter P).card + ((D.inc t).filter P).card := by
  have bb := b
  choose row slot u inside v _ hit _ using bb
  have lab (p) : D.label (row p) = h := ((D.uses _ _ _).mp (slot p)).1
  have inj : Function.Injective row := Function.LeftInverse.injective
    (show Function.LeftInverse D.port row from fun p => ((D.uses _ _ _).mp (slot p)).2)
  have sub : univ.image row ⊆ (D.inc m).filter P ∪ (D.inc t).filter P := by
    intro e he
    obtain ⟨p,_,rfl⟩ := mem_image.mp he
    have hu := hit p
    have i := inside p
    simp only [mem_insert,mem_singleton] at i
    rcases i with i|i|i <;> rw [i] at hu
    · exact (a.other_label b ((lab p).symm.trans
        (a.guard.only hu (by rw [lab]; exact live)))).elim
    · exact mem_union_left _ (mem_filter.mpr ⟨hu,hp _ (lab p)⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hu,hp _ (lab p)⟩)
  have w := (card_le_card sub).trans (card_union_le _ _)
  rw [card_image_of_injective _ inj,card_univ] at w
  exact w

theorem last_label : D.label a.last = g := by
  have l : a.last ∈ D.slot g a.port := by rw [a.edges]; simp
  exact ((D.uses _ _ _).mp l).1

omit a in
private theorem separate (s : Finset E) (P Q : E → Prop)
    [DecidablePred P] [DecidablePred Q] (no : ∀ e, P e → Q e → False) :
    (s.filter P).card + (s.filter Q).card ≤ s.card := by
  have sub : s.filter Q ⊆ s.filter (fun e => ¬ P e) := by
    intro e he
    obtain ⟨i,q⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨i,fun p => no e p q⟩
  exact (Nat.add_le_add_left (card_le_card sub) _).trans
    (card_filter_add_card_filter_not P).le

theorem unique_blocker (group : D.Together K S) (hd : d ∈ S)
    (out : ∃ y ∈ S, y ∉ ({d,m,t} : Finset V)) :
    ∃! i, i ∈ K ∧ Blocks D d m t i := by
  obtain ⟨i,hi,bi⟩ := forced group hd out
  refine ⟨i,⟨hi,bi⟩,?_⟩
  rintro j ⟨hj,bj⟩
  by_contra ne
  let R := fun e => D.label e ≠ g
  let P := fun e => D.label e = i
  let Q := fun e => D.label e = j
  have sep (s : Finset E) :
      (s.filter P).card + (s.filter Q).card ≤ (s.filter R).card := by
    have eqP : (s.filter R).filter P = s.filter P := by
      ext e
      simp only [mem_filter, P, R]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2 ▸ a.other_label bi⟩,h.2⟩⟩
    have eqQ : (s.filter R).filter Q = s.filter Q := by
      ext e
      simp only [mem_filter, Q, R]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2 ▸ a.other_label bj⟩,h.2⟩⟩
    rw [← eqP,← eqQ]
    exact separate _ _ _ (fun _ ei ej => ne (ej.symm.trans ei))
  have hitM : ({a.guard.row a.port,a.last} : Finset E) ⊆
      (D.inc m).filter (fun e => D.label e = g) := by
    intro e he
    simp only [mem_insert,mem_singleton] at he
    rcases he with rfl|rfl
    · exact mem_filter.mpr ⟨a.firstM,a.guard.label _⟩
    · exact mem_filter.mpr ⟨a.lastM,a.last_label⟩
  have hitT := card_pos.mpr (show ((D.inc t).filter fun e => D.label e = g).Nonempty
    from ⟨a.last,mem_filter.mpr ⟨a.lastT,a.last_label⟩⟩)
  have two := card_le_card hitM
  rw [card_pair a.distinct] at two
  have lim (w : V) := (separate (D.inc w) (fun e => D.label e = g) R
    (fun _ eq n => n eq)).trans (D.degree w)
  have cm := (sep (D.inc m)).trans (show ((D.inc m).filter R).card ≤ 2 by
    have := lim m; omega)
  have ct := (sep (D.inc t)).trans (show ((D.inc t).filter R).card ≤ 3 by
    have := lim t; omega)
  have x := a.three hi bi P (fun _ e => e)
  have y := a.three hj bj Q (fun _ e => e)
  omega


/-- A monochromatic blocker must touch both vertices. Its color is
different from the last edge, with at most one incidence of that color
at the pair left for all other guards combined. -/
theorem opposite (live : h ∈ K) (b : Blocks D d m t h) (col : E → C) (x : C)
    (cap : ∀ v, ((D.inc v).filter fun e => col e = x).card ≤ 2)
    (mono : ∀ e, D.label e = h → col e = x) :
    col a.last ≠ x ∧
    (∃ e ∈ D.inc m, D.label e = h) ∧ (∃ e ∈ D.inc t, D.label e = h) ∧
    ((D.inc m).filter fun e => col e = x ∧ D.label e ≠ h).card +
    ((D.inc t).filter fun e => col e = x ∧ D.label e ≠ h).card ≤ 1 := by
  let P := fun e => D.label e = h
  let Q := fun e => col e = x ∧ D.label e ≠ h
  have lim (v : V) : ((D.inc v).filter P).card + ((D.inc v).filter Q).card ≤ 2 := by
    let W := (D.inc v).filter fun e => col e = x
    have eqP : W.filter P = (D.inc v).filter P := by
      ext e
      simp only [W,mem_filter,P]
      exact ⟨fun f => ⟨f.1.1,f.2⟩,fun f => ⟨⟨f.1,mono e f.2⟩,f.2⟩⟩
    have eqQ : W.filter Q = (D.inc v).filter Q := by
      ext e
      simp only [W,mem_filter,Q]
      exact ⟨fun f => ⟨f.1.1,f.2⟩,fun f => ⟨⟨f.1,f.2.1⟩,f.2⟩⟩
    rw [← eqP,← eqQ]
    exact (separate W P Q (fun _ eq n => n.2 eq)).trans (cap v)
  have cm := lim m
  have ct := lim t
  have big := a.three live b P (fun _ e => e)
  have left : ((D.inc m).filter Q).card + ((D.inc t).filter Q).card ≤ 1 := by omega
  have touch (v : V) (pos : 0 < ((D.inc v).filter P).card) :
      ∃ e ∈ D.inc v, D.label e = h := by
    obtain ⟨e,he⟩ := card_pos.mp pos
    exact ⟨e,mem_filter.mp he⟩
  refine ⟨?_,touch m (by omega),touch t (by omega),left⟩
  intro eq
  have q : Q a.last := ⟨eq,fun f => a.other_label b (f.symm.trans a.last_label)⟩
  have pos (v : V) (hv : a.last ∈ D.inc v) : 0 < ((D.inc v).filter Q).card :=
    card_pos.mpr ⟨a.last,mem_filter.mpr ⟨hv,q⟩⟩
  have := pos m a.lastM
  have := pos t a.lastT
  omega

#print axioms unique_blocker
#print axioms opposite
end PathPort
end TripleSaturated.Board
