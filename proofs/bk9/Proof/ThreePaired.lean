import IsolatedTips

/-! # The paired case on a low edge, XV §4 -/

namespace BK9.V3.MarkReduction
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G K : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel K.Adj] {S R Z : Finset V}
    {t : V → Finset V} {m : V → V} {E : V → Prop}
    {x y z u v a b c i j k : V}
    (p : MarkReduction G S Z t m K R)
    (cl : CliqueOn K R)
include p cl

theorem sees_three
    (paired : ∀ {x a}, x ∈ Z → markRep Z m x a → PairedHigh G S a)
    (hx : x ∈ Z) (hy : y ∈ Z) (hz : z ∈ Z) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hu : u ∈ R \ Z) :
    ∃ a b c, markRep Z m x a ∧ markRep Z m y b ∧ markRep Z m z c ∧ SeesThree G S u a b c := by
  obtain ⟨a,xa,ua⟩ := p.residual_tip cl hu hx
  obtain ⟨b,yb,ub⟩ := p.residual_tip cl hu hy
  obtain ⟨c,zc,uc⟩ := p.residual_tip cl hu hz
  exact ⟨a,b,c,xa,yb,zc,p.tips_distinct hx hy xy xa yb,p.tips_distinct hx hz xz xa zc,
    p.tips_distinct hy hz yz yb zc,paired hx xa,paired hy yb,paired hz zc,ua,ub,uc⟩

/-- A mark for a nonexceptional high which sees u and also has a high
neighbour. Its two external contacts are thereby determined. -/
def freeAt (G : SimpleGraph V) [DecidableRel G.Adj]
    (R Z : Finset V) (m : V → V) (E : V → Prop) (u x : V) : Prop :=
  ∃ a, markRep Z m x a ∧ ¬ E a ∧ G.Adj u a ∧ ∃ y ∈ Z, y ∈ tipContacts G Z m R a

omit cl in
theorem free_pair (slots : ReservedOn G S E)
    (cov : ∀ u, HighAt G S u → ∃ z ∈ Z, markRep Z m z u)
    (low : u ∈ lowPart G 4 S) (low' : v ∈ lowPart G 4 S)
    (uv : G.Adj u v) (su : SeesThree G S u a b c) (sv : SeesThree G S v i j k) :
    ∃ A ⊆ Z, A.card = 2 ∧ ∀ x ∈ A, freeAt G R Z m E u x := by
  have part {w} (hw : w ∈ ({a,b,c} : Finset V)) : HighAt G S w ∧ G.Adj u w := by
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact ⟨su.ha.1,su.ua⟩
    · exact ⟨su.hb.1,su.ub⟩
    · exact ⟨su.hc.1,su.uc⟩
  obtain ⟨s,hs,r,hr,e,es,er⟩ := slots.completion low low' uv su sv
  obtain ⟨x,hx,xs⟩ := cov _ (part hs).1
  obtain ⟨y,hy,yr⟩ := cov _ (part hr).1
  have ne := ((p.lifts.edge _ (p.marks hx) _ (p.marks hy)).mpr ⟨_,_,xs,yr,e⟩).ne
  refine ⟨{x,y},insert_subset hx (singleton_subset_iff.mpr hy),card_pair ne,?_⟩
  intro z hz
  rcases mem_insert.mp hz with rfl | hz
  · exact ⟨s,xs,es,(part hs).2,y,hy,mem_tipContacts.mpr ⟨p.marks hy,_,yr,e⟩⟩
  · rw [mem_singleton.mp hz]
    exact ⟨r,yr,er,(part hr).2,x,hx,mem_tipContacts.mpr ⟨p.marks hx,_,xs,e.symm⟩⟩

omit cl in
theorem free_disjoint (slots : TerminalSlots G S E) (hu : u ∈ R \ Z)
    (hv : v ∈ R \ Z) (uv : u ≠ v) (hx : x ∈ Z)
    (a : freeAt G R Z m E u x) (b : freeAt G R Z m E v x) : False := by
  obtain ⟨i,xi,ei,ui,y,hy,ct⟩ := a
  obtain ⟨j,xj,ej,vj,_⟩ := b
  obtain ⟨ur,ou⟩ := mem_sdiff.mp hu
  obtain ⟨vr,ov⟩ := mem_sdiff.mp hv
  by_cases eq : i = j
  · subst j
    have uct := (mem_tipContacts (Z := Z) (m := m)).mpr ⟨ur,u,.inl rfl,ui.symm⟩
    have vct := (mem_tipContacts (Z := Z) (m := m)).mpr ⟨vr,v,.inl rfl,vj.symm⟩
    have sub : ({u,v,y} : Finset V) ⊆ tipContacts G Z m R i :=
      insert_subset uct (insert_subset vct (singleton_subset_iff.mpr ct))
    have le := (card_le_card sub).trans (p.two_upper hx xi)
    rw [card_eq_three.mpr ⟨u,v,y,uv,fun e => ou (e.symm ▸ hy),fun e => ov (e.symm ▸ hy),rfl⟩] at le
    omega
  exact (slots.mandatory (p.pair_at hx xi xj eq)).elim ei ej

theorem paired_three_impossible (slots : ReservedOn G S E)
    (cov : ∀ u, HighAt G S u → ∃ z ∈ Z, markRep Z m z u)
    (paired : ∀ {x a}, x ∈ Z → markRep Z m x a → PairedHigh G S a)
    (size : R.card = 5) (three : Z.card = 3) : False := by
  have residual : (R \ Z).card = 2 := by rw [card_sdiff_of_subset p.marks,size,three]
  obtain ⟨u,v,uv,eq⟩ := card_eq_two.mp residual
  have hu : u ∈ R \ Z := by rw [eq]; simp
  have hv : v ∈ R \ Z := by rw [eq]; simp
  have low := p.residual_low cl hu size
  have low' := p.residual_low cl hv size
  have edge := p.residual_edge cl hu hv uv
  obtain ⟨x,y,z,xy,xz,yz,ez⟩ := card_eq_three.mp three
  obtain ⟨a,b,c,_,_,_,su⟩ := p.sees_three cl paired (show x ∈ Z by rw [ez]; simp)
    (show y ∈ Z by rw [ez]; simp) (show z ∈ Z by rw [ez]; simp) xy xz yz hu
  obtain ⟨i,j,k,_,_,_,sv⟩ := p.sees_three cl paired (show x ∈ Z by rw [ez]; simp)
    (show y ∈ Z by rw [ez]; simp) (show z ∈ Z by rw [ez]; simp) xy xz yz hv
  obtain ⟨A,az,sa,fa⟩ := p.free_pair slots cov low low' edge su sv
  obtain ⟨B,bz,sb,fb⟩ := p.free_pair slots cov low' low edge.symm sv su
  have dis : Disjoint A B := Finset.disjoint_left.mpr fun _ ha hb =>
    p.free_disjoint slots.toTerminalSlots hu hv uv (az ha) (fa _ ha) (fb _ hb)
  have le := card_le_card (union_subset az bz)
  rw [card_union_of_disjoint dis,sa,sb,three] at le
  omega

end BK9.V3.MarkReduction
