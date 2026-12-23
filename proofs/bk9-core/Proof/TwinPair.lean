import DensityExterior

/-! # Two degree-four vertices with the same closed neighbourhood -/

namespace BK9.V3
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S Q : Finset V} {x y a b c : V}

/-- Adjacent low vertices with equal sets of other neighbours. -/
structure LowTwins (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x y : V) : Prop where
  hx : x ∈ S
  hy : y ∈ S
  adj : G.Adj x y
  lx : degIn G S x = 4
  ly : degIn G S y = 4
  same : anchors G (S \ {x,y}) x = anchors G (S \ {x,y}) y

namespace LowTwins
variable (t : LowTwins G S x y)
include t

theorem pair_sub : ({x,y} : Finset V) ⊆ S := insert_subset t.hx (singleton_subset_iff.mpr t.hy)

theorem pair_clique : CliqueOn G {x,y} := by
  intro a ha b hb ne
  simp only [mem_insert,mem_singleton] at ha hb
  have := t.adj
  have := t.adj.symm
  grind

theorem pair_low : ({x,y} : Finset V) ⊆ lowPart G 4 S := by
  intro a ha
  refine mem_filter.mpr ⟨t.pair_sub ha, ?_⟩
  simp only [mem_insert,mem_singleton] at ha
  have := t.lx
  have := t.ly
  grind

theorem contacts : (anchors G (S \ {x,y}) x).card = 3 := by
  have h := degIn_union (G := G) (disjoint_sdiff (s := ({x,y} : Finset V)) (t := S)) x
  rw [union_sdiff_of_subset t.pair_sub,t.lx] at h
  have d := t.pair_clique.degIn_add_one (mem_insert_self ..)
  rw [card_pair t.adj.ne] at d
  change degIn G (S \ {x,y}) x = 3
  omega

theorem both (ha : a ∈ anchors G (S \ {x,y}) x) :
    a ∈ S ∧ a ≠ x ∧ a ≠ y ∧ G.Adj x a ∧ G.Adj y a := by
  obtain ⟨ha',ea⟩ := mem_anchors.mp ha
  rw [t.same] at ha
  have eb := (mem_anchors.mp ha).2
  exact ⟨(mem_sdiff.mp ha').1,ea.ne.symm,eb.ne.symm,ea,eb⟩

theorem four (ha : a ∈ anchors G (S \ {x,y}) x)
    (hb : b ∈ anchors G (S \ {x,y}) x) (ab : a ≠ b) :
    ({a,b,x,y} : Finset V) ⊆ S ∧ ({a,b,x,y} : Finset V).card = 4 ∧
      TwoConnOn G {a,b,x,y} ∧ (G.Adj a b → CliqueOn G {a,b,x,y}) := by
  obtain ⟨sa,ax,ay,xa,ya⟩ := t.both ha
  obtain ⟨sb,bx,by',xb,yb⟩ := t.both hb
  have xy := t.adj
  have support : ({a,b,x,y} : Finset V) ⊆ S := insert_subset sa (insert_subset sb t.pair_sub)
  have size : ({a,b,x,y} : Finset V).card = 4 := by
    rw [card_insert_of_notMem (by simp [ab,ax,ay]),card_insert_of_notMem (by simp [bx,by']),
      card_pair xy.ne]
  have all {u} (hu : u ∈ ({a,b,x,y} : Finset V)) :
      (u ≠ x → G.Adj x u) ∧ (u ≠ y → G.Adj y u) := by
    have := xy.symm
    simp only [mem_insert,mem_singleton] at hu
    grind
  have conn {D : Finset V} (sub : D ⊆ {a,b,x,y}) (center : x ∈ D ∨ y ∈ D) : ConnOn G D := by
    obtain ⟨z,hz,hub⟩ : ∃ z ∈ D, ∀ u ∈ D, u ≠ z → G.Adj z u := by
      rcases center with h | h
      · exact ⟨x,h,fun _ k => (all (sub k)).1⟩
      · exact ⟨y,h,fun _ k => (all (sub k)).2⟩
    intro u hu v hv
    by_cases uz : u = z
    · subst u
      by_cases vz : v = z
      · subst v; exact .refl
      · exact .single ⟨hub v hv vz,hv⟩
    have toz : Relation.ReflTransGen (fun i j => G.Adj i j ∧ j ∈ D) u z :=
      .single ⟨(hub u hu uz).symm,hz⟩
    by_cases vz : v = z
    · exact vz.symm ▸ toz
    · exact toz.tail ⟨hub v hv vz,hv⟩
  refine ⟨support,size,⟨conn Subset.rfl (.inl (by simp)),?_⟩,?_⟩
  · intro v _
    apply conn (erase_subset ..)
    have := xy.ne
    simp
    grind
  · intro e u hu v hv ne
    have := e.symm
    have := xa.symm
    have := xb.symm
    have := ya.symm
    have := yb.symm
    have := xy.symm
    simp only [mem_insert,mem_singleton] at hu hv
    grind

variable [Finite V]

theorem high_of_adj (m : DensityMinimum G S)
    (ha : a ∈ anchors G (S \ {x,y}) x) (hb : b ∈ anchors G (S \ {x,y}) x)
    (e : G.Adj a b) : 5 ≤ degIn G S a := by
  obtain ⟨qs,four,_,cl⟩ := t.four ha hb e.ne
  by_contra! small
  have h := t.both ha
  have d := m.critical.min_degree h.1
  have eq : degIn G S a = 4 := by omega
  have sub : ({a,x,y} : Finset V) ⊆ ({a,b,x,y} : Finset V).filter
      (fun w => degIn G S w = 4) := by
    intro w hw
    simp only [mem_filter,mem_insert,mem_singleton] at *
    have := t.lx
    have := t.ly
    grind
  have lt := (card_le_card sub).trans (m.two_lows qs (cl e) four)
  rw [card_insert_of_notMem (by simp [h.2.1,h.2.2.1]),card_pair t.adj.ne] at lt
  omega

theorem some_high (m : DensityMinimum G S)
    (ha : a ∈ anchors G (S \ {x,y}) x) (hb : b ∈ anchors G (S \ {x,y}) x)
    (ab : a ≠ b) : 5 ≤ degIn G S a ∨ 5 ≤ degIn G S b := by
  by_contra! low
  obtain ⟨qs,four,conn,_⟩ := t.four ha hb ab
  have la : a ∈ lowPart G 4 S := mem_filter.mpr ⟨(t.both ha).1,by
    have := m.critical.min_degree (t.both ha).1; omega⟩
  have lb : b ∈ lowPart G 4 S := mem_filter.mpr ⟨(t.both hb).1,by
    have := m.critical.min_degree (t.both hb).1; omega⟩
  rcases m.critical.low_gallai _ (insert_subset la (insert_subset lb t.pair_low)) conn with cl | cy
  · have e := cl a (by simp) b (by simp) ab
    have := t.high_of_adj m ha hb e
    omega
  · obtain ⟨k,hk⟩ := cy.1
    omega

theorem no_second (m : DensityMinimum G S) (ha : a ∈ anchors G (S \ {x,y}) x)
    (hb : b ∈ anchors G (S \ {x,y}) x) (hc : c ∈ anchors G (S \ {x,y}) x)
    (ac : a ≠ c) (bc : b ≠ c) (e : G.Adj a b) : ¬ G.Adj b c := by
  intro e'
  obtain ⟨qs,four,_,cl⟩ := t.four ha hb e.ne
  obtain ⟨cs,cx,cy,xc,yc⟩ := t.both hc
  have out : c ∈ S \ ({a,b,x,y} : Finset V) :=
    mem_sdiff.mpr ⟨cs,by simp [ac.symm,bc.symm,cx,cy]⟩
  have sub : ({b,x,y} : Finset V) ⊆ anchors G {a,b,x,y} c := by
    intro w hw
    simp only [mem_anchors,mem_insert,mem_singleton] at *
    have := xc.symm
    have := yc.symm
    have := e'.symm
    grind
  have lt := (card_le_card sub).trans (m.two_contacts qs (cl e) four out)
  have h := t.both hb
  rw [card_insert_of_notMem (by simp [h.2.1,h.2.2.1]),card_pair t.adj.ne] at lt
  omega

/-- There are always two nonadjacent contacts to merge while keeping the
third contact high. Degree five already suffices at the remaining contact. -/
theorem order (m : DensityMinimum G S) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ anchors G (S \ {x,y}) x = {a,b,c} ∧
      ¬ G.Adj a b ∧ 5 ≤ degIn G S c := by
  obtain ⟨a,b,c,ab,ac,bc,eq⟩ := card_eq_three.mp t.contacts
  have ha : a ∈ anchors G (S \ {x,y}) x := by simp [eq]
  have hb : b ∈ anchors G (S \ {x,y}) x := by simp [eq]
  have hc : c ∈ anchors G (S \ {x,y}) x := by simp [eq]
  by_cases e : G.Adj a b
  · exact ⟨b,c,a,bc,ab.symm,ac.symm,by rw [eq];ext; simp;tauto,
      t.no_second m ha hb hc ac bc e,t.high_of_adj m ha hb e⟩
  by_cases high : 5 ≤ degIn G S c
  · exact ⟨a,b,c,ab,ac,bc,eq,e,high⟩
  have hb' := (t.some_high m hb hc bc).resolve_right high
  have no : ¬ G.Adj a c := fun k => high (t.high_of_adj m hc ha k.symm)
  exact ⟨a,c,b,ac,ab,bc.symm,by rw [eq];ext; simp;tauto,no,hb'⟩

end LowTwins
end BK9.V3
