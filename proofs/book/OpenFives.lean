import ClosedArrows
import SwingPairs

/-! # A return paid for by a repeated colour

If a swing only trades one five for another, the two fives together
are closed. Delete the path and put zero on its three vertices.
All other arrows in the two fives can keep their inequalities.
-/
namespace ThreeEdges.Slots
open Finset SimpleGraph BK9 BK9.V3
open scoped Classical
variable {V : Type} [DecidableEq V] {H W B A D : Finset V}
  {f g : Head V} {s t : V × Bool} {J : V × Bool → V × Bool → V → Prop}

def Relax (f : Head V) (J : V × Bool → V × Bool → V → Prop)
    (A : Finset V) (c : V → ℕ) :=
  ∀ e, e.1 ∈ A → f e ∈ A → e.1 ≠ f e → c e.1 = c (f e) →
    ∃ s t z, J s t z ∧ (e = s ∨ e = t) ∧ s.1 ∈ A ∧ z ∈ A ∧ f s ∈ A ∧
      c s.1 = c z ∧ c s.1 = c (f s)

def Region (f : Head V) (J : V × Bool → V × Bool → V → Prop) (A : Finset V) :=
  Shut f A ∧ ∃ c : V → ℕ, (∀ x ∈ A, c x < 4) ∧ Relax f J A c

omit [DecidableEq V] in
theorem transfer {c d : V → ℕ} {e : V × Bool}
    (r : Relax f J A c) (sub : A ⊆ D) (same : ∀ x ∈ A, d x = c x)
    (m : e.1 ∈ A) (a : f e ∈ A) (n : e.1 ≠ f e) (eq : d e.1 = d (f e)) :
    ∃ s t z, J s t z ∧ (e = s ∨ e = t) ∧ s.1 ∈ D ∧ z ∈ D ∧ f s ∈ D ∧
      d s.1 = d z ∧ d s.1 = d (f s) := by
  rw [same _ m,same _ a] at eq
  obtain ⟨u,v,w,j,p,i,k,l,y,z⟩ := r e m a n eq
  exact ⟨u,v,w,j,p,sub i,sub k,sub l,by rw [same _ i,same _ k,y],by rw [same _ i,same _ l,z]⟩

theorem join_keep {c : V → ℕ} (u : Shut f A) (i : ∀ x ∈ A, c x < 4)
    (p : Relax f J A c) (b : Region f J B) (sep : Disjoint A B) :
    Shut f (A ∪ B) ∧ ∃ l : V → ℕ, (∀ x ∈ A, l x = c x) ∧
      (∀ x ∈ A ∪ B, l x < 4) ∧ Relax f J (A ∪ B) l := by
  obtain ⟨v,d,k,q⟩ := b
  let l := fun x => if x ∈ A then c x else d x
  have ca (x) (m : x ∈ A) : l x = c x := ite_eq_left m
  have cb (x) (m : x ∈ B) : l x = d x := ite_eq_right (disjoint_left.mp sep.symm m)
  refine ⟨fun e h => mem_union.mpr ((mem_union.mp h).imp (u e) (v e)),l,ca,?_,?_⟩
  · intro x h
    rcases mem_union.mp h with a|b
    · rw [ca x a]; exact i x a
    rw [cb x b]; exact k x b
  intro e h _ n eq
  rcases mem_union.mp h with a|b
  · exact transfer p subset_union_left ca a (u e a) n eq
  exact transfer q subset_union_right cb b (v e b) n eq

theorem split_region (h : Five f W) (a : s.1 ∈ W) (edge : f t ∈ W)
    (fix : ∀ u, u ≠ s → u ≠ t → g u = f u)
    (j : J s t t.1) (k : Five g B) (b : t.1 ∈ B) (dis : Disjoint B W) :
    Region f J (W ∪ B) := by
  have sa : s.1 ∉ B := fun m => disjoint_left.mp dis m a
  have tb : t.1 ∉ W := fun m => disjoint_left.mp dis b m
  have into (e) (m : e.1 ∈ B) (n : e ≠ t) : g e = f e :=
    fix e (by rintro rfl;contradiction) n
  obtain ⟨c,i,x,y,p⟩ := h.openAt a
  obtain ⟨l,r,z,_,q⟩ := k.openAt b
  let w := fun u => if u ∈ W then c u else l u
  have ca (u) (m : u ∈ W) : w u = c u := ite_eq_left m
  have cb (u) (m : u ∈ B) : w u = l u := ite_eq_right (disjoint_left.mp dis m)
  refine ⟨?_,w,?_,?_⟩
  · intro e m
    rcases mem_union.mp m with u|u
    · exact mem_union_left _ (h.inside u).1
    by_cases n : e = t
    · rw [n]; exact mem_union_left _ edge
    rw [← into e u n]
    exact mem_union_right _ (k.inside u).1
  · intro u m
    rcases mem_union.mp m with a|b
    · rw [ca u a]; exact i u a
    rw [cb u b]; exact r u b
  intro e m _ _ eq
  have v := (h.inside a).1
  refine ⟨s,t,t.1,j,?_,mem_union_left _ a,mem_union_right _ b,mem_union_left _ v,
    by rw [ca _ a,cb _ b,x,z],by rw [ca _ a,ca _ v,x,y]⟩
  rcases mem_union.mp m with u|u
  · left
    by_contra n
    rw [ca _ u,ca _ (h.inside u).1] at eq
    exact p _ u n eq
  right
  by_contra n
  rw [← into e u n,cb _ u,cb _ (k.inside u).1] at eq
  exact q _ u n eq


theorem Swing.region (h : Five f W) (a : s.1 ∈ W) (d : Swing f g s t)
    (j : J s t t.1) (k : Five g B) (b : t.1 ∈ B) : Region f J (W ∪ B) :=
  split_region h a (by rwa [d.edge]) d.fix j k b (d.avoids h a k)

theorem cover_keep [Fintype V] {U : Finset V} {c₀ : V → ℕ}
    (sub : U ⊆ H) (k₀ : ∀ x ∈ U, c₀ x < 4) (idle : ∀ e, e.1 ∈ U → f e = e.1)
    (repair : ∀ A, Shut f A → ∀ W ∈ fives H f, Disjoint A W →
      ∃ B ⊆ H, Disjoint A B ∧ Region f J (W ∪ B)) :
    ∃ c : V → ℕ, (∀ x ∈ U, c x = c₀ x) ∧ (∀ x ∈ H, c x < 4) ∧ Relax f J H c := by
  classical
  let ready (C : Finset V) := U ⊆ C ∧ Shut f C ∧ ∃ c : V → ℕ,
    (∀ x ∈ U, c x = c₀ x) ∧ (∀ x ∈ C, c x < 4) ∧ Relax f J C c
  have start : ready U := ⟨Subset.rfl,fun e a => by rwa [idle e a],c₀,fun _ _ => rfl,k₀,
    fun e a _ n => (n (idle e a).symm).elim⟩
  obtain ⟨A,h,top⟩ := exists_max_image (H.powerset.filter ready) card
    ⟨U,mem_filter.mpr ⟨mem_powerset.mpr sub,start⟩⟩
  obtain ⟨s,ua,sh,c,same,kc,p⟩ := mem_filter.mp h
  have inc := mem_powerset.mp s
  have none : ∀ W ⊆ H \ A, ¬Five f W := by
    intro W u five
    have i := u.trans sdiff_subset
    have dis : Disjoint A W := disjoint_left.mpr fun _ m n => (mem_sdiff.mp (u n)).2 m
    have m := in_fives.mpr (show W ⊆ H ∧ Five f W from ⟨i,five⟩)
    obtain ⟨B,k,ab,l⟩ := repair A sh W m dis
    obtain ⟨cl,d,keep,ok,rel⟩ := join_keep sh kc p l (disjoint_union_right.mpr ⟨dis,ab⟩)
    have more : ready (A ∪ (W ∪ B)) := ⟨ua.trans subset_union_left,cl,d,
      fun x a => (keep x (ua a)).trans (same x a),ok,rel⟩
    have large := top _ (mem_filter.mpr ⟨mem_powerset.mpr
      (union_subset inc (union_subset i k)),more⟩)
    obtain ⟨x,a⟩ := card_pos.mp (show 0 < W.card by rw [five.1];decide)
    exact disjoint_left.mp dis.symm a ((eq_of_subset_of_card_le subset_union_left large).ge
      (mem_union_right _ (mem_union_left B a)))
  obtain ⟨l,e,u,q⟩ := outside disjoint_sdiff none c
  refine ⟨l,fun x a => (e x (ua a)).trans (same x a),fun x m => ?_,?_⟩
  · by_cases n : x ∈ A
    · rw [e _ n]; exact kc _ n
    exact u _ (mem_sdiff.mpr ⟨m,n⟩)
  intro v m a n eq
  by_cases i : v.1 ∈ A
  · exact transfer p inc e i (sh _ i) n eq
  exact (q v (mem_sdiff.mpr ⟨m,i⟩) (by rwa [union_sdiff_of_subset inc]) n eq).elim

theorem cover [Fintype V]
    (repair : ∀ A, Shut f A → ∀ W ∈ fives H f, Disjoint A W →
      ∃ B ⊆ H, Disjoint A B ∧ Region f J (W ∪ B)) :
    ∃ c : V → ℕ, (∀ x ∈ H, c x < 4) ∧ Relax f J H c := by
  obtain ⟨c,_,k,p⟩ := cover_keep (empty_subset H) (c₀ := fun _ => 0)
    (by simp) (by simp) repair
  exact ⟨c,k,p⟩

theorem Swing.repair (m : W ∈ fives H f) (a : s.1 ∈ W) (sh : Shut f A)
    (dis : Disjoint A W) (d : Swing f g s t) (le : (fives H f).card ≤ (fives H g).card)
    (j : J s t t.1) : ∃ B ⊆ H, Disjoint A B ∧ Region f J (W ∪ B) := by
  have five := (in_fives.mp m).2
  obtain ⟨B,v,b,_⟩ := d.successor m a le
  obtain ⟨k,l⟩ := in_fives.mp v
  have sa := disjoint_left.mp dis.symm a
  have ta : t.1 ∉ A := fun z => sa (d.edge ▸ sh _ z)
  have old : Shut g A := by
    intro e eA
    rw [d.fix e (by rintro rfl;contradiction) (by rintro rfl;contradiction)]
    exact sh e eA
  have ab : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x ax bx
    exact ta (l.trapped (e := t) (fun e q _ => old e q)
      ⟨x,mem_inter.mpr ⟨bx,ax⟩⟩ b)
  exact ⟨B,k,ab,d.region five a j l b⟩

/-- One reversible path per five suffices when a monochromatic path
is also a success. No degree hypothesis on the fixed edges is needed. -/
theorem open_fives [Fintype V]
    (move : ∀ W ∈ fives H f, ∃ s t g, s.1 ∈ W ∧ J s t t.1 ∧ Swing f g s t ∧
      (fives H f).card ≤ (fives H g).card) :
    ∃ c : V → ℕ, (∀ x ∈ H, c x < 4) ∧ Relax f J H c := by
  apply cover
  intro A sh W m dis
  obtain ⟨s,t,g,a,j,d,le⟩ := move W m
  exact d.repair m a sh dis le j

namespace Layout
variable {T : Type} {G : SimpleGraph V} (L : Layout G H T)

def Joint (k : T → Bool) (s t : V × Bool) (z : V) :=
  z = t.1 ∧ ∃ j, s = L.tail (j,k j) ∧ t = L.tail (j,!k j)

theorem relax [Fintype V] [Fintype T]
    (base : ∀ W ⊆ H, W.card = 5 → ¬ CliqueOn G W) :
    ∃ k, ∃ c : V → ℕ, (∀ x ∈ H, c x < 4) ∧ Relax (L.run k) (L.Joint k) H c := by
  classical
  obtain ⟨k,_,best⟩ := exists_min_image univ (fun k => (fives H (L.run k)).card)
    ⟨fun _ => false,mem_univ _⟩
  refine ⟨k,open_fives ?_⟩
  intro W m
  obtain ⟨i,h⟩ := in_fives.mp m
  have hit : ∃ p, (L.tail p).1 ∈ W := by
    by_contra! miss
    have old (e : V × Bool) (l : e.1 ∈ W) : G.Adj e.1 (L.run k e) := by
      have free : e ∉ Set.range L.tail := by rintro ⟨p,rfl⟩;exact miss _ l
      have ne := (h.inside l).2
      rw [L.stays k e free] at ne ⊢
      exact (L.old e free).resolve_left ne.symm
    apply base W i h.1
    intro x a y b n
    rcases (h.2 x a y b n).2 with ⟨r,l⟩|⟨r,l⟩
    · exact l ▸ old (x,r) a
    exact l ▸ (old (y,r) b).symm
  obtain ⟨⟨j,r⟩,a⟩ := hit
  obtain ⟨l,d⟩ := L.change k j
  refine ⟨_,_,_,?_,⟨rfl,j,rfl,rfl⟩,d,best l (mem_univ l)⟩
  by_cases e : r = k j
  · rwa [← e]
  have eq : (!r) = k j := by cases r <;> cases z : k j <;> simp_all
  have u := (h.inside a).1
  rwa [path,ite_eq_right e,eq] at u


/-- On each selected path either both comparisons hold or all three
colours agree. In the latter case one of the two rows has a repeat. -/
theorem split_paths [Fintype V] [Fintype T]
    (base : ∀ W ⊆ H, W.card = 5 → ¬ CliqueOn G W) :
    ∃ c : V → ℕ, (∀ x ∈ H, c x < 4) ∧
      (∀ x ∈ H, ∀ y ∈ H, G.Adj x y → c x ≠ c y) ∧
      ∀ j, ∃ i, let x := (L.tail (j,i)).1
                let y := (L.tail (j,!i)).1
                let v := L.target (j,i)
                x ∈ H → y ∈ H → v ∈ H → x ≠ y → x ≠ v →
                (c x ≠ c y ∧ c x ≠ c v) ∨ c y = c v := by
  obtain ⟨k,c,b,p⟩ := L.relax base
  have paid (e : V × Bool) (a : e.1 ∈ H) (m : L.run k e ∈ H) (n : e.1 ≠ L.run k e)
      (eq : c e.1 = c (L.run k e)) :
      ∃ j, (e = L.tail (j,k j) ∨ e = L.tail (j,!k j)) ∧
        c (L.tail (j,!k j)).1 = c (L.target (j,k j)) := by
    obtain ⟨_,_,_,⟨rfl,j,rfl,rfl⟩,r,_,_,_,h,l⟩ := p e a m n eq
    rw [path,ite_eq_left rfl] at l
    exact ⟨j,r,h.symm.trans l⟩
  have fixed (e : V × Bool) (u : e ∉ Set.range L.tail) (a : e.1 ∈ H)
      (m : L.fixed e ∈ H) (n : e.1 ≠ L.fixed e) : c e.1 ≠ c (L.fixed e) := by
    rw [← L.stays k e u] at m n ⊢
    intro eq
    obtain ⟨j,r,_⟩ := paid e a m n eq
    exact u (r.elim (fun v => ⟨_,v.symm⟩) (fun v => ⟨_,v.symm⟩))
  refine ⟨c,b,?_,fun j => ⟨k j,?_⟩⟩
  · intro x a y m g
    obtain ⟨e,u,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := L.covers x a y m g
    · exact fixed _ u a m g.ne
    exact (fixed _ u m a g.ne.symm).symm
  intro x y v a m q n l
  have rep (i) (u : (L.tail (j,i)).1 ∈ H) (w : L.run k (L.tail (j,i)) ∈ H)
      (d : (L.tail (j,i)).1 ≠ L.run k (L.tail (j,i)))
      (eq : c (L.tail (j,i)).1 = c (L.run k (L.tail (j,i)))) : c y = c v := by
    obtain ⟨r,h,z⟩ := paid _ u w d eq
    have t : j = r := h.elim (fun e => congrArg Prod.fst (L.inj e))
      (fun e => congrArg Prod.fst (L.inj e))
    subst r
    exact z
  by_cases e : c x = c y
  · right
    have h := rep (!k j) m
    rw [path,ite_eq_right (by simp),Bool.not_not] at h
    exact h a n.symm e.symm
  by_cases d : c x = c v
  · right
    have h := rep (k j) a
    rw [path,ite_eq_left rfl] at h
    exact h q l d
  exact Or.inl ⟨e,d⟩

end Layout
end ThreeEdges.Slots
