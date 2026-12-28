import TreeContacts

/-! # Precolouring two vertices outside a tree of fours -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}

omit [Fintype V] in
theorem add_degree (out : v ∉ T) :
    degIn J (insert v T) x = degIn J T x + if J.Adj x v then 1 else 0 := by
  by_cases e : J.Adj x v <;> simp [degIn,anchors,filter_insert,e,out]

omit [Fintype V] in
theorem inside_degree (j : Witness G X J W) (T : Finset V) (z : V) : degIn J T z ≤ degIn G T z := by
  exact card_le_card (fun _ h => mem_anchors.mpr ⟨(mem_anchors.mp h).1,j.edges (mem_anchors.mp h).2⟩)


omit [Fintype V] in
section
namespace Paint
variable {A B L R F : Finset V} {a d : V}

def cost (A E C : Finset V) := (A ∩ C).card + 3 * (E ∩ C).card

/-- One side of a bridge can afford to forbid this colour at its endpoint. -/
private theorem split_cost (dis : Disjoint L R) (ha : a ∈ L) (hd : d ∈ R)
    (cap : cost A E (L ∪ R) ≤ 5) :
    ∃ U D, E ⊆ U ∧ E ⊆ D ∧ cost A U L ≤ 5 ∧ cost A D R ≤ 5 ∧ (a ∈ U ∨ d ∈ D) := by
  have add (S : Finset V) : (S ∩ (L ∪ R)).card = (S ∩ L).card + (S ∩ R).card := by
    rw [inter_union_distrib_left, card_union_of_disjoint
      (dis.mono inter_subset_right inter_subset_right)]
  unfold cost at *
  rw [add, add] at cap
  by_cases h : (A ∩ L).card + 3 * (E ∩ L).card ≤ 2
  · refine ⟨insert a E,E,subset_insert ..,Subset.rfl,?_,by omega,.inl (mem_insert_self ..)⟩
    rw [insert_inter_of_mem ha]
    have := card_insert_le a (E ∩ L)
    omega
  refine ⟨E,insert d E,Subset.rfl,subset_insert ..,by omega,?_,.inr (mem_insert_self ..)⟩
  rw [insert_inter_of_mem hd]
  have := card_insert_le d (E ∩ R)
  omega

private theorem room (sz : C.card = 4) (no : ¬ C ⊆ A) (cap : cost A E C ≤ 5) :
    ∃ x ∈ C, x ∉ A ∪ E := by
  by_contra! h
  have sub : C ⊆ A ∪ E := fun _ hu => h _ hu
  have le := card_union_le (A ∩ C) (E ∩ C)
  rw [← union_inter_distrib_right,inter_eq_right.mpr sub,sz] at le
  unfold cost at cap
  have := card_lt_card (show A ∩ C ⊂ C from ⟨inter_subset_right,fun k => no (k.trans inter_subset_left)⟩)
  omega

private theorem choose_two (sz : C.card = 4) (dis : Disjoint A B)
    (na : ¬ C ⊆ A) (nb : ¬ C ⊆ B) (ca : cost A E C ≤ 5) (cb : cost B F C ≤ 5) :
    ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ x ∉ A ∪ E ∧ y ∉ B ∪ F := by
  obtain ⟨x,hx,nx⟩ := room sz na ca
  obtain ⟨y,hy,ny⟩ := room sz nb cb
  by_cases ne : x ≠ y
  · exact ⟨x,hx,y,hy,ne,nx,ny⟩
  obtain rfl := not_ne_iff.mp ne
  have le := card_union_le (E ∩ C) (F ∩ C)
  have bound := card_insert_le x ((E ∩ C) ∪ (F ∩ C))
  unfold cost at ca cb
  obtain ⟨z,hz,nz⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert x ((E ∩ C) ∪ (F ∩ C))).card < C.card by omega)
  simp [hz] at nz
  by_cases za : z ∈ A
  · exact ⟨x,hx,z,hz,Ne.symm nz.1,nx,by simp [Finset.disjoint_left.mp dis za,nz.2.2]⟩
  exact ⟨z,hz,x,hx,nz.1,by simp [za,nz.2.1],ny⟩

def Good (G : SimpleGraph V) (C A B : Finset V) (c : V → ℕ) :=
  FourOn G C c ∧ (∀ u ∈ C, u ∈ A → c u ≠ 0) ∧ (∀ u ∈ C, u ∈ B → c u ≠ 1)

omit [DecidableRel G.Adj] in
theorem colour (tree : Partition.Tree G C) (dis : Disjoint A B)
    (na : ∀ Q, G.IsNClique 4 Q → ¬ Q ⊆ A) (nb : ∀ Q, G.IsNClique 4 Q → ¬ Q ⊆ B)
    (ca : cost A E C ≤ 5) (cb : cost B F C ≤ 5) :
    ∃ c, Good G C (A ∪ E) (B ∪ F) c := by
  induction tree generalizing E F with
  | @node S four =>
    obtain ⟨x,hx,y,hy,ne,nx,ny⟩ := choose_two four.card_eq dis (na S four) (nb S four) ca cb
    let e := Fintype.equivFinOfCardEq (show Fintype.card S = 4 by simp [four.card_eq])
    let c (u : V) := if h : u ∈ S then (e ⟨u,h⟩).val else 0
    have hc : FourOn G S c := by
      refine ⟨fun u hu => by simpa only [c,dite_eq_left hu] using (e ⟨u,hu⟩).isLt,?_⟩
      intro u hu v hv uv eq
      simp only [c,dite_eq_left hu,dite_eq_left hv] at eq
      exact uv.ne (congrArg Subtype.val (e.injective (Fin.ext eq)))
    obtain ⟨f,hf,ex,ey,_⟩ := hc.align hx hy (hc.valid _ hx _ hy (four.isClique hx hy ne))
      (a := 0) (b := 1) (by decide) (by decide) (by decide)
    refine ⟨f,hf,fun u hu ban => ?_,fun u hu ban => ?_⟩
    · rw [← ex]
      exact hf.valid _ hu _ hx (four.isClique hu hx (fun h => nx (h ▸ ban)))
    rw [← ey]
    exact hf.valid _ hu _ hy (four.isClique hu hy (fun h => ny (h ▸ ban)))
  | @join L R a d _ _ h ih jh =>
    obtain ⟨U,D,eu,ed,lu,rd,zero⟩ := split_cost h.disj h.left h.right ca
    obtain ⟨M,N,fm,fn,lm,rn,one⟩ := split_cost h.disj h.left h.right cb
    obtain ⟨c,hc,c0,c1⟩ := ih lu lm
    obtain ⟨f,hf,f0,f1⟩ := jh rd rn
    have ok : ∃ g, Good G R (A ∪ D) (B ∪ N) g ∧ c a ≠ g d := by
      by_cases neq : c a ≠ f d
      · exact ⟨f,⟨hf,f0,f1⟩,neq⟩
      have eq := not_ne_iff.mp neq
      have z : f d ≠ 0 := zero.elim
        (fun i => eq ▸ c0 _ h.left (mem_union_right _ i)) (fun i => f0 _ h.right (mem_union_right _ i))
      have o : f d ≠ 1 := one.elim
        (fun i => eq ▸ c1 _ h.left (mem_union_right _ i)) (fun i => f1 _ h.right (mem_union_right _ i))
      refine ⟨Equiv.swap 2 3 ∘ f,⟨hf.recolour (by decide) (by decide),?_,?_⟩,?_⟩
      · intro u hu i
        have := f0 u hu i
        simp only [Function.comp_apply,Equiv.swap_apply_def]
        split_ifs <;> omega
      · intro u hu i
        have := f1 u hu i
        simp only [Function.comp_apply,Equiv.swap_apply_def]
        split_ifs <;> omega
      have := hf.bound _ h.right
      simp only [Function.comp_apply,Equiv.swap_apply_def]
      split_ifs <;> omega
    obtain ⟨g,⟨hg,g0,g1⟩,diff⟩ := ok
    let k u := if u ∈ L then c u else g u
    have l (u) (hu : u ∈ L) : k u = c u := ite_eq_left hu
    have r (u) (hu : u ∈ R) : k u = g u := ite_eq_right (Finset.disjoint_right.mp h.disj hu)
    have cross (u) (hu : u ∈ L) (v) (hv : v ∈ R) (uv : G.Adj u v) : k u ≠ k v := by
      obtain ⟨rfl,rfl⟩ := h.only _ hu _ hv uv
      rwa [l _ hu,r _ hv]
    refine ⟨k,⟨?_,?_⟩,?_,?_⟩
    · intro u hu
      rcases mem_union.mp hu with i | i
      · rw [l _ i]; exact hc.bound _ i
      rw [r _ i]; exact hg.bound _ i
    · intro u hu v hv uv
      rcases mem_union.mp hu with i | i <;> rcases mem_union.mp hv with j | j
      · rw [l _ i,l _ j]; exact hc.valid _ i _ j uv
      · exact cross _ i _ j uv
      · exact (cross _ j _ i uv.symm).symm
      rw [r _ i,r _ j]; exact hg.valid _ i _ j uv
    · intro u hu i
      rcases mem_union.mp hu with s | s
      · rw [l _ s]; exact c0 _ s (union_subset_union_right eu i)
      rw [r _ s]; exact g0 _ s (union_subset_union_right ed i)
    intro u hu i
    rcases mem_union.mp hu with s | s
    · rw [l _ s]; exact c1 _ s (union_subset_union_right fm i)
    rw [r _ s]; exact g1 _ s (union_subset_union_right fn i)


omit [DecidableRel J.Adj] in
/-- Extend a colouring at a vertex that avoids the colours of all its neighbours. -/
theorem extend {c : V → ℕ} {i : ℕ} (h : FourOn J T c) (out : v ∉ T)
    (small : i < 4) (ok : ∀ u ∈ T, J.Adj v u → c u ≠ i) :
    FourOn J (insert v T) (fun u => if u = v then i else c u) := by
  have ne {u} (hu : u ∈ T) : u ≠ v := fun e => out (e ▸ hu)
  constructor
  · intro u hu
    rcases mem_insert.mp hu with rfl | t
    · simpa using small
    simpa [ne t] using h.bound _ t
  intro u hu z hz e
  rcases mem_insert.mp hu with rfl | t
  · simpa [e.ne.symm] using (ok z ((mem_insert.mp hz).resolve_left e.ne.symm) e).symm
  rcases mem_insert.mp hz with rfl | s
  · simpa [ne t] using ok u t e.symm
  simpa [ne t,ne s] using h.valid _ t _ s e

omit [DecidableRel G.Adj] in
theorem exclude (tree : Partition.Tree G C) (inc : T ⊆ C)
    (bad : CriticalOn J (insert x (insert v T))) (ne : x ≠ v) (xo : x ∉ T) (vo : v ∉ T)
    (inside : ∀ u ∈ T, ∀ z ∈ T, J.Adj u z → G.Adj u z)
    (dx : degIn J T x ≤ 5) (dv : degIn J T v ≤ 5)
    (apart : Disjoint (anchors J T x) (anchors J T v))
    (nx : ∀ Q, G.IsNClique 4 Q → ¬ Q ⊆ anchors J T x)
    (nv : ∀ Q, G.IsNClique 4 Q → ¬ Q ⊆ anchors J T v) : False := by
  have cap {u} (h : degIn J T u ≤ 5) : cost (anchors J T u) ∅ C ≤ 5 := by
    simpa [cost] using (card_le_card (show anchors J T u ∩ C ⊆ anchors J T u from inter_subset_left)).trans h
  obtain ⟨c,h,hx,hv⟩ := colour tree apart nx nv (cap dx) (cap dv)
  have g := extend (h.restrict inc inside) vo (i := 1) (by decide)
    (fun u hu e => hv u (inc hu) (mem_union_left _ (mem_anchors.mpr ⟨hu,e⟩)))
  have f := extend g (v := x) (by simp [ne,xo]) (i := 0) (by decide) (by
    intro u hu e
    rcases mem_insert.mp hu with rfl | t
    · simp
    simpa [show u ≠ v from fun eq => vo (eq ▸ t)] using
      hx u (inc t) (mem_union_left _ (mem_anchors.mpr ⟨t,e⟩)))
  exact bad.bad ⟨_,f.bound,f.valid⟩
end Paint

omit [DecidableRel G.Adj] in
theorem no_cover (j : Witness G X J W) (free : Free G X)
    (tree : Partition.Tree G C) (inc : T ⊆ C)
    (cov : W = insert x (insert v T)) (xo : x ∉ T) (vo : v ∉ T) (ne : x ≠ v)
    (dx : degIn J W x ≤ 5) (dv : degIn J W v ≤ 5)
    (apart : Disjoint (anchors J T x) (anchors J T v)) : False := by
  subst W
  have sub : T ⊆ insert x (insert v T) := (subset_insert ..).trans (subset_insert ..)
  have no {u} (m : u ∈ insert x (insert v T)) (Q) (four : G.IsNClique 4 Q)
      (all : Q ⊆ anchors J T u) : False := by
    exact free _ (insert_subset (j.sub m) ((all.trans (filter_subset ..)).trans (sub.trans j.sub)))
      (four.insert fun _ h => j.edges (mem_anchors.mp (all h)).2)
  exact Paint.exclude tree inc j.critical ne xo vo (fun _ _ _ _ e => j.edges e)
    ((degIn_mono sub _).trans dx) ((degIn_mono sub _).trans dv) apart
    (no (mem_insert_self ..)) (no (mem_insert_of_mem (mem_insert_self ..)))

end
#print axioms no_cover
end ThreeEdges.Support.Policy
