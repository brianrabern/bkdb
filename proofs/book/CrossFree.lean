import Supplied

/-! # The two triangles left by an obstructed exchange -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}

theorem overlap_release {X Y : Finset V} (h : Primary G X Y)
    (qs : Q ⊆ X) (rs : R ⊆ X) (q : G.IsNClique 4 Q) (a : G.IsNClique 4 R)
    (six : (Q ∪ R).card = 6) (hy : y ∈ Q ∩ R) (hz : z ∈ Q ∩ R) (ne : y ≠ z) :
    Release G X y := by
  have adj (u : V) (hu : u ∈ Q ∩ R) (v : V) (hv : v ∈ Q ∪ R) (diff : u ≠ v) :
      G.Adj u v := by
    rcases mem_union.mp hv with hq | hr
    · exact q.isClique (mem_inter.mp hu).1 hq diff
    exact a.isClique (mem_inter.mp hu).2 hr diff
  have ym := mem_union_left R (mem_inter.mp hy).1
  have yx := qs (mem_inter.mp hy).1
  let T := (Q ∪ R).erase y
  have inc : T ⊆ X.erase y := erase_subset_erase _ (union_subset qs rs)
  have zt : z ∈ T := mem_erase.mpr ⟨ne.symm,mem_union_left _ (mem_inter.mp hz).1⟩
  have five : T.card = 5 := by unfold T; rw [card_erase_of_mem ym,six]
  have far (C : Finset V) (hc : C ∈ counted G (X.erase y)) : Disjoint C T := by
    apply Finset.disjoint_left.mpr
    intro u uc ut
    obtain ⟨_,tree,closed⟩ := mem_counted.mp hc
    have zc : z ∈ C := by
      by_cases e : z = u
      · exact e.symm ▸ uc
      exact closed _ uc _ (inc zt) (adj _ hz _ (mem_erase.mp ut).2 e).symm
    have tc : T ⊆ C := by
      intro v vt
      by_cases e : z = v
      · exact e ▸ zc
      exact closed _ zc _ (inc vt) (adj _ hz _ (mem_erase.mp vt).2 e)
    obtain ⟨A,_,four,inside⟩ := tree.clique_inside zc
    have tri (S : Finset V) (f : G.IsNClique 4 S) (sub : S ⊆ Q ∪ R)
        (ys : y ∈ S) (zs : z ∈ S) : S.erase y ⊆ A :=
      inside _ ((erase_subset_erase y sub).trans tc) (f.erase_of_mem ys).isClique
        (by rw [card_erase_of_mem ys,f.card_eq]) (mem_erase.mpr ⟨ne.symm,zs⟩)
    have sub : T ⊆ A := by
      unfold T
      rw [erase_union_distrib]
      exact union_subset (tri Q q subset_union_left (mem_inter.mp hy).1 (mem_inter.mp hz).1)
        (tri R a subset_union_right (mem_inter.mp hy).2 (mem_inter.mp hz).2)
    have := card_le_card sub
    rw [five,four.card_eq] at this
    omega
  have gain := uncounted_gain (notMem_erase y X) inc far
  have eq : anchors G T y = T := Subset.antisymm (filter_subset _ _)
    (fun _ hu => mem_anchors.mpr ⟨hu,adj _ hy _ (mem_erase.mp hu).2 (mem_erase.mp hu).1.symm⟩)
  unfold degIn at gain
  rw [insert_erase yx,eq,five] at gain
  exact ⟨yx,le_antisymm (h.saving yx) gain⟩

theorem opposite_mem (cs : Complete G s) (f : Face G (s b) R) (xr : x ∈ R)
    (wr : Completes G R w) : w ∈ anchors G (s (!b)) x := by
  refine mem_anchors.mpr ⟨?_,(wr _ xr).symm⟩
  exact ((cs b).2 w).resolve_left
    fun hw => (cs b).1.left _ (insert_subset hw f.sub) (f.four.insert wr)

/-- A failed insertion leaves two triangles meeting in a vertex.
They cannot both belong to a counted component. -/
theorem cross_free (m : Reverse.Minimum G) (cs : Complete G s) (rx : Release G (s b) x)
    (label : Face G (s b) R) (xr : x ∈ R) (wr : Completes G R w) :
    Free G (insert w ((s b).erase x)) := by
  let H := s b
  let B := s (!b)
  have h := (cs b).1
  have p := (rx.face m cs).four
  have ps : anchors G B x ⊆ B := filter_subset _ _
  have wp := opposite_mem cs label xr wr
  by_cases big : Large G x
  · exact large_free m h.toValid big p wp
  have allow := mutual_permission m (h.disj.mono label.sub ps) label.four p xr wp
    (fun _ hv => (mem_anchors.mp hv).2) wr
  by_contra no
  obtain ⟨Q,qs,q⟩ := four_of_activation (h.left.mono (erase_subset x H)) no
  obtain ⟨two,six⟩ := protected_overlap h.left h.disj (m.degree_le w) label.sub ps
    label.four p xr wp wr allow qs q
  have qh : Q ⊆ H.erase x := qs.trans (filter_subset _ _)
  have hit (u v : V) (hu : u ∈ Q ∩ R) (hv : v ∈ Q ∩ R) (diff : u ≠ v) :
      Completes G (insert x (anchors G B x)) u := by
    have ur := (mem_inter.mp hu).2
    have ux := (mem_erase.mp (qh (mem_inter.mp hu).1)).1
    have gain := overlap_release h (qh.trans (erase_subset _ _)) label.sub
      q label.four six hu hv diff
    have key := h.opp_coincide m.degree_le (label.sub ur) gain.2 ps p wp (wr _ ur).symm
    intro k hk
    rcases mem_insert.mp hk with rfl | kp
    · exact label.four.isClique ur xr ux
    rw [key] at kp
    exact (mem_anchors.mp kp).2
  obtain ⟨a,b,diff,pair⟩ := card_eq_two.mp two
  have ha : a ∈ Q ∩ R := by rw [pair]; simp
  have hb : b ∈ Q ∩ R := by rw [pair]; simp
  have five := p.insert (fun _ hv => (mem_anchors.mp hv).2)
  have all := (five.insert (hit a b ha hb diff)).insert (a := b) (by
    intro k hk
    rcases mem_insert.mp hk with rfl | kf
    · exact label.four.isClique (mem_inter.mp hb).2 (mem_inter.mp ha).2 diff.symm
    exact hit b a hb ha diff.symm k kf)
  exact big ⟨_,all,by simp⟩

#print axioms cross_free
end ThreeEdges.Support.Policy
