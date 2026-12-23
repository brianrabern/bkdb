import CrossFree

/-! # Completions of the fours through a bare release -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}

open BK9.V3

private theorem meet_seven (m : Reverse.Minimum G) (a : G.IsNClique 7 R)
    (d : G.IsNClique 7 D) (xr : x ∈ R) (xd : x ∈ D) : 6 ≤ (R ∩ D).card := by
  have hi := Tips.union_ten m a d (not_disjoint_iff.mpr ⟨x,xr,xd⟩)
  have sizes := card_union_add_card_inter R D
  rw [a.card_eq,d.card_eq] at sizes
  have := Tips.union_eight m a d (by omega)
  omega

/-- A third seven meeting one of two overlapping sevens cannot enlarge an eight. -/
private theorem third (m : Reverse.Minimum G) (a : G.IsNClique 7 R)
    (d : G.IsNClique 7 D) (six : 6 ≤ (R ∩ D).card) (eight : (R ∪ D).card = 8)
    (e : G.IsNClique 7 E) (xr : x ∈ R) (xe : x ∈ E) : E ⊆ R ∪ D := by
  have le := meet_seven m a e xr xe
  have u := card_le_card (union_subset (inter_subset_left)
    (inter_subset_left) : (R ∩ D) ∪ (R ∩ E) ⊆ R)
  have size := card_union_add_card_inter (R ∩ D) (R ∩ E)
  rw [a.card_eq] at u
  have sub : (R ∩ D) ∩ (R ∩ E) ⊆ (R ∪ D) ∪ E :=
    inter_subset_left.trans (inter_subset_left.trans (subset_union_left.trans subset_union_left))
  have bound := BK9.F.Parts.small (G := G) m sub (by omega) (by
    intro v hv z hz ne
    obtain ⟨vd,ve⟩ := mem_inter.mp hv
    rcases mem_union.mp hz with h | h
    · rcases mem_union.mp h with k | k
      · exact a.isClique (mem_inter.mp vd).1 k ne.symm
      exact d.isClique (mem_inter.mp vd).2 k ne.symm
    exact e.isClique (mem_inter.mp ve).2 h ne.symm)
  exact subset_union_right.trans (eq_of_subset_of_card_le subset_union_left (bound.trans eight.ge)).ge

theorem large_pair (m : Reverse.Minimum G) (big : Large G x)
    (f : G.IsNClique 4 R) (q : G.IsNClique 4 Q) (dis : Disjoint R Q)
    (xr : x ∈ R) (_wq : w ∈ Q) (cx : Completes G Q x) (cw : Completes G R w) :
    (∀ F, G.IsNClique 5 F → (x ∈ F ∨ w ∈ F) → F ⊆ R ∪ Q) ∧
      3 ≤ (carrier G R \ R).card := by
  obtain ⟨L,l,xl⟩ := big
  obtain ⟨A,a,ra⟩ := Tips.five_in_seven m l (f.insert cw)
    (not_disjoint_iff.mpr ⟨x,xl,mem_insert_of_mem xr⟩)
  obtain ⟨B,d,qb⟩ := Tips.five_in_seven m l (q.insert cx)
    (not_disjoint_iff.mpr ⟨x,xl,mem_insert_self _ _⟩)
  have xa := ra (mem_insert_of_mem xr)
  have six := meet_seven m a d xa (qb (mem_insert_self _ _))
  have small := Tips.union_eight m a d (by omega)
  have eight : (R ∪ Q).card = 8 := by rw [card_union_of_disjoint dis,f.card_eq,q.card_eq]
  have eq := eq_of_subset_of_card_le (union_subset_union
    ((subset_insert w R).trans ra) ((subset_insert x Q).trans qb)) (small.trans eight.ge)
  constructor
  · intro F five hit
    have meet : ¬ Disjoint A F := by
      rcases hit with h | h
      · exact not_disjoint_iff.mpr ⟨x,xa,h⟩
      exact not_disjoint_iff.mpr ⟨w,ra (mem_insert_self _ _),h⟩
    obtain ⟨v,va,vf⟩ := not_disjoint_iff.mp meet
    obtain ⟨E,e,sub⟩ := Tips.five_in_seven m a five meet
    rw [eq]
    exact sub.trans (third m a d six (eq ▸ eight) e va (sub vf))
  have inc : A ⊆ carrier G R := by
    intro v hv
    apply mem_carrier.mpr
    exact or_iff_not_imp_left.mpr fun out u hu => a.isClique hv (ra (mem_insert_of_mem hu))
      fun e => out (e.symm ▸ hu)
  have le := card_le_card inc
  rw [a.card_eq] at le
  rw [card_sdiff_of_subset (contained G _),f.card_eq]
  omega

/-- A double completion of one four forbids a different four
sharing three vertices and either of its completions. -/
theorem no_extra (m : Reverse.Minimum G) (d : Double G Q R w x z)
    (zq : z ∈ Q) (a : G.IsNClique 4 D) (wd : Completes G D w)
    (three : (R ∩ D).card = 3) (zd : z ∉ D) : False := by
  have t := d.triangle m zq
  obtain ⟨u,ud,out⟩ := exists_mem_notMem_of_card_lt_card
    (show (R ∩ D).card < D.card by rw [three,a.card_eq]; decide)
  have ur : u ∉ R := fun h => out (mem_inter.mpr ⟨h,ud⟩)
  have outside : u ∉ insert z (insert w R) := by
    simp [ur,(wd _ ud).ne.symm,show u ≠ z from fun e => zd (e ▸ ud)]
  have hi := wing_three m t.five t.six (by rw [t.three]; decide) t.three.le t.small outside
  have sub : insert w (R ∩ D) ⊆ anchors G (insert z (insert w R)) u := by
    intro v hv
    rcases mem_insert.mp hv with rfl | i
    · exact mem_anchors.mpr ⟨mem_insert_of_mem (mem_insert_self ..),(wd _ ud).symm⟩
    exact mem_anchors.mpr ⟨mem_insert_of_mem (mem_insert_of_mem (mem_inter.mp i).1),
      a.isClique ud (mem_inter.mp i).2 (fun e => out (e.symm ▸ i))⟩
  have le := (card_le_card sub).trans hi
  rw [card_insert_of_notMem (fun h => wd.outside (mem_inter.mp h).2),three] at le
  omega

private theorem force_other (m : Reverse.Minimum G) (a : G.IsNClique 4 R)
    (d : G.IsNClique 4 D) (wr : Completes G R w) (zd : Completes G D z)
    (wd : w ∉ D) (zr : z ∉ R) (wz : G.Adj w z) (three : (R ∩ D).card = 3) (miss : ¬ Completes G D w) :
    Completes G R z := by
  let I := R ∩ D
  have i : G.IsNClique 3 I :=
    ⟨fun _ hu _ hv => a.isClique (mem_inter.mp hu).1 (mem_inter.mp hv).1,three⟩
  have four := i.insert (a := z) (fun _ h => zd _ (mem_inter.mp h).2)
  have five := four.insert (a := w) (by
    intro v hv
    rcases mem_insert.mp hv with rfl | h
    · exact wz
    exact wr _ (mem_inter.mp h).1)
  have extend {S : Finset V} {u v : V} (cl : G.IsNClique 4 S) (sub : I ⊆ S)
      (us : u ∉ S) (ui : Completes G I u) (cv : Completes G S v) (p : Permitted G (insert u (insert v I)) u) :
      Completes G S u := by
    intro k hk
    by_cases ki : k ∈ I
    · exact ui k ki
    have out : k ∉ insert u (insert v I) := by
      simp [ki,show k ≠ u from fun e => us (e ▸ hk),(cv _ hk).ne.symm]
    exact (p k out (by
      intro t ht
      have hi := (mem_insert.mp (mem_erase.mp ht).2).resolve_left (mem_erase.mp ht).1
      rcases mem_insert.mp hi with rfl | ti
      · exact (cv _ hk).symm
      exact cl.isClique hk (sub ti) (fun e => ki (e.symm ▸ ti)))).symm
  have bad : ¬ Permitted G (insert w (insert z I)) w :=
    fun p => miss (extend d inter_subset_right wd (fun _ h => wr _ (mem_inter.mp h).1) zd p)
  have perm : Permitted G (insert w (insert z I)) z :=
    by
      by_contra no
      exact wz.ne (permission_unique m five (mem_insert_self ..)
        (mem_insert_of_mem (mem_insert_self ..)) bad no)
  rw [insert_comm] at perm
  exact extend a inter_subset_left zr (fun _ h => zd _ (mem_inter.mp h).2) wr perm

/-- The bare edge uses the fifth own neighbour. Hence any two
distinct faces through x meet in three vertices. -/
theorem shared_three (m : Reverse.Minimum G) (cs : Complete G s)
    (rx : Release G (s b) x) (bare : Bare G x y) (ys : y ∈ s b)
    (a : Face G (s b) R) (xr : x ∈ R) (d : Face G (s b) D) (xd : x ∈ D)
    (ne : R ≠ D) : (R ∩ D).card = 3 := by
  have sub {S} (f : Face G (s b) S) (xs : x ∈ S) :
      S ⊆ insert x ((anchors G (s b) x).erase y) := by
    obtain ⟨v,c⟩ := f.extendsTo
    intro u hu
    apply mem_insert.mpr
    exact or_iff_not_imp_left.mpr fun diff => mem_erase.mpr
      ⟨fun e => bare.2 _ (f.four.insert c) (mem_insert_of_mem xs)
        (mem_insert_of_mem (e ▸ hu)),mem_anchors.mpr ⟨f.sub hu,f.four.isClique xs hu (Ne.symm diff)⟩⟩
  have le := (card_le_card (union_subset (sub a xr) (sub d xd))).trans (card_insert_le ..)
  have size : (anchors G (s b) x).card = 5 := ((cs b).1.opposite (m.degree_le _) rx.1 rx.2).1
  rw [card_erase_of_mem (mem_anchors.mpr ⟨ys,bare.1⟩),size] at le
  have count := card_union_add_card_inter R D
  rw [a.four.card_eq,d.four.card_eq] at count
  have lt : (R ∩ D).card < 4 := by
    by_contra! big
    exact ne ((eq_of_subset_of_card_le inter_subset_left (a.four.card_eq.le.trans big)).symm.trans
      (eq_of_subset_of_card_le inter_subset_right (d.four.card_eq.le.trans big)))
  omega

theorem common (m : Reverse.Minimum G) (cs : Complete G s)
    (rx : Release G (s b) x) (bare : Bare G x y) (ys : y ∈ s b)
    (a : Face G (s b) R) (xr : x ∈ R) (wr : Completes G R w)
    (d : Face G (s b) D) (xd : x ∈ D) : Completes G D w := by
  let Q := anchors G (s (!b)) x
  have q := rx.face m cs
  have sep := (cs b).1.disj.mono a.sub q.sub
  have wq := opposite_mem cs a xr wr
  have cx : Completes G Q x := fun _ hv => (mem_anchors.mp hv).2
  obtain ⟨z,zd⟩ := d.extendsTo
  by_contra miss
  have ne : R ≠ D := fun e => miss (e ▸ wr)
  by_cases big : Large G x
  · have sub := (large_pair m big a.four q.four sep xr wq cx wr).1 _
      (d.four.insert zd) (.inl (mem_insert_of_mem xd))
    have inc : D ⊆ R := fun _ h => (mem_union.mp (sub (mem_insert_of_mem h))).resolve_right
      (Finset.disjoint_left.mp ((cs b).1.disj.mono d.sub q.sub) h)
    exact ne (eq_of_subset_of_card_le inc (by rw [d.four.card_eq,a.four.card_eq])).symm
  have zq := opposite_mem cs d xd zd
  have diff : w ≠ z := fun e => miss (e.symm ▸ zd)
  have wd := Finset.disjoint_right.mp ((cs b).1.disj.mono d.sub q.sub) wq
  have three := shared_three m cs rx bare ys a xr d xd ne
  have zr := force_other m a.four d.four wr zd wd (Finset.disjoint_right.mp sep zq)
    (q.four.isClique wq zq diff) three miss
  have pair : Paired G R Q x z := ⟨a.four,q.four,sep,xr,zq,cx,zr,big⟩
  exact no_extra m ⟨pair.flip m,wr,diff⟩ wq d.four zd three wd

#print axioms common
end ThreeEdges.Support.Policy
