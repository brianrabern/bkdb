import Partition.Permission

/-! # A353 v2 IV §3. Every release touching a registered four replaces on it -/

namespace BK9.V3.Partition
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {B H Q P R T : Finset V} {x y z w : V}

/-- Regard a released row as a hole. Its four opposite contacts are an
ordinary activation, so any intersecting four on that side coincides. -/
theorem Primary.release_opposite (h : Primary G B H) (hx : Hole B H x)
    (bound : ∀ v, G.degree v ≤ 9)
    (no : ¬ Free G (insert x B)) (hy : y ∈ insert x B)
    (ok : Free G ((insert x B).erase y))
    (eq : cost G (insert x B) = cost G ((insert x B).erase y) + 5) :
    G.IsNClique 4 (anchors G H y) ∧
    (∀ R ⊆ H, G.IsNClique 4 R → ¬ Disjoint R (anchors G H y) → R = anchors G H y) := by
  obtain ⟨next, _, _, _, four⟩ := h.five_release hx bound no hy ok eq.ge
  have hole : Hole H ((insert x B).erase y) y :=
    ⟨disjoint_left.mp (disjoint_insert_left.mpr ⟨hx.2, h.disj⟩) hy, notMem_erase _ _⟩
  obtain ⟨K, unique, small⟩ := next.flip.four_ordinary hole (bound _) four.card_eq
  have key : K.erase y = anchors G H y := by
    have five := four.insert (fun _ hv => (mem_anchors.mp hv).2)
    have e := unique.only _ (insert_subset_insert y (show anchors G H y ⊆ H from filter_subset _ _)) five
    rw [← e, erase_insert (by simp)]
  refine ⟨four, ?_⟩
  intro R sub r hit
  rw [← key] at hit ⊢
  exact next.flip.nonoverlap hole bound unique (Or.inl small) sub r hit

/-- Three rows with a common opposite contact force six common neighbours
of a triangle, using ordinary nonoverlap on the opposite side. -/
theorem Primary.no_three (h : Primary G B H) (m : Reverse.Minimum G)
    (hx : Hole B H x) (u : Unique G (insert x B) Q)
    (three : T.card = 3) (sub : T ⊆ Q)
    (release : T ⊆ releases G (insert x B) Q)
    (wh : w ∈ H) (hit : Completes G T w) : False := by
  have opp (v : V) (hv : v ∈ T) := h.release_opposite hx m.degree_le u.no
    (u.sub (sub hv)) (u.release (sub hv)) (mem_filter.mp (release hv)).2
  obtain ⟨a, b, c, ab, ac, bc, eq⟩ := card_eq_three.mp three
  have at' : a ∈ T := by rw [eq]; simp
  have bt : b ∈ T := by rw [eq]; simp
  have ct : c ∈ T := by rw [eq]; simp
  have same (v : V) (hv : v ∈ T) : anchors G H a = anchors G H v :=
    (opp v hv).2 _ (filter_subset _ _) (opp a at').1
      (not_disjoint_iff.mpr ⟨w, mem_anchors.mpr ⟨wh, (hit a at').symm⟩,
        mem_anchors.mpr ⟨wh, (hit v hv).symm⟩⟩)
  have adj (v : V) (hv : v ∈ (Q \ T) ∪ anchors G H a)
      (r : V) (hr : r ∈ T) : G.Adj v r := by
    rcases mem_union.mp hv with hq | ha
    · obtain ⟨vq, vt⟩ := mem_sdiff.mp hq
      exact u.five.isClique vq (sub hr) (fun e => vt (e.symm ▸ hr))
    rw [same r hr] at ha
    exact (mem_anchors.mp ha).2.symm
  have le := m.childMinimal.noSix a b c
    (u.five.isClique (sub at') (sub bt) ab) (u.five.isClique (sub at') (sub ct) ac)
    (u.five.isClique (sub bt) (sub ct) bc)
    ((Q \ T) ∪ anchors G H a) (fun v hv => ⟨adj v hv _ at', adj v hv _ bt, adj v hv _ ct⟩)
  have disj : Disjoint (Q \ T) (anchors G H a) :=
    (disjoint_insert_left.mpr ⟨hx.2,h.disj⟩).mono
      (sdiff_subset.trans u.sub) (filter_subset _ _)
  rw [card_union_of_disjoint disj, card_sdiff_of_subset sub, u.five.card_eq, three,
    (opp a at').1.card_eq] at le
  omega

/-- The multiple-five case uses all five contacts of the shared row
inside the six. The entering hole sees that entire six except itself. -/
theorem Primary.multi_label (h : Primary G B H) (hx : Hole B H x)
    (bound : ∀ v, G.degree v ≤ 9)
    (qsub : Q ⊆ insert x B) (psub : P ⊆ insert x B)
    (q : G.IsNClique 5 Q) (p : G.IsNClique 5 P) (ne : Q ≠ P)
    (hy : y ∈ Q ∩ P) (sub : R ⊆ B) (r : G.IsNClique 4 R) (yr : y ∈ R) :
    Completes G R x := by
  have deg := (h.multiple_exchange hx bound qsub psub q p ne hy).2.2.2.1
  obtain ⟨_, six, cover⟩ := multiple_six h.left (h.hole_upper (bound _) hx) qsub psub q p ne
  have ymem := mem_union_left P (mem_inter.mp hy).1
  have anchors' : (Q ∪ P).erase y ⊆ anchors G (insert x B) y := by
    intro v hv
    exact mem_anchors.mpr ⟨union_subset qsub psub (mem_erase.mp hv).2, multiple_contacts q p hy v hv⟩
  have eq := eq_of_subset_of_card_le anchors'
    (deg.le.trans (by rw [card_erase_of_mem ymem, six]))
  intro v hv
  have hit : v ∈ Q ∪ P := by
    by_cases e : v = y
    · exact e.symm ▸ ymem
    have a : v ∈ anchors G (insert x B) y :=
      mem_anchors.mpr ⟨mem_insert_of_mem (sub hv), r.isClique yr hv (Ne.symm e)⟩
    rw [← eq] at a
    exact (mem_erase.mp a).2
  rw [cover] at hit
  exact (mem_anchors.mp ((mem_insert.mp hit).resolve_left
    (fun e => hx.1 (e ▸ sub hv)))).2

/-- An arbitrary equal-cost release at a hole replaces a row on every
four it meets, provided the four already has a recorded completion. -/
theorem Primary.replaces (h : Primary G B H) (m : Reverse.Minimum G)
    (hx : Hole B H x) (no : ¬ Free G (insert x B))
    (ok : Free G ((insert x B).erase y)) (eq : cost G ((insert x B).erase y) = cost G B)
    (sub : R ⊆ B) (r : G.IsNClique 4 R) (yr : y ∈ R) (record : Completes G R w) :
    Completes G R x := by
  obtain ⟨Q, qsub, q, xq⟩ := activation h.left no
  have common (P : Finset V) (psub : P ⊆ insert x B) (p : G.IsNClique 5 P) : y ∈ P := by
    by_contra miss
    exact ok P (fun _ hv => mem_erase.mpr ⟨fun e => miss (e ▸ hv), psub hv⟩) p
  have yq := common Q qsub q
  by_cases unique : Unique G (insert x B) Q
  · by_cases inc : R ⊆ Q
    · exact fun _ hv => q.isClique xq (inc hv) (fun e => hx.1 (e.symm ▸ sub hv))
    have rsub := sub.trans (subset_insert x B)
    obtain ⟨big, three, rel⟩ := h.overlap_three hx m.degree_le unique rsub r
      (not_disjoint_iff.mpr ⟨_,yr,yq⟩) inc
    by_cases wx : w = x
    · exact wx ▸ record
    have yL := rsub yr
    obtain ⟨next, _, _, deg, _⟩ :=
      h.five_release hx m.degree_le no yL ok (by omega)
    have hole : Hole ((insert x B).erase y) H y :=
      ⟨notMem_erase _ _, disjoint_left.mp h.disj (sub yr)⟩
    have off : w ∉ (insert x B).erase y := by
      intro hw
      have wb := (mem_insert.mp (mem_erase.mp hw).2).resolve_left wx
      exact h.left _ (insert_subset wb sub) (r.insert record)
    have back : ¬ Free G (insert y ((insert x B).erase y)) := by rwa [insert_erase yL]
    have gain : cost G (insert y ((insert x B).erase y)) =
        cost G ((insert x B).erase y) + 5 := by rw [insert_erase yL, eq, big]
    have d := (next.nonordinary_opposite (m.degree_le y) hole back gain).1
    have wh := next.no_extra (m.degree_le y) hole d (record y yr).symm off
    exact (h.no_three m hx unique three inter_subset_right rel wh
      (fun _ hv => record _ (mem_inter.mp hv).1)).elim
  have other : ∃ P ⊆ insert x B, G.IsNClique 5 P ∧ Q ≠ P := by
    by_contra! empty
    exact unique ⟨qsub, q, fun P ps p => (empty P ps p).symm⟩
  obtain ⟨P, ps, p, ne⟩ := other
  exact h.multi_label hx m.degree_le qsub ps q p ne
    (mem_inter.mpr ⟨yq, common P ps p⟩) sub r yr

end BK9.V3.Partition
