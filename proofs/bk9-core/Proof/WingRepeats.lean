import WingTwins

/-! # Distinct repeats and the colour of the shared exterior neighbour -/

open Finset
namespace BK9.V3.Tips.Wings
open Reverse MuleLists MuleLemmas

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A B : Finset V} {p q u v z r : V} {c : V → ℕ} {e d : ℕ}

omit [Fintype V] [DecidableRel G.Adj] in
theorem cross_ne (i : p ∈ A \ B) (j : q ∈ B \ A) : p ≠ q :=
  fun f => (mem_sdiff.mp i).2 (f.symm ▸ (mem_sdiff.mp j).1)

omit [DecidableRel G.Adj] in
theorem outside (i : p ∈ wing A B) : p ∉ off A B :=
  fun j => (mem_sdiff.mp j).2 (mem_sdiff.mp i).1

omit [DecidableRel G.Adj] in
theorem sub_pair (i : p ∈ A \ B) (j : q ∈ B \ A) :
    off A B ∪ {p,q} ⊆ univ \ (A ∩ B) := by
  rw [← split]
  exact union_subset_union (Subset.refl _)
    (insert_subset (left_mem i) (singleton_subset_iff.mpr (right_mem j)))

omit [Fintype V] [DecidableRel G.Adj] in
theorem universal (s : Wings G A B) {x : V} (i : x ∈ A ∩ B) (j : u ∈ wing A B) :
    G.Adj x u :=
  inter_full s.five s.six i (mem_sdiff.mp j).1 (fun e => (mem_sdiff.mp j).2 (e.symm ▸ i))

/-- Two disjoint cross pairs in one exterior colouring can only repeat
the very same colour. Distinct repeated colours would finish the centre. -/
theorem only_repeat (s : Wings G A B) (m : Minimum G)
    (hc : Good G c (off A B)) (hp : p ∈ A \ B) (hq : q ∈ B \ A)
    (hu : u ∈ A \ B) (hv : v ∈ B \ A) (pu : p ≠ u) (qv : q ≠ v)
    (he : e < 8) (ep : e ∉ seen G c (off A B) p) (eq : e ∉ seen G c (off A B) q)
    (hd : d < 8) (du : d ∉ seen G c (off A B) u) (dv : d ∉ seen G c (off A B) v) :
    d = e := by
  by_contra de
  have pq := cross_ne hp hq
  have uv := cross_ne hu hv
  have pv := cross_ne hp hv
  have uq := cross_ne hu hq
  obtain ⟨g, old, good, gp, gq⟩ := colour_pair hc (outside (left_mem hp))
    (outside (right_mem hq)) pq (s.apart _ hp _ hq) he ep eq
  let S := off A B ∪ {p,q}
  have free (x) (i : d ∉ seen G c (off A B) x) : d ∉ seen G g S x := by
    intro h
    obtain ⟨w, j, a, k⟩ := mem_seen.mp h
    rcases mem_union.mp j with r | r
    · exact i (mem_seen.mpr ⟨w,r,a,(old w r).symm.trans k⟩)
    simp only [mem_insert, mem_singleton] at r
    rcases r with rfl | rfl
    · exact de (k.symm.trans gp)
    · exact de (k.symm.trans gq)
  obtain ⟨f, keep, ok, fu, fv⟩ := colour_pair good
    (show u ∉ S by simp [S, outside (left_mem hu), pu.symm, uq])
    (show v ∉ S by simp [S, outside (right_mem hv), pv.symm, qv.symm])
    uv (s.apart _ hu _ hv) hd (free _ du) (free _ dv)
  have sub : S ∪ {u,v} ⊆ univ \ (A ∩ B) := union_subset (sub_pair hp hq)
    (subset_union_right.trans (sub_pair hu hv))
  obtain ⟨b, agree, colored⟩ := s.finish m (subset_union_left.trans subset_union_left) sub ok
  have ip : p ∈ S := by simp [S]
  have iq : q ∈ S := by simp [S]
  have iu : u ∈ S ∪ {u,v} := by simp
  have iv : v ∈ S ∪ {u,v} := by simp
  obtain ⟨_, _, done⟩ := extend_pairs (D := A ∩ B) m colored disjoint_sdiff
    (sub (mem_union_left _ ip)) (sub iu) (sub (mem_union_left _ iq)) (sub iv)
    pq pv uq uv qv (by
      rw [agree _ (mem_union_left _ ip), agree _ (mem_union_left _ iq), keep _ ip, keep _ iq, gp, gq])
    (by rw [agree _ iu, agree _ iv, fu, fv])
    (fun _ i => ⟨s.universal i (right_mem hq), s.universal i (right_mem hv),
      s.universal i (left_mem hp), s.universal i (left_mem hu)⟩)
  rw [sdiff_union_of_subset (subset_univ _)] at done
  exact no_good m.childMinimal done

/-- A repeated cross colour excludes every colour of a centre contact from
the list of any other wing row. -/
theorem sees_contact (s : Wings G A B) (m : Minimum G)
    (hc : Good G c (off A B)) (hp : p ∈ A \ B) (hq : q ∈ B \ A)
    (hr : r ∈ wing A B) (rp : r ≠ p) (rq : r ≠ q)
    (he : e < 8) (ep : e ∉ seen G c (off A B) p) (eq : e ∉ seen G c (off A B) q)
    {x : V} (hx : x ∈ A ∩ B) (hz : z ∈ anchors G (off A B) x) :
    c z ∈ seen G c (off A B) r := by
  obtain ⟨C, _, skip, rows⟩ := s.palette m hc hp hq he ep eq
  have h : c z ∈ C := (rows x hx).1 ▸ mem_image_of_mem c hz
  have diff : e ≠ c z := fun i => skip (i.symm ▸ h)
  by_contra bad
  obtain ⟨g, old, good, gp, gq⟩ := colour_pair hc (outside (left_mem hp))
    (outside (right_mem hq)) (cross_ne hp hq) (s.apart _ hp _ hq) he ep eq
  let S := off A B ∪ {p,q}
  have rn : r ∉ S := by simp [S, outside hr, rp, rq]
  have new := extend_one good rn (hc.1 z (mem_anchors.mp hz).1) (by
    intro i
    obtain ⟨w,j,a,k⟩ := mem_seen.mp i
    rcases mem_union.mp j with l | l
    · exact bad (mem_seen.mpr ⟨w,l,a,(old w l).symm.trans k⟩)
    simp only [mem_insert, mem_singleton] at l
    rcases l with rfl | rfl
    · exact diff (gp.symm.trans k)
    · exact diff (gq.symm.trans k))
  have sub : insert r S ⊆ univ \ (A ∩ B) := insert_subset
    (by rw [← split]; exact mem_union_right _ hr) (sub_pair hp hq)
  obtain ⟨b, agree, ok⟩ := s.finish m
    (subset_union_left.trans (subset_insert ..)) sub new
  have same : b p = b q := by
    rw [agree _ (by simp), agree _ (by simp),
      Function.update_of_ne rp.symm, Function.update_of_ne rq.symm, gp, gq]
  obtain ⟨D, _, sep, all⟩ := s.common m ok (left_mem hp) (right_mem hq) (cross_ne hp hq) same
  have zr : z ≠ r := fun f => outside hr (f ▸ (mem_anchors.mp hz).1)
  have bz : b z = c z := by
    rw [agree _ (mem_insert_of_mem (mem_union_left _ (mem_anchors.mp hz).1)),
      Function.update_of_ne zr, old _ (mem_anchors.mp hz).1]
  have br : b r = c z := by rw [agree _ (mem_insert_self ..), Function.update_self]
  exact disjoint_left.mp sep ((all x hx).1 ▸ mem_image_of_mem b hz)
    (mem_image.mpr ⟨r, hr, br.trans bz.symm⟩)

/-- The common neighbour misses a member of each wing. -/
theorem missed_pair (s : Wings G A B) (m : Minimum G) (two : (A ∩ B).card = 2)
    (out : z ∈ off A B) (row : ∀ t ∈ A ∩ B, anchors G (off A B) t = {z}) :
    (∃ u ∈ A \ B, ¬ G.Adj u z) ∧ (∃ v ∈ B \ A, ¬ G.Adj v z) := by
  have za : z ∉ A := fun i => (mem_sdiff.mp out).2 (mem_union_left _ i)
  have zb : z ∉ B := fun i => (mem_sdiff.mp out).2 (mem_union_right _ i)
  have hit (t) (i : t ∈ A ∩ B) : G.Adj z t :=
    (mem_anchors.mp (show z ∈ anchors G (off A B) t by rw [row t i]; simp)).2.symm
  constructor
  · by_contra! full
    have q : G.IsNClique 6 (insert z A) := s.five.insert (by
      intro t i
      by_cases j : t ∈ B
      · exact hit t (mem_inter.mpr ⟨i,j⟩)
      · exact (full t (mem_sdiff.mpr ⟨i,j⟩)).symm)
    have eq : insert z A ∩ B = A ∩ B := by ext t; simp; grind
    have h : Hit (insert z A) B := by
      intro d
      have e := disjoint_iff_inter_eq_empty.mp d
      rw [eq] at e
      rw [e, card_empty] at two
      contradiction
    have := BK9.F.Parts.four m q s.six h
    rw [eq, two] at this
    contradiction
  · by_contra! full
    have q : G.IsNClique 7 (insert z B) := s.six.insert (by
      intro t i
      by_cases j : t ∈ A
      · exact hit t (mem_inter.mpr ⟨j,i⟩)
      · exact (full t (mem_sdiff.mpr ⟨i,j⟩)).symm)
    have eq : insert z B ∩ A = A ∩ B := by ext t; simp; grind
    exact not_two_seven_five m q s.five (by rw [eq, two])

end BK9.V3.Tips.Wings
