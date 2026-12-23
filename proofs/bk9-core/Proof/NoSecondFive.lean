import SecondFive

/-! # A353 v2 III §2, no second five on a core–tip edge -/

open Finset
namespace BK9.V3.Tips
open MuleLists MuleLemmas Reverse

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Prescribe one colour on p and t, then greedily restore D minus p.
The resulting colouring of S omits the colour of p on all neighbours of t.
Only the degrees outside D count towards the cost of the prescription. -/
theorem prescribe_and_extend (h : ChildMinimal G) {S D : Finset V} {p t : V}
    (sub : D ⊆ S) (hp : p ∈ D) (ht : t ∉ S)
    (miss : ∀ q ∈ D, ¬ G.Adj q t)
    (cost : degIn G (S \ D) p + degIn G (S \ D) t ≤ 9)
    (few : ∀ q ∈ D, degIn G S q ≤ 7) :
    ∃ c, Good G c S ∧ c p ∉ seen G c S t := by
  let R := S \ D
  have pt : p ≠ t := fun e => ht (e ▸ sub hp)
  obtain ⟨c, good, same⟩ := merge_pair h (R := R)
    (show p ∉ R by simp [R, hp]) (show t ∉ R by simp [R, ht]) pt (miss p hp)
    (nb_pair_le.trans cost)
  let A := insert p R
  have small : A ⊆ S := insert_subset (sub hp) sdiff_subset
  have old : Good G c A := good.mono (by
    intro z hz
    rcases mem_insert.mp hz with rfl | i
    · exact mem_union_right _ (mem_insert_self ..)
    · exact mem_union_left _ i)
  have union : A ∪ (S \ A) = S := by rw [union_comm, sdiff_union_of_subset small]
  obtain ⟨d, keep, ok⟩ := extend_greedy old (sdiff_disjoint (s := A) (t := S)) (by
    intro q hq
    rw [union]
    apply few
    obtain ⟨i, j⟩ := mem_sdiff.mp hq
    exact by_contra fun e => j (mem_insert_of_mem (mem_sdiff.mpr ⟨i, e⟩)))
  rw [union] at ok
  refine ⟨d, ok, ?_⟩
  intro conflict
  obtain ⟨q, hq, e, eq⟩ := mem_seen.mp conflict
  have qr : q ∈ R := mem_sdiff.mpr ⟨hq, fun i => miss q i e.symm⟩
  rw [keep q (mem_insert_of_mem qr), keep p (mem_insert_self ..), same] at eq
  exact good.2 _ (mem_union_left _ qr) _ (by simp) e.symm eq

namespace SecondFive

variable {F P : Finset V} {b w x p t : V}

/-- P has the two fixed contacts x and b, so at most seven neighbours
remain in the exterior for the greedy completion. -/
theorem outside_degree (s : SecondFive G F b w x P) (m : Minimum G) (hp : p ∈ P) :
    degIn G (exterior F b w) p ≤ 7 := by
  have eq : degIn G (F ∪ {b, w}) p = 2 := by
    rw [degIn, s.contacts m hp, card_pair (s.display.left x s.centre).ne.symm]
  have h := deg_compl m.childMinimal (F ∪ {b, w}) p
  unfold exterior
  omega

/-- Four deleted neighbours at p and five at t pay the prescription cost. -/
theorem cost (s : SecondFive G F b w x P) (m : Minimum G)
    (hp : p ∈ P) (ht : t ∈ F.erase x) :
    degIn G (exterior F b w \ P) p ≤ 5 ∧ degIn G (exterior F b w \ P) t ≤ 4 := by
  have eq := degIn_union (G := G) (sdiff_disjoint (s := P) (t := exterior F b w)) p
  rw [sdiff_union_of_subset s.outside] at eq
  have pc : CliqueOn G P := fun _ i _ j ne =>
    s.five.isClique (mem_insert_of_mem (mem_insert_of_mem i))
      (mem_insert_of_mem (mem_insert_of_mem j)) ne
  have lo := clique_degIn pc hp
  rw [s.three] at lo
  have bound := s.outside_degree m hp
  have dt := (s.display.core_degree (mem_erase.mp ht).2).trans (m.degree_le t)
  rw [s.four] at dt
  exact ⟨by omega, (degIn_mono sdiff_subset t).trans (by omega)⟩

/-- C184 v2. The second five would yield an exterior colouring in which
a colour seen by x is absent from the exterior neighbours of t. -/
theorem impossible (s : SecondFive G F b w x P) (m : Minimum G) : False := by
  obtain ⟨p, hp⟩ := card_pos.mp (show 0 < P.card by rw [s.three]; decide)
  obtain ⟨t, ht⟩ := card_pos.mp (show 0 < (F.erase x).card by
    rw [card_erase_of_mem s.centre, s.four]; decide)
  have tf := (mem_erase.mp ht).2
  have out : t ∉ exterior F b w := by simp [exterior, tf]
  obtain ⟨d, e⟩ := s.cost m hp ht
  obtain ⟨c, ok, avoid⟩ := prescribe_and_extend m.childMinimal s.outside hp out
    (fun q hq => (s.misses m hq).1 t ht) (by omega) (fun q hq => s.outside_degree m hq)
  obtain ⟨_, _, rows⟩ := s.display.rows m.toCounterexample ok
  apply avoid
  rw [(rows t tf).1, ← (rows x s.centre).1]
  exact mem_seen.mpr ⟨p, s.outside hp, (s.hits hp).1.symm, rfl⟩

end SecondFive

/-- Manuscript form with only graph and finite-set hypotheses. -/
theorem no_second_five (m : Minimum G) {F P : Finset V} {b w x : V}
    (four : G.IsNClique 4 F) (ne : b ≠ w) (nonedge : ¬ G.Adj b w)
    (left : ∀ v ∈ F, G.Adj b v) (right : ∀ v ∈ F, G.Adj w v) (hx : x ∈ F)
    (outside : Disjoint P (F ∪ {b, w})) :
    ¬ G.IsNClique 5 (insert x (insert b P)) := by
  intro five
  have display : Display G F b w :=
    ⟨fun _ i _ j e => four.isClique i j e, four.card_eq.ge, ne, nonedge, left, right⟩
  exact SecondFive.impossible ⟨display, four.card_eq, hx,
    fun _ i => mem_sdiff.mpr ⟨mem_univ _, disjoint_left.mp outside i⟩, five⟩ m

end BK9.V3.Tips
