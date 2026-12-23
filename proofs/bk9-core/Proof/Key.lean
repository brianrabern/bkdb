import District
open Finset
namespace BK9.F.Parts
open Reverse MuleLists MuleLemmas K6Free Hyper
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A B R X K D U F : Finset V} {p q r s : V}

def Key (G : SimpleGraph V) (X : Finset V) (p : V) := ∀ q ∈ X, q ≠ p → G.Adj q p

theorem completeFour (m : Minimum G) (a : G.IsNClique 6 A)
    (pa : p ∈ A) (qa : q ∈ A) (pq : p ≠ q)
    (i : r ∈ part G A) (j : s ∈ part G A) (h : ¬ G.Adj p r) (k : ¬ G.Adj q s)
    (rp : r ≠ p) (sq : s ≠ q) : False := by
  have ra : r ∉ A := fun e => h (a.isClique pa e rp.symm)
  have sa : s ∉ A := fun e => k (a.isClique qa e sq.symm)
  have all (u) (ui : u ∈ part G A) (x) (xa : x ∈ A) (n : ¬ G.Adj x u)
      (y) (ya : y ∈ A) (yx : y ≠ x) : G.Adj y u := by
    by_contra z
    exact yx (card_le_one.mp (atMostOne m a ui)
      y (mem_sdiff.mpr ⟨ya,fun t => z (mem_anchors.mp t).2.symm⟩)
      x (mem_sdiff.mpr ⟨xa,fun t => n (mem_anchors.mp t).2.symm⟩))
  have rs : r ≠ s := fun e => k (e ▸ all _ i _ pa h _ qa pq.symm)
  let D := A \ {p,q}
  let U := insert r (insert s A)
  have as : A ⊆ U := (subset_insert ..).trans (subset_insert ..)
  have fs : D ⊆ U := sdiff_subset.trans as
  have fl : D.card = 4 := by
    have e := card_sdiff_add_card_eq_card (pair_subset_of_mem pa qa)
    rw [card_pair pq,a.card_eq] at e
    unfold D
    omega
  have full (x) (xd : x ∈ D) (y) (yu : y ∈ U \ D) : G.Adj x y := by
    obtain ⟨xa,xn⟩ := mem_sdiff.mp xd
    simp only [mem_insert,mem_singleton,not_or] at xn
    have ne : x ≠ y := fun z => (mem_sdiff.mp yu).2 (z ▸ xd)
    rcases mem_insert.mp (mem_sdiff.mp yu).1 with rfl|m
    · exact all _ i _ pa h _ xa xn.1
    rcases mem_insert.mp m with rfl|l
    · exact all _ j _ qa k _ xa xn.2
    exact a.isClique xa l ne
  have many (y) (ym : y ∈ U) : 5 ≤ degIn G U y := by
    apply le_trans _ (degIn_mono as y)
    rcases mem_insert.mp ym with rfl|n
    · exact five m a i
    rcases mem_insert.mp n with rfl|ya
    · exact five m a j
    have := clique_deg a ya; omega
  exact forbid m fs (by omega) many full
    (show p ∈ U \ D by simp [D,U,pa]) (show r ∈ U \ D by simp [D,U,ra])
    (show q ∈ U \ D by simp [D,U,qa]) (show s ∈ U \ D by simp [D,U,sa])
    h k rp.symm pq (fun e => sa (e ▸ pa)) (fun e => ra (e ▸ qa)) rs sq.symm

theorem unique (m : Minimum G) (a : G.IsNClique 6 A) (pA : p ∈ A) (qA : q ∈ A)
    (n : ¬ Key G (part G A) p) (k : ¬ Key G (part G A) q) : p = q := by
  unfold Key at n k
  push Not at n k
  obtain ⟨r,i,rp,h⟩ := n
  obtain ⟨s,j,sq,z⟩ := k
  exact by_contra fun ne => completeFour m a pA qA ne i j
    (fun e => h e.symm) (fun e => z e.symm) rp sq

theorem together (m : Minimum G) (a : G.IsNClique 6 A) (ip : p ∈ part G A)
    (iq : q ∈ part G A) (e : G.Adj p q) :
    ∃ B, G.IsNClique 6 B ∧ part G B = part G A ∧ p ∈ B ∧ q ∈ B := by
  obtain ⟨R,r,t,k⟩ := mem_part.mp ip
  have eq := part_eq m r a t
  by_cases qr : q ∈ R
  · exact ⟨R,r,eq,k,qr⟩
  have u := five m r (eq.symm ▸ iq)
  have pm : p ∈ anchors G R q := mem_anchors.mpr ⟨k,e.symm⟩
  obtain ⟨Z,s,n⟩ := exists_subset_card_eq (show 4 ≤ ((anchors G R q).erase p).card by
    rw [card_erase_of_mem pm]; unfold degIn at u; omega)
  have sub : insert p Z ⊆ anchors G R q := insert_subset pm (s.trans (erase_subset ..))
  have rs : insert p Z ⊆ R := sub.trans (filter_subset ..)
  have cl : G.IsNClique 5 (insert p Z) := ⟨fun _ i _ j => r.isClique (rs i) (rs j),
    by rw [card_insert_of_notMem (fun h => (mem_erase.mp (s h)).1 rfl),n]⟩
  have b := cl.insert (fun _ i => (mem_anchors.mp (sub i)).2)
  have z : p ∈ insert q (insert p Z) := by simp
  exact ⟨_,b,(part_eq m b r (fun d => disjoint_left.mp d z k)).trans eq,z,mem_insert_self ..⟩

theorem independent (m : Minimum G) (a : G.IsNClique 6 A) (ip : p ∈ part G A)
    (iq : q ∈ part G A) (n : ¬ Key G (part G A) p) (k : ¬ Key G (part G A) q) :
    ¬ G.Adj p q := by
  intro e
  obtain ⟨_,b,eq,h,j⟩ := together m a ip iq e
  rw [← eq] at n k
  exact e.ne (unique m b h j n k)

end BK9.F.Parts
