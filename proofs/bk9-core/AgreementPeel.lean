import AgreementFrame

/-! Greedy recovery when the edge added to a forced pair hits a terminal triangle. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S A B D P Z : Finset V} {x y v q r : V}

def Together (G : SimpleGraph V) (A : Finset V) (x y : V) :=
  ∃ c, FourOn G A c ∧ c x = c y

theorem put {c : V → ℕ} (hc : FourOn G (A \ B) c) (cl : ∀ i ∈ B, ∀ j ∈ B, ¬ G.Adj i j)
    (few : #(B.biUnion (anchors G (A \ B))) ≤ 3) :
    ∃ d, FourOn G A d ∧ (∀ i ∉ B, d i = c i) ∧ ∀ i ∈ B, ∀ j ∈ B, d i = d j := by
  have small := (card_image_le (f := c)).trans few
  obtain ⟨a,m,no⟩ := exists_mem_notMem_of_card_lt_card
    (small.trans_lt (show 3 < #(range 4) by decide))
  let d (i : V) := if i ∈ B then a else c i
  have cross {i j} (u : i ∈ B) (w : j ∈ A \ B) (e : G.Adj i j) : a ≠ c j :=
    fun eq => no (mem_image.mpr ⟨j,mem_biUnion.mpr ⟨i,u,mem_anchors.mpr ⟨w,e⟩⟩,eq.symm⟩)
  refine ⟨d,⟨?_,?_⟩,fun i h => by simp [d,h],fun i u j w => by simp [d,u,w]⟩
  · intro i u
    by_cases l : i ∈ B
    · simpa [d,l] using mem_range.mp m
    simpa [d,l] using hc.bound i (mem_sdiff.mpr ⟨u,l⟩)
  intro i u j w e
  by_cases l : i ∈ B <;> by_cases r : j ∈ B <;> simp only [d,l,r,↓reduceIte]
  · exact (cl i l j r e).elim
  · exact cross l (mem_sdiff.mpr ⟨w,r⟩) e
  · exact (cross r (mem_sdiff.mpr ⟨u,l⟩) e.symm).symm
  exact hc.valid i (mem_sdiff.mpr ⟨u,l⟩) j (mem_sdiff.mpr ⟨w,r⟩) e

theorem layer (base : Together G (A \ B) x y) (ox : x ∉ B) (oy : y ∉ B)
    (few : ∀ i ∈ B, degIn G A i ≤ 3) : Together G A x y := by
  induction B using Finset.induction_on generalizing A with
  | empty => simpa using base
  | @insert i B _ ih =>
    simp only [mem_insert,not_or] at ox oy
    have b : Together G ((A \ {i}) \ B) x y := by
      rw [sdiff_sdiff_left, singleton_union]
      exact base
    obtain ⟨c,hc,eq⟩ := ih b ox.2 oy.2 (fun j m =>
      (degIn_mono sdiff_subset j).trans (few _ (mem_insert_of_mem m)))
    have size : #(({i} : Finset V).biUnion (anchors G (A \ {i}))) ≤ 3 := by
      rw [singleton_biUnion]
      exact (degIn_mono sdiff_subset i).trans (few i (mem_insert_self ..))
    obtain ⟨d,h,k,_⟩ := put hc (by simp) size
    exact ⟨d,h,by rwa [k x (by simp [ox.1]),k y (by simp [oy.1])]⟩

theorem reserve (sub : A ⊆ S) (adj : B ⊆ anchors G S v) (dis : Disjoint A B) :
    degIn G A v + B.card ≤ degIn G S v := by
  have m : anchors G A v ⊆ A := filter_subset ..
  have u : anchors G A v ∪ B ⊆ anchors G S v := union_subset
    (fun _ h => mem_anchors.mpr ⟨sub (mem_anchors.mp h).1,(mem_anchors.mp h).2⟩) adj
  have l := card_le_card u
  rw [card_union_of_disjoint (dis.mono_left m)] at l
  exact l

/-- After removing v, peel q, then r, then each remaining vertex
of the far side. The two neighbors of y disappear in these layers. -/
theorem peel (crit : CriticalOn G S) (f : Frame G S)
    (hx : x ∈ S) (hy : y ∈ S) (hv : v ∈ S) (ne : x ≠ y) (miss : ¬ G.Adj x y)
    (xv : G.Adj x v) (yv : y ≠ v)
    (two : D.card = 2) (low : D ⊆ lowPart G 4 S) (cl : CliqueOn G D)
    (xd : D ⊆ anchors G S x) (yd : D ⊆ anchors G S y) (vd : D ⊆ anchors G S v)
    (ql : q ∈ lowPart G 4 S) (qv : G.Adj q v)
    (rs : r ∈ S) (rq : G.Adj r q) (rl : degIn G S r = 4 ∨ G.Adj r v)
    (zp : ∀ z ∈ Z, {q,r} ⊆ anchors G S z) (zs : Z ⊆ S)
    (xo : x ∉ insert q (insert r Z)) (yo : y ∉ insert q (insert r Z))
    (ps : P.card = 2) (py : P ⊆ anchors G S y) (dp : Disjoint D P)
    (gone : P ⊆ insert q (insert r Z)) : False := by
  let A := S \ D
  let B := A \ {v}
  let C := B \ {q}
  let F := C \ {r}
  have out {i} (h : D ⊆ anchors G S i) : i ∉ D :=
    fun m => (mem_anchors.mp (h m)).2.ne rfl
  have ox := out xd
  have oy := out yd
  have ov := out vd
  simp only [mem_insert,not_or] at xo yo
  have asub : A ⊆ S := sdiff_subset
  have bsub : B ⊆ S := sdiff_subset.trans asub
  have csub : C ⊆ S := sdiff_subset.trans bsub
  have fsub : F ⊆ S := sdiff_subset.trans csub
  have sub : F \ Z ⊆ S := sdiff_subset.trans fsub
  have step : Together G (F \ Z) x y := by
    let E := (F \ Z) \ {x,y}
    have es : E ⊆ S := sdiff_subset.trans sub
    have ex : x ∉ E := by simp [E]
    obtain ⟨c,hc,ok⟩ := crit.colour_proper (ssubset_of_subset_of_ne es
      (fun eq => ex (eq.symm ▸ hx)))
    have dx := reserve es (insert_subset (mem_anchors.mpr ⟨hv,xv⟩) xd)
      (by simp [Finset.disjoint_left,E,F,C,B,A]; tauto)
    have dy := reserve es (union_subset yd py)
      (by
        refine Finset.disjoint_left.mpr fun i m n => ?_
        have z := (mem_union.mp n).imp_right (fun l => gone l)
        simp only [E,F,C,B,A,mem_sdiff,mem_singleton,mem_insert] at m z
        tauto)
    rw [card_insert_of_notMem ov,two] at dx
    rw [card_union_of_disjoint dp,two,ps] at dy
    have few : #(({x,y} : Finset V).biUnion (anchors G E)) ≤ 3 := by
      rw [biUnion_insert,singleton_biUnion]
      apply (card_union_le ..).trans
      change degIn G E x + degIn G E y ≤ 3
      have := f.cap x hx
      have := f.cap y hy
      omega
    obtain ⟨d,h,_,k⟩ := put (FourOn.mk hc ok)
      (by simp [miss,show ¬ G.Adj y x from fun e => miss e.symm]) few
    exact ⟨d,h,k x (by simp) y (by simp)⟩
  have next := layer step xo.2.2 yo.2.2 (by
    intro z m
    have l := reserve fsub (zp z m) (by simp [Finset.disjoint_left,F,C]; tauto)
    rw [card_pair rq.ne.symm] at l
    have := f.cap _ (zs m)
    omega)
  have mid := layer next (by simp [xo.2.1]) (by simp [yo.2.1]) (by
    intro i m
    rw [mem_singleton.mp m]
    have qs := (mem_filter.mp ql).1
    rcases rl with l|l
    · have w := reserve csub (singleton_subset_iff.mpr (mem_anchors.mpr ⟨qs,rq⟩)) disjoint_sdiff.symm
      rw [card_singleton] at w
      omega
    have w := reserve csub (insert_subset (mem_anchors.mpr ⟨qs,rq⟩)
      (singleton_subset_iff.mpr (mem_anchors.mpr ⟨hv,l⟩)))
      (by simp [Finset.disjoint_left,C,B]; tauto)
    rw [card_pair qv.ne] at w
    have := f.cap _ rs
    omega)
  have last := layer mid (by simp [xo.1]) (by simp [yo.1]) (by
    intro i m
    rw [mem_singleton.mp m]
    have l := reserve bsub (singleton_subset_iff.mpr (mem_anchors.mpr ⟨hv,qv⟩)) disjoint_sdiff.symm
    rw [card_singleton,(mem_filter.mp ql).2] at l
    omega)
  obtain ⟨c,hc,eq⟩ := layer last (by simp [xv.ne]) (by simp [yv]) (by
    intro i m
    rw [mem_singleton.mp m]
    have l := reserve asub vd disjoint_sdiff.symm
    have := f.cap _ hv
    omega)
  obtain ⟨i,m⟩ := card_pos.mp (show 0 < D.card by omega)
  exact ne (crit.no_repetition low (clique_two_conn cl).1 hc m
    (mem_anchors.mpr ⟨mem_sdiff.mpr ⟨hx,ox⟩,(mem_anchors.mp (xd m)).2.symm⟩)
    (mem_anchors.mpr ⟨mem_sdiff.mpr ⟨hy,oy⟩,(mem_anchors.mp (yd m)).2.symm⟩) eq)

end BK9.V3.Agreement
