import AgreementSeparate

/-! Two separated connections also rule out a third agreeing vertex
of residual degree three when both connections reach it. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S R T D U : Finset V} {F : Finset (Finset V)} {x y z : V}

theorem Bundle.twoFree (p : Bundle G R T F x y) (size : F.card = 2)
    (dx : degIn G R x ≤ 4) (dy : degIn G R y ≤ 4)
    (a : ForcedPair G R x y) {c : V → ℕ}
    (hc : FourOn G (Common.off R T x y) c) :
    #(Grid.free G (Common.off R T x y) c x) ≤ 2 := by
  let A := Grid.free G (Common.off R T x y) c x
  obtain ⟨E,small,ok⟩ := p.budget hc
  have eq := p.palette dx dy size.ge a hc
  have hit {i j} (m : i ∈ A) (n : j ∈ A) (d : i ≠ j) : ({i,j} : Finset ℕ) ∈ E := by
    by_contra no
    obtain ⟨f,v,l,r,_⟩ := ok i m j (eq ▸ n) (by simpa [signal,d] using no)
    exact d (l.symm.trans ((a.2.2.2 f v).trans r))
  change A.card ≤ 2
  by_contra! many
  obtain ⟨i,m⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨j,n,d⟩ := exists_mem_ne (show 1 < A.card by omega) i
  obtain ⟨k,l,o⟩ := exists_mem_notMem_of_card_lt_card ((card_pair d).trans_lt many)
  simp only [mem_insert,mem_singleton,not_or] at o
  have same : E = {{j,i},{k,i}} := by
    have ne : ({j,i} : Finset ℕ) ≠ {k,i} := by
      intro b
      have u : k ∈ ({j,i} : Finset ℕ) := b.symm ▸ mem_insert_self ..
      simp [o] at u
    exact (eq_of_subset_of_card_le (insert_subset (hit n m d)
      (singleton_subset_iff.mpr (hit l m o.2))) (by rw [card_pair ne]; omega)).symm
  have u := hit l n o.1
  rw [same,mem_insert,mem_singleton] at u
  have b : i ∈ ({k,j} : Finset ℕ) := by rcases u with r|r <;> rw [r] <;> simp
  simp [d.symm,Ne.symm o.2] at b

theorem Bundle.tight (p : Bundle G R T F x y) (size : F.card = 2)
    (dx : degIn G R x ≤ 4) (dy : degIn G R y ≤ 4)
    (a : ForcedPair G R x y) (col : ColOn G R 4) : degIn G R x = 4 := by
  obtain ⟨c,g,h⟩ := col
  let W := Common.off R T x y
  let A := Grid.free G W c x
  have hc : FourOn G W c :=
    (show FourOn G R c from ⟨g,h⟩).restrict (sdiff_subset.trans sdiff_subset) (fun _ _ _ _ e => e)
  have le : A.card ≤ 2 := p.twoFree size dx dy a hc
  have k : 4 - #((anchors G W x).image c) ≤ A.card := by
    simpa only [card_range] using (le_card_sdiff (t := range 4) (s := (anchors G W x).image c))
  have d : #((anchors G W x).image c) ≤ degIn G (R \ T) x :=
    card_image_le.trans (degIn_mono sdiff_subset x)
  have sum := degIn_union (G := G) (disjoint_sdiff (s := T) (t := R)) x
  rw [union_sdiff_of_subset p.sub,p.degree x p.first,size] at sum
  omega

theorem Apart.tight (p : Apart G R D U) (o : x ∉ D ∪ U) (t : y ∉ D ∪ U)
    (dc : ConnOn G D) (uc : ConnOn G U)
    (dx : 0 < degIn G D x) (dy : 0 < degIn G D y)
    (ux : 0 < degIn G U x) (uy : 0 < degIn G U y)
    (ex : degIn G R x ≤ 4) (ey : degIn G R y ≤ 4) (a : ForcedPair G R x y)
    (col : ColOn G R 4) : degIn G R x = 4 := by
  obtain ⟨A,l,c,i,j⟩ := trim dc dx dy
  obtain ⟨B,m,d,k,r⟩ := trim uc ux uy
  have q := p.subset l m
  have inc := union_subset_union l m
  have w := twoPieces q.ds q.us q.dl q.ul c d q.dis q.miss
    (mem_sdiff.mpr ⟨a.1,fun s => o (inc s)⟩) (mem_sdiff.mpr ⟨a.2.1,fun s => t (inc s)⟩)
    a.2.2.1 (a.missing col).missing i j k r
  obtain ⟨v,n,_⟩ := degIn_pos_iff.mp (show 0 < degIn G A x by omega)
  have ne : A ≠ B := fun f => disjoint_left.mp q.dis n (f ▸ n)
  exact w.tight (card_pair ne) ex ey a col

end BK9.V3.Agreement
