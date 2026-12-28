import AgreementThree

/-! Two separated connected pieces cannot each touch all three agreeing
vertices once. No hypothesis about minimal counterexamples is needed. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest Function
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {R T D U : Finset V} {F : Finset (Finset V)} {x y z : V} {c d : V → ℕ} {b : ℕ}

namespace Bundle
variable (p : Bundle G R T F x y)
include p

omit [Fintype V] in
theorem freeEq : Grid.free G (Common.off R T x y) c x = Grid.free G (R \ T) c x := by
  have eq : anchors G (Common.off R T x y) x = anchors G (R \ T) x := by
    ext i
    simp only [Common.off,mem_anchors,mem_sdiff,mem_insert,mem_singleton]
    have := p.miss
    have : ¬ G.Adj x x := fun e => e.ne rfl
    grind
  rw [Grid.free,Grid.free,eq]

omit p [Fintype V] in
theorem turn (hc : FourOn G U c) (m : x ∈ U) (k : b ∈ Grid.free G U c x) :
    FourOn G U (update c x b) := by
  have u : b ∈ Grid.free G (U.erase x) c x := by
    refine mem_sdiff.mpr ⟨(mem_sdiff.mp k).1,fun r => (mem_sdiff.mp k).2 ?_⟩
    obtain ⟨i,n,e⟩ := mem_image.mp r
    obtain ⟨l,g⟩ := mem_anchors.mp n
    exact mem_image.mpr ⟨i,mem_anchors.mpr ⟨(mem_erase.mp l).2,g⟩,e⟩
  have t := extendOne (hc.restrict (erase_subset x _) (fun _ _ _ _ e => e)) (notMem_erase x U) u
  rwa [insert_erase m] at t

theorem sameVeto (size : F.card = 2) (left : D ∈ F) (right : U ∈ F)
    (middle : ∃ A ∈ F, ¬ ListCol G A (residual G R T d))
    (bc : ¬ ListCol G D (residual G R T (update c x b)))
    (bf : ¬ ListCol G U (residual G R T (update c y b)))
    (eq : d = update (update c x b) y b) (bound : b < 4)
    (nx : b ≠ c x) (ny : b ≠ c y) : D = U := by
  subst d
  obtain ⟨A,m,no⟩ := middle
  have l : D ≠ A := by
    rintro rfl
    exact (p.piece _ m).single p.my (p.second _ m) b bound (update_self ..)
      (by rw [update_of_ne p.sep.symm]; exact ny.symm)
      (fun _ _ e => by rw [update_of_ne e]) no bc
  have r : U ≠ A := by
    rintro rfl
    refine (p.piece _ m).single p.mx (p.first _ m) b bound ?_ ?_ ?_ no bf
    · rw [update_of_ne p.sep,update_self]
    · rw [update_of_ne p.sep]; exact nx.symm
    intro i _ e
    by_cases k : i = y
    · simp [k]
    rw [update_of_ne k,update_of_ne k,update_of_ne e]
  have pair : F = {D,A} := (eq_of_subset_of_card_le
    (insert_subset left (singleton_subset_iff.mpr m)) (by rw [card_pair l,size])).symm
  rw [pair,mem_insert,mem_singleton] at right
  exact (right.resolve_right r).symm

theorem noTripods (q : Bundle G R T F x z) (size : F.card = 2)
    (dx : degIn G R x ≤ 4) (dy : degIn G R y ≤ 4) (dz : degIn G R z ≤ 4)
    (a : ForcedPair G R x y) (pin : ForcedPair G R x z) (yz : y ≠ z)
    (col : ColOn G R 4) : False := by
  obtain ⟨c,h,k⟩ := col
  have g : FourOn G R c := ⟨h,k⟩
  have hc : FourOn G (R \ T) c := g.restrict sdiff_subset (fun _ _ _ _ e => e)
  have e := a.2.2.2 _ g
  have f := pin.2.2.2 _ g
  obtain ⟨b,u,nx⟩ := exists_mem_ne (size.ge.trans (p.options dx c)) (c x)
  have lt := mem_range.mp (mem_sdiff.mp u).1
  rw [p.freeEq] at u
  have ny : b ≠ c y := e ▸ nx
  have nz : b ≠ c z := f ▸ nx
  have change {v} (r : Bundle G R T F x v) (cap : degIn G R v ≤ 4)
      (ag : ForcedPair G R x v) :
      FourOn G (R \ T) (update c v b) ∧ FourOn G (R \ T) (update (update c x b) v b) := by
    have eq := r.palette dx cap size.ge ag (hc.restrict sdiff_subset (fun _ _ _ _ e => e))
    rw [r.freeEq,show Common.off R T x v = Common.off R T v x by
      simp only [Common.off,Finset.pair_comm x v],r.rev.freeEq] at eq
    have m := eq ▸ u
    refine ⟨turn hc r.my m,turn (turn hc p.mx u) r.my ?_⟩
    refine mem_sdiff.mpr ⟨mem_range.mpr lt,fun s => (mem_sdiff.mp m).2 ?_⟩
    obtain ⟨j,l,t⟩ := mem_image.mp s
    have jx : j ≠ x := by rintro rfl; exact r.miss (mem_anchors.mp l).2.symm
    exact mem_image.mpr ⟨j,l,by rwa [update_of_ne jx] at t⟩
  obtain ⟨cy,cxy⟩ := change p dy a
  obtain ⟨cz,cxz⟩ := change q dz pin
  obtain ⟨A,ma,ba⟩ := p.reject (turn hc p.mx u) a (by rw [update_self,update_of_ne p.sep.symm]; exact ny)
  obtain ⟨B,mb,bb⟩ := p.reject cy a (by rw [update_self,update_of_ne p.sep]; exact nx.symm)
  obtain ⟨C,mc,bc⟩ := q.reject cz pin (by rw [update_self,update_of_ne q.sep]; exact nx.symm)
  have ab := p.sameVeto size ma mb (q.reject cxy pin (by
    rw [update_of_ne p.sep,update_self,update_of_ne yz.symm,update_of_ne q.sep.symm]; exact nz))
      ba bb rfl lt nx ny
  have ac := q.sameVeto size ma mc (p.reject cxz a (by
    rw [update_of_ne q.sep,update_self,update_of_ne yz,update_of_ne p.sep.symm]; exact ny))
      ba bc rfl lt nx nz
  subst B
  subst C
  exact (p.piece A ma).three p.mx p.my q.my p.sep q.sep yz (p.first _ ma) e f lt nx ba bb bc
end Bundle
end BK9.V3.Agreement
