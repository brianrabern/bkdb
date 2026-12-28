import TriTransport

/-! When the fourth exit fails, all three exit incidences go
to different low components after the double reduction. -/
namespace Reopen.Door.Clear.Tri
open SimpleGraph Finset Function
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q R U : Finset V} {x y z u v : V}

variable {f g : V → C} {i j k : V}

omit [Fintype V] [DecidableRel G.Adj] in
theorem swapHole (h : Hole G g x) (n : x ∉ Q) (mj : j ∈ Q) (mk : k ∈ Q)
    (cl : G.IsClique ↑Q)
    (safe : ∀ a ∈ Q, ∀ y ∉ Q, y ≠ x → G.Adj a y → g j ≠ g y ∧ g k ≠ g y) :
    Twins G g x j k := by
  refine ⟨h,?_,fun e => n (e.symm ▸ mj),fun e => n (e.symm ▸ mk)⟩
  have stay (a) (m : a ∈ Q) : Equiv.swap j k a ∈ Q := by
    rw [Equiv.swap_apply_def]; split_ifs <;> assumption
  have fix (a) (o : a ∉ Q) : Equiv.swap j k a = a :=
    Equiv.swap_apply_of_ne_of_ne (fun e => o (e.symm ▸ mj)) (fun e => o (e.symm ▸ mk))
  have arm (a) (m : a ∈ Q) (b) (o : b ∉ Q) (bx : b ≠ x) (e : G.Adj a b) :
      g (Equiv.swap j k a) ≠ g (Equiv.swap j k b) := by
    rw [fix b o,Equiv.swap_apply_def]
    split
    · exact (safe _ m _ o bx e).2
    split
    · exact (safe _ m _ o bx e).1
    exact h _ (by rintro rfl; contradiction) _ bx e
  intro a ax b bx e
  simp only [comp_apply]
  by_cases l : a ∈ Q
  · by_cases r : b ∈ Q
    · have sa := stay a l
      have sb := stay b r
      exact h _ (fun p => n (p ▸ sa)) _ (fun p => n (p ▸ sb))
        (cl sa sb ((Equiv.swap j k).injective.ne e.ne))
    exact arm _ l _ r bx e
  by_cases r : b ∈ Q
  · exact (arm _ r _ l ax e.symm).symm
  rw [fix _ l,fix _ r]
  exact h _ ax _ bx e

theorem Thin.mobile (thin : Thin G Q f i) (T : Triple G Q) (m : i ∈ Q) (h : Hole G f i)
    (a : x ∈ donors G Q f i u) (mj : j ∈ Q) (mk : k ∈ Q) (ju : j ≠ u) (ku : k ≠ u) :
    ∃ g, Twins G g x j k ∧ ∀ y ∉ Q, g y = f y := by
  obtain ⟨n,w,p,s⟩ := donor_iff.mp a
  obtain ⟨l,r,eq,colors⟩ := p.good m h
  let g := update w u (w x)
  have free (y) (o : y ∉ Q) : g y = f y :=
    (update_of_ne (show y ≠ u by rintro rfl; contradiction) (w x) w).trans (eq y o)
  refine ⟨g,swapHole (s.slide r) n mj mk T.clique ?_,free⟩
  intro b mb y ny _ e
  have pair : sparePair Q w u = sparePair Q f i := by simp only [sparePair,colors]
  have Y : g y ∈ sparePair Q w u := by rw [free y ny,pair]; exact thin.outside mb ny e
  change g j ≠ g y ∧ g k ≠ g y
  have gj : g j = w j := update_of_ne ju ..
  have gk : g k = w k := update_of_ne ku ..
  rw [gj,gk]
  exact ⟨spare_iff.mp Y j mj ju,spare_iff.mp Y k mk ku⟩


theorem Thin.parallel (thin : Thin G Q f i) (bad : ¬G.Colorable 4) (T : Triple G Q)
    (m : i ∈ Q) (h : Hole G f i) (cap : Cap G) (_mu : u ∈ Q)
    (a : x ∈ donors G Q f i u) (lx : G.degree x ≤ 4) (ly : G.degree y ≤ 4)
    (path : (lows G).Reachable ⟨x,lx⟩ ⟨y,ly⟩) (mj : j ∈ Q) (ju : j ≠ u)
    (hit : G.Adj j y) : ∀ k ∈ Q, k ≠ u → G.Adj k y := by
  intro k mk ku
  by_cases d : j = k
  · exact d ▸ hit
  obtain ⟨g,b,_⟩ := thin.mobile T m h a mj mk ju ku
  exact ((b.lowPath bad T cap mj mk d lx ly path).mp hit.symm).symm

theorem Thin.singleOrAll (thin : Thin G Q f i) (bad : ¬G.Colorable 4) (T : Triple G Q)
    (m : i ∈ Q) (h : Hole G f i) (cap : Cap G) (mu : u ∈ Q)
    (a : x ∈ donors G Q f i u) : Single G Q x ∨ Common G Q x := by
  have n := (donor_iff.mp a).1
  have lx := T.low cap ⟨n,u,mu,exits a⟩
  by_cases all : ∀ v ∈ Q, G.Adj v x → v = u
  · exact .inl fun v mv w mw e q => (all _ mv e).trans (all _ mw q).symm
  push Not at all
  obtain ⟨j,mj,e,d⟩ := all
  refine .inr ⟨n,fun k mk => ?_⟩
  by_cases eq : k = u
  · exact eq.symm ▸ exits a
  exact thin.parallel bad T m h cap mu a lx lx .rfl mj d e k mk eq

theorem otherCommon (bad : ¬G.Colorable 4) (T : Triple G Q) (m : i ∈ Q)
    (h : Hole G f i) (cap : Cap G) (thin : Thin G Q f i) (mu : u ∈ Q) (mv : v ∈ Q)
    (d : u ≠ v) (a : x ∈ donors G Q f i u) (b : y ∈ donors G Q f i v)
    (lx : G.degree x ≤ 4) (ly : G.degree y ≤ 4)
    (path : (lows G).Reachable ⟨x,lx⟩ ⟨y,ly⟩) : Common G Q y := by
  rcases thin.singleOrAll bad T m h cap mv b with s|r
  · exfalso
    have size : #({u,v} : Finset V) < #Q := by rw [card_pair d,T.size]; decide
    obtain ⟨k,mk,no⟩ := exists_mem_notMem_of_card_lt_card size
    simp only [mem_insert,mem_singleton,not_or] at no
    have e := thin.parallel bad T m h cap mu a lx ly path mv d.symm (exits b) k mk no.1
    exact no.2 (s k mk v mv e (exits b))
  exact r

theorem Thin.split (thin : Thin G Q f i) (bad : ¬G.Colorable 4) (T : Triple G Q)
    (m : i ∈ Q) (h : Hole G f i) (cap : Cap G) (nd : ¬Double G Q) (ne : x ≠ y)
    (mu : u ∈ Q) (mv : v ∈ Q) (d : u ≠ v)
    (a : x ∈ donors G Q f i u) (b : y ∈ donors G Q f i v)
    (lx : G.degree x ≤ 4) (ly : G.degree y ≤ 4) :
    ¬(lows G).Reachable ⟨x,lx⟩ ⟨y,ly⟩ := by
  intro path
  have X := otherCommon bad T m h cap thin mv mu d.symm b a ly lx path.symm
  have Y := otherCommon bad T m h cap thin mu mv d a b lx ly path
  exact nd ⟨x,y,ne,X,Y⟩
end Reopen.Door.Clear.Tri
