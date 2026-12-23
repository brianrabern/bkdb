import DirectGeometry

/-! # XIV §§4.2–4.3. Exclusions in the original witness. -/
namespace BK9.V3.Direct.Geometry
open Finset Reverse HighLabels
variable {V : Type} [DecidableEq V] [Fintype V] {G J K : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel J.Adj] [DecidableRel K.Adj] {S L R : Finset V}
    {P : Finset (Finset V)} {t : V → Finset V} {m : V → V} {i j : V}
    (c : Geometry G J S P t m) (g : Minimum G) (sub : J ≤ G)
    (ore : FiveOreOn J S) (r : ProtectedReduction J S P t m K R)

include c r

omit [DecidableRel G.Adj] in
theorem contacts (hi : i ∈ protectedSet J S P) (hj : j ∈ protectedSet J S P)
    (l : Link J S L (c.frame i hi) (c.frame j hj)) : TwinContacts (c.frame i hi) L := by
  intro twin x u
  exact (c.classify r hi u).imp (l.left _ u) (fun h => c.wing _ hi h u twin.same)

omit [DecidableRel G.Adj] in
theorem lows (hi : i ∈ protectedSet J S P) (hj : j ∈ protectedSet J S P)
    (l : Link J S L (c.frame i hi) (c.frame j hj))
    (no : ∀ a, HighAt J S a → ¬ J.Adj i a) : (c.frame i hi).E i ⊆ L :=
  fun _ u => l.left _ u ((c.classify r hi u).resolve_right (fun h => no _ h (l.edge u)))

include g sub ore

theorem disjoint (hi : i ∈ protectedSet J S P) (hj : j ∈ protectedSet J S P) (n : i ≠ j) :
    Disjoint (c.frame i hi).block (c.frame j hj).block :=
  (c.split _ hi _ hj (r.family.disjoint _ hi _ hj n)).resolve_right
    fun h => c.protected_apart g sub ore r hi hj h.1

theorem low (hi : i ∈ protectedSet J S P) : HasLow J S (c.frame i hi) :=
  c.isolated_low _ hi (fun _ hj => c.protected_apart g sub ore r hi hj)

/-- The mixed case uses the uncoloured tip in the second extension,
even when that tip completes the opposite four of the first. -/
theorem no_arrow (hi : i ∈ protectedSet J S P) (hj : j ∈ protectedSet J S P)
    (e : Arrow J m i j) : False := by
  change J.Adj i (m j) at e
  have n : j ≠ i := by
    rintro rfl
    exact (r.family.terminal _ hi).missing e
  obtain ⟨L,l⟩ := c.link sub ore r hj hi n (.inr rfl) (.inl rfl) e.symm
  have rev : ¬ J.Adj j (m i) := by
    intro h
    exact (r.family.terminal _ hj).ne (r.lifts.unique _ (r.marks hj) _ (r.marks hi) _ _ _ _
      (.inl rfl) (.inr ⟨hi,rfl⟩) h (.inr ⟨hj,rfl⟩) (.inl rfl) e.symm).1
  have old := l.all_old (c.protected_apart g sub ore r hj hi) rev
  obtain ⟨a,ai,al⟩ := c.low g sub ore r hi
  obtain ⟨b,bi,bl⟩ := c.low g sub ore r hj
  exact l.mixed g (c.disjoint g sub ore r hj hi n) (c.contacts r hj hi l)
    (c.away _ hj _ hi) old ⟨b,bi,l.left _ bi bl⟩ ai (l.right _ ai al) e.symm

theorem isolated (hi : i ∈ protectedSet J S P) (hj : j ∈ protectedSet J S P)
    (e : J.Adj (m i) (m j)) (u : ∀ a, HighAt J S a → ¬ J.Adj i a)
    (v : ∀ a, HighAt J S a → ¬ J.Adj j a) : False := by
  have n : i ≠ j := fun k => e.ne (congrArg m k)
  obtain ⟨L,l⟩ := c.link sub ore r hi hj n (.inr rfl) (.inr rfl) e
  exact l.isolated g (c.disjoint g sub ore r hi hj n) (c.away _ hi _ hj) (c.away _ hj _ hi)
    e (c.lows r hi hj l u) (c.lows r hj hi l.flip v) (r.bound _ l.gterm.hy)

theorem displayEdges : DisplayEdges J S P m := by
  refine ⟨fun {_ _} => c.protected_apart g sub ore r,fun {_ _} => c.isolated g sub ore r,?_,?_⟩
  · intro i j hi hj e
    exact (c.no_arrow g sub ore r hi hj e).elim
  rintro _ _ _ _ _ _ _ _ ⟨i,hi,j,hj,e,_⟩
  exact (c.no_arrow g sub ore r hi hj e).elim

end BK9.V3.Direct.Geometry
