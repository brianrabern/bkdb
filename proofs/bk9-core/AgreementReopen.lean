import AgreementDescent

/-! A third agreeing vertex precludes a common contact in either of two
separated connections. In fact the other connection can be deleted. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {R S T D U : Finset V} {F : Finset (Finset V)} {x y z : V} {c : V → ℕ}

namespace Bundle
variable (p : Bundle G R T F x y)
include p

omit [Fintype V] in
theorem degreeDrop (n : D ∈ F) (dx : degIn G R x ≤ 4) : degIn G (R \ D) x ≤ 3 := by
  have k := degIn_union (G := G) (disjoint_sdiff (s := D) (t := R)) x
  rw [union_sdiff_of_subset ((p.piece D n).inside.trans p.sub),p.first D n] at k
  omega

omit [Fintype V] in
theorem mustFail (m : D ∈ F) (a : ForcedPair G R x y)
    (hc : FourOn G (R \ D) c) (diff : c x ≠ c y) :
    ¬ ListCol G D (residual G R T c) := by
  have dom : R \ T ⊆ R \ D := sdiff_subset_sdiff (Finset.Subset.refl _) (p.piece D m).inside
  intro col
  have all (A) (n : A ∈ F) : ListCol G A (residual G R T c) := by
    by_cases eq : D = A
    · exact eq ▸ col
    have keep {i} (k : i ∈ A) : i ∈ R \ D :=
      mem_sdiff.mpr ⟨p.sub ((p.piece A n).inside k),
        fun l => disjoint_left.mp (p.dis m n eq) l k⟩
    refine ⟨c,fun i k => mem_sdiff.mpr ⟨mem_range.mpr (hc.bound i (keep k)),?_⟩,
      fun _ l _ r e => hc.valid _ (keep l) _ (keep r) e⟩
    intro h
    obtain ⟨j,t,g⟩ := mem_image.mp h
    obtain ⟨v,e⟩ := mem_anchors.mp t
    exact hc.valid i (keep k) j (dom v) e g.symm
  obtain ⟨d,b,k⟩ := p.putBack (hc.restrict dom (fun _ _ _ _ e => e)) all
  exact diff ((k _ p.mx).symm.trans ((a.2.2.2 d b).trans (k _ p.my)))

/-- On the exterior of either one of two pieces we can also try a
diagonal color different from the color at z. A piece blocking the
original unequal pair cannot block this trial as well. -/
theorem diagonal (m : D ∈ F) (sz : 2 ≤ F.card)
    (dx : degIn G R x ≤ 4) (dy : degIn G R y ≤ 4)
    (a : ForcedPair G R x y) (hc : FourOn G (R \ D) c) (diff : c x ≠ c y)
    (zm : z ∈ Common.off R T x y) :
    ∃ d, FourOn G (R \ T) d ∧ d x = d y ∧ d x ≠ d z ∧ (∀ i ∈ Common.off R T x y, d i = c i) ∧
      ListCol G D (residual G R T d) := by
  have dom : R \ T ⊆ R \ D := sdiff_subset_sdiff (Finset.Subset.refl _) (p.piece D m).inside
  have g := hc.restrict dom (fun _ _ _ _ e => e)
  have w : FourOn G (Common.off R T x y) c :=
    g.restrict sdiff_subset (fun _ _ _ _ e => e)
  obtain ⟨b,k,n⟩ := exists_mem_ne (sz.trans (p.options dx c)) (c z)
  have l := p.palette dx dy sz a w
  obtain ⟨d,h,u,v,j⟩ := Grid.choices w p.sep p.miss k (l ▸ k)
  refine ⟨d,h,u.trans v.symm,by rwa [u,j z zm],j,?_⟩
  by_contra bad
  have eq := (p.piece D m).signal_eq p.mx p.my (p.first _ m) (p.second _ m)
    h g j bad (p.mustFail m a hc diff)
  simp [signal,u,v,diff] at eq
  exact (show c x ∉ (∅ : Finset ℕ) by simp) (eq.symm ▸ mem_insert_self ..)

theorem reopen (m : D ∈ F) (sz : 2 ≤ F.card)
    (dx : degIn G R x ≤ 4) (dy : degIn G R y ≤ 4)
    (a : ForcedPair G R x y) (zm : z ∈ Common.off R T x y) (pin : ForcedPair G R x z)
    (others : ∀ A ∈ F, D ≠ A → ∃ i ∈ A, G.Adj i x ∧ G.Adj i y) :
    ForcedPair G (R \ D) x y := by
  have dom : R \ T ⊆ R \ D := sdiff_subset_sdiff (Finset.Subset.refl _) (p.piece D m).inside
  refine ⟨dom p.mx,dom p.my,p.sep,fun c hc => ?_⟩
  by_contra diff
  obtain ⟨d,b,e,l,_,g⟩ := p.diagonal m sz dx dy a hc diff zm
  have all (A) (n : A ∈ F) : ListCol G A (residual G R T d) := by
    by_cases eq : D = A
    · exact eq ▸ g
    obtain ⟨i,t,r,s⟩ := others A n eq
    by_contra bad
    exact p.sep ((p.piece A n).inj bad t (mem_anchors.mpr ⟨p.mx,r⟩)
      (mem_anchors.mpr ⟨p.my,s⟩) e)
  obtain ⟨f,v,j⟩ := p.putBack b all
  exact l ((j _ p.mx).symm.trans ((pin.2.2.2 f v).trans (j _ (mem_sdiff.mp zm).1)))

theorem noShared (h : Least G S) (sub : R ⊂ S) (hx : HighAt G S x) (hy : HighAt G S y)
    (dx : degIn G R x ≤ 4) (dy : degIn G R y ≤ 4)
    (a : ForcedPair G R x y) (zm : z ∈ Common.off R T x y) (pin : ForcedPair G R x z)
    (two : F = {D,U}) (ne : D ≠ U)
    (shared : ∃ i ∈ U, G.Adj i x ∧ G.Adj i y) : False := by
  have m : D ∈ F := two.symm ▸ mem_insert_self ..
  have sz : 2 ≤ F.card := by rw [two,card_pair ne]
  have agree := p.reopen m sz dx dy a zm pin (by
    intro A n k
    rw [two,mem_insert,mem_singleton] at n
    exact (n.resolve_left k.symm).symm ▸ shared)
  exact h.non (forced_ore h.crit h.frame h.ih
    (Finset.ssubset_of_subset_of_ssubset sdiff_subset sub) hx hy (p.degreeDrop m dx)
    ((degIn_mono sdiff_subset y).trans dy) agree)

end Bundle
end BK9.V3.Agreement
