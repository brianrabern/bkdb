import Chase
import BK9.GallaiForest

/-! Local repair by one simple path, with any degree-sized lists.
Use the degree-list theorem already formalized in the first BK proof. -/

namespace Chase
open SimpleGraph Finset BK9
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {D S : Finset V}
  {L : V → Finset ℕ} {f : V → ℕ} {x : V}

/-- Delete the colors of the frozen neighbors. -/
def leftover (G : SimpleGraph V) [DecidableRel G.Adj] (D S : Finset V)
    (L : V → Finset ℕ) (f : V → ℕ) (a : V) :=
  L a \ (anchors G (D \ S) a).image f

omit [Fintype V] in
theorem enough (sub : S ⊆ D) (cap : ∀ a ∈ D, degIn G D a ≤ (L a).card) :
    ∀ a ∈ S, degIn G S a ≤ (leftover G D S L f a).card := by
  intro a ma
  have incl : anchors G S a ⊆ anchors G D a :=
    fun v mv => mem_filter.mpr ⟨sub (mem_filter.mp mv).1,(mem_filter.mp mv).2⟩
  have eq : anchors G D a \ anchors G S a = anchors G (D \ S) a := by
    ext v
    simp only [anchors,mem_sdiff,mem_filter]
    tauto
  have cnt := card_sdiff_add_card_eq_card incl
  rw [eq] at cnt
  have h := cap _ (sub ma)
  have small : ((anchors G (D \ S) a).image f).card ≤ (anchors G (D \ S) a).card :=
    card_image_le
  have m : (L a).card ≤ (leftover G D S L f a).card +
      ((anchors G (D \ S) a).image f).card := card_le_card_sdiff_add_card
  unfold degIn at *
  omega

omit [Fintype V] in
theorem patch (out : ∀ a ∈ D \ S, f a ∈ L a)
    (ok : ∀ a ∈ D \ S, ∀ b ∈ D \ S, G.Adj a b → f a ≠ f b)
    (solve : ListCol G S (leftover G D S L f)) :
    ∃ g : V → ℕ, (∀ a ∈ D, g a ∈ L a) ∧ (∀ a ∈ D, ∀ b ∈ D, G.Adj a b → g a ≠ g b) ∧
      ∀ a ∉ S, f a = g a := by
  obtain ⟨c,hc,good⟩ := solve
  have cross (a) (ma : a ∈ S) (b) (mb : b ∈ D \ S) (e : G.Adj a b) : c a ≠ f b :=
    fun eq => (mem_sdiff.mp (hc a ma)).2
      (mem_image.mpr ⟨b,mem_filter.mpr ⟨mb,e⟩,eq.symm⟩)
  refine ⟨fun i => if i ∈ S then c i else f i,?_,?_,fun i m => (ite_eq_right m).symm⟩
  · intro a ma
    dsimp only; split
    · exact (mem_sdiff.mp (hc a ‹_›)).1
    · exact out a (mem_sdiff.mpr ⟨ma,‹_›⟩)
  intro a ma b mb e
  dsimp only; split <;> split
  · exact good a ‹_› b ‹_› e
  · exact cross a ‹_› b (mem_sdiff.mpr ⟨mb,‹_›⟩) e
  · exact (cross b ‹_› a (mem_sdiff.mpr ⟨ma,‹_›⟩) e.symm).symm
  · exact ok a (mem_sdiff.mpr ⟨ma,‹_›⟩) b (mem_sdiff.mpr ⟨mb,‹_›⟩) e

omit [Fintype V] in
theorem colorable (conn : ConnOn G D) (rich : ¬ GallaiOn G D)
    (cap : ∀ a ∈ D, degIn G D a ≤ (L a).card) : ListCol G D L := by
  unfold GallaiOn at rich
  push Not at rich
  obtain ⟨S,sub,two,nc,no⟩ := rich
  have ne : S.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    subst S; exact nc (by simp [CliqueOn])
  obtain ⟨c,mem,adj⟩ := GallaiForest.listCol_sdiff conn sub ne cap
  obtain ⟨g,mg,hg,_⟩ := patch mem adj (listCol_of_twoConn two nc no (enough sub cap))
  exact ⟨g,mg,hg⟩

def lists (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (cap : ∀ a, G.degree a ≤ (L a).card) : Board V ℕ where
  G := G
  dec := inferInstance
  palette := L
  ban := fun _ _ b => b
  symm := fun _ eq => eq.symm
  capacity := cap

/-- The blank can be filled using just a simple path in any connected
region containing it that is not a Gallai tree. -/
theorem localPath (cap : ∀ a, G.degree a ≤ (L a).card)
    (ok : (lists G L cap).Hole x f) (mx : x ∈ D)
    (conn : ConnOn G D) (rich : ¬ GallaiOn G D) :
    ∃ T ⊆ D, ∃ g, (lists G L cap).Repair T x f g ∧ (lists G L cap).Path g T x f := by
  have size : ∀ a ∈ (univ : Finset V), degIn G univ a ≤ (L a).card := by
    intro a _
    have eq : anchors G univ a = G.neighborFinset a := by
      ext v; simp [anchors]
    rw [degIn,eq,G.card_neighborFinset_eq_degree]
    exact cap a
  have off (a) (ma : a ∈ univ \ D) : a ≠ x := fun h => (mem_sdiff.mp ma).2 (h ▸ mx)
  have inside : ListCol G D (leftover G univ D L f) :=
    colorable conn rich (enough (subset_univ _) size)
  obtain ⟨g,mg,hg,fix⟩ := patch (fun a ma => ok.1 a (off a ma))
    (fun a ma b mb e => (ok.2 (off a ma) (off b mb) e).symm) inside
  exact Board.compress (g := g) ok ⟨mx,⟨fun a => mg a (mem_univ _),
    fun {a b} e => (hg a (mem_univ _) b (mem_univ _) e).symm⟩,fix⟩

#print axioms colorable
#print axioms localPath
end Chase
