import Extension
import Mathlib.Data.Fintype.Prod

namespace AcyclicResearch
namespace K8

abbrev G : SimpleGraph (Fin 8) := ⊤

def colourPair (u v : Fin 8) : Fin 8 :=
  if (u = 0 ∧ v = 1) ∨ (v = 0 ∧ u = 1) then 0 else u ^^^ v

theorem colourPair_symm : ∀ u v : Fin 8, colourPair u v = colourPair v u := by decide

def baseColour : Sym2 (Fin 8) → Fin 8 :=
  Sym2.lift ⟨colourPair, colourPair_symm⟩

theorem baseColour_mk (u v : Fin 8) : baseColour s(u,v) = colourPair u v := rfl

theorem pair_proper : ∀ u v w : Fin 8, u ≠ v → u ≠ w → v ≠ w →
    colourPair u v ≠ colourPair u w := by decide

theorem proper_base : Proper G baseColour := by
  intro u v w huv huw hn
  rw [baseColour_mk,baseColour_mk]
  exact pair_proper u v w (SimpleGraph.top_adj .. |>.mp huv)
    (SimpleGraph.top_adj .. |>.mp huw) hn

theorem uses_every_colour : ∀ c : Fin 8, ∃ u v : Fin 8, u ≠ v ∧ colourPair u v = c := by decide


theorem degree_is_seven : G.maxDegree = 7 := by
  simp [G, SimpleGraph.maxDegree_top]

theorem uses_every_base_colour (c : Fin 8) :
    ∃ u v : Fin 8, G.Adj u v ∧ baseColour s(u,v) = c := by
  obtain ⟨u,v,huv,hc⟩ := uses_every_colour c
  exact ⟨u,v,(SimpleGraph.top_adj ..).mpr huv, (baseColour_mk u v).trans hc⟩

def selectedPairs (m : Sym2 (Fin 8) → Bool) : Finset (Fin 8 × Fin 8) :=
  Finset.univ.filter fun e => e.1 < e.2 ∧ m s(e.1,e.2) = true

theorem selected_mem (m : Sym2 (Fin 8) → Bool) (e : Fin 8 × Fin 8) :
    e ∈ selectedPairs m ↔ e.1 < e.2 ∧ m s(e.1,e.2) = true := by simp [selectedPairs]

theorem other_unique (m : Sym2 (Fin 8) → Bool) (hm : Matching G m)
    {u v w : Fin 8} (h1 : u ≠ v) (h2 : u ≠ w)
    (hv : m s(u,v) = true) (hw : m s(u,w) = true) : v = w := by
  by_contra hn
  exact hm u v w (SimpleGraph.top_adj .. |>.mpr h1)
    (SimpleGraph.top_adj .. |>.mpr h2) hn hv hw

def endpoint (m : Sym2 (Fin 8) → Bool) (e : (selectedPairs m) × Bool) : Fin 8 :=
  if e.2 = true then e.1.val.1 else e.1.val.2

theorem endpoint_injective (m : Sym2 (Fin 8) → Bool) (hm : Matching G m) :
    Function.Injective (endpoint m) := by
  rintro ⟨⟨⟨x,y⟩,hx⟩,b⟩ ⟨⟨⟨z,w⟩,hz⟩,c⟩ he
  obtain ⟨hxy,hx⟩ := (selected_mem m (x,y)).mp hx
  obtain ⟨hzw,hz⟩ := (selected_mem m (z,w)).mp hz
  change x < y at hxy
  change z < w at hzw
  change m s(x,y) = true at hx
  change m s(z,w) = true at hz
  have hy : m s(y,x) = true := by rwa [Sym2.eq_swap]
  have hw : m s(w,z) = true := by rwa [Sym2.eq_swap]
  cases b <;> cases c
  · change y = w at he
    subst w
    have := other_unique m hm hxy.ne' hzw.ne' hy hw
    subst z
    rfl
  · change y = z at he
    subst z
    have := other_unique m hm hxy.ne' hzw.ne hy hz
    subst w
    exact (not_lt_of_ge hxy.le hzw).elim
  · change x = w at he
    subst w
    have := other_unique m hm hxy.ne hzw.ne' hx hw
    subst z
    exact (not_lt_of_ge hzw.le hxy).elim
  · change x = z at he
    subst z
    have := other_unique m hm hxy.ne hzw.ne hx hz
    subst w
    rfl

theorem selected_bound (m : Sym2 (Fin 8) → Bool) (hm : Matching G m) :
    (selectedPairs m).card ≤ 4 := by
  have h := Fintype.card_le_of_injective (endpoint m) (endpoint_injective m hm)
  simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, Fintype.card_fin] at h
  omega

def hitColours (m : Sym2 (Fin 8) → Bool) : Finset (Fin 8) :=
  (selectedPairs m).image fun e => colourPair e.1 e.2

def intact : Finset (Fin 8) := {2,3,4,5,6,7}

theorem two_untouched (m : Sym2 (Fin 8) → Bool) (hm : Matching G m) :
    ∃ a b, a ∈ intact \ hitColours m ∧ b ∈ intact \ hitColours m ∧ a ≠ b := by
  have hcard : intact.card = 6 := by decide
  have hh : (hitColours m).card ≤ 4 := (Finset.card_image_le).trans (selected_bound m hm)
  have hi : (intact ∩ hitColours m).card ≤ (hitColours m).card :=
    Finset.card_le_card Finset.inter_subset_right
  have h := Finset.card_sdiff_add_card_inter intact (hitColours m)
  apply Finset.one_lt_card_iff.mp
  omega

theorem untouched_edge (m : Sym2 (Fin 8) → Bool) (e : Sym2 (Fin 8))
    (he : e ∈ G.edgeSet) (hc : baseColour e ∈ intact \ hitColours m) :
    m e ≠ true := by
  induction e using Sym2.inductionOn
  rename_i u v
  intro hm
  have hne : u ≠ v := (SimpleGraph.top_adj ..).mp ((SimpleGraph.mem_edgeSet (G := G)).mp he)
  have hnot := (Finset.mem_sdiff.mp hc).2
  rw [baseColour_mk] at hnot
  apply hnot
  rcases lt_or_gt_of_ne hne with hl | hg
  · exact Finset.mem_image.mpr ⟨(u,v), (selected_mem m (u,v)).mpr ⟨hl,hm⟩, rfl⟩
  · refine Finset.mem_image.mpr ⟨(v,u), (selected_mem m (v,u)).mpr ⟨hg,?_⟩,?_⟩
    · rwa [← Sym2.eq_swap]
    · exact colourPair_symm v u

theorem quad_facts : ∀ a b : Fin 8, a ∈ intact → b ∈ intact → a ≠ b →
    (0 : Fin 8) ≠ a ∧ a ≠ a ^^^ b ∧ a ^^^ b ≠ b ∧ b ≠ 0 := by decide

def quadWalk (a b : Fin 8) (ha : a ∈ intact) (hb : b ∈ intact) (hab : a ≠ b) :
    G.Walk (0 : Fin 8) 0 :=
  let h := quad_facts a b ha hb hab
  .cons ((SimpleGraph.top_adj ..).mpr h.1)
    (.cons ((SimpleGraph.top_adj ..).mpr h.2.1)
      (.cons ((SimpleGraph.top_adj ..).mpr h.2.2.1)
        (.cons ((SimpleGraph.top_adj ..).mpr h.2.2.2) .nil)))

theorem quad_simple : ∀ a b : Fin 8, ∀ (ha : a ∈ intact) (hb : b ∈ intact) (hab : a ≠ b),
    (quadWalk a b ha hb hab).edges.Nodup ∧ (quadWalk a b ha hb hab).support.tail.Nodup := by decide

theorem quad_cycle (a b : Fin 8) (ha : a ∈ intact) (hb : b ∈ intact) (hab : a ≠ b) :
    (quadWalk a b ha hb hab).IsCycle := by
  rw [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]
  obtain ⟨he, hs⟩ := quad_simple a b ha hb hab
  exact ⟨he, by simp [quadWalk], hs⟩

theorem quad_colours : ∀ a b : Fin 8, ∀ (ha : a ∈ intact) (hb : b ∈ intact) (hab : a ≠ b),
    (quadWalk a b ha hb hab).edges.map baseColour = [a,b,a,b] := by decide

theorem no_one_colour_extension (m : Sym2 (Fin 8) → Bool) :
    ¬ acyclicEdgeColouring G (recolour baseColour m) := by
  intro hac
  obtain ⟨hm,hc⟩ := (extension_iff G baseColour m proper_base).mp hac
  obtain ⟨a,b,ha,hb,hab⟩ := two_untouched m hm
  let p := quadWalk a b (Finset.mem_sdiff.mp ha).1 (Finset.mem_sdiff.mp hb).1 hab
  have hp : p.IsCycle := quad_cycle ..
  have hcols : p.edges.map baseColour = [a,b,a,b] := quad_colours ..
  have hhit : ¬ Hits m p.edges := by
    rintro ⟨e, he, hm⟩
    have hcol : baseColour e ∈ p.edges.map baseColour := List.mem_map.mpr ⟨e,he,rfl⟩
    rw [hcols] at hcol
    have hab' : baseColour e = a ∨ baseColour e = b := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcol
      tauto
    have hh : baseColour e ∈ intact \ hitColours m := hab'.elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ hb)
    exact untouched_edge m e (p.edges_subset_edgeSet he) hh hm
  have h := (hc 0 p hp).2 hhit
  rw [hcols] at h
  simp [hab] at h

end K8
end AcyclicResearch

#print axioms AcyclicResearch.K8.proper_base
#print axioms AcyclicResearch.K8.degree_is_seven
#print axioms AcyclicResearch.K8.uses_every_base_colour
#print axioms AcyclicResearch.K8.no_one_colour_extension
