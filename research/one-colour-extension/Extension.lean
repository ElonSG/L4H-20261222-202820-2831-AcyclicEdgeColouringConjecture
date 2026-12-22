import Target
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.SuccPred

namespace AcyclicResearch

variable {α : Type} {k : ℕ}

def recolour (f : α → Fin k) (m : α → Bool) (e : α) : Fin (k+1) :=
  if m e = true then Fin.last k else (f e).castSucc

def residualColours (f : α → Fin k) (m : α → Bool) (es : List α) : Finset (Fin k) :=
  ((es.filter fun e => !m e).map f).toFinset

def Hits (m : α → Bool) (es : List α) : Prop :=
  ∃ e ∈ es, m e = true

theorem colour_set_hit (f : α → Fin k) (m : α → Bool) (es : List α)
    (h : Hits m es) :
    (es.map (recolour f m)).toFinset =
      insert (Fin.last k) ((residualColours f m es).image Fin.castSucc) := by
  ext c
  constructor
  · intro hc
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
    by_cases hm : m a = true
    · simp [recolour, hm]
    · rw [recolour, ite_eq_right hm]
      apply Finset.mem_insert_of_mem
      apply Finset.mem_image.mpr
      refine ⟨f a, ?_, rfl⟩
      apply List.mem_toFinset.mpr
      apply List.mem_map.mpr
      exact ⟨a, by simp [ha, hm], rfl⟩
  · intro hc
    apply List.mem_toFinset.mpr
    rcases Finset.mem_insert.mp hc with hlast | hc
    · obtain ⟨e, he, hm⟩ := h
      exact List.mem_map.mpr ⟨e, he, by simp [recolour, hm, hlast]⟩
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
      have hd' := List.mem_toFinset.mp hd
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hd'
      have hah := List.mem_filter.mp ha
      have hm : m a ≠ true := by
        intro hh
        simp [hh] at hah
      exact List.mem_map.mpr ⟨a, hah.1, by simp [recolour, hm]⟩

theorem colour_set_nohit (f : α → Fin k) (m : α → Bool) (es : List α)
    (h : ¬ Hits m es) :
    (es.map (recolour f m)).toFinset = ((es.map f).toFinset.image Fin.castSucc) := by
  ext c
  constructor
  · intro hc
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
    have hm : m a ≠ true := fun hh => h ⟨a, ha, hh⟩
    rw [recolour, ite_eq_right hm]
    exact Finset.mem_image.mpr ⟨f a, List.mem_toFinset.mpr (List.mem_map.mpr ⟨a, ha, rfl⟩), rfl⟩
  · intro hc
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
    have hm : m a ≠ true := fun hh => h ⟨a, ha, hh⟩
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨a, ha, by simp [recolour, hm]⟩)

theorem colour_card_hit (f : α → Fin k) (m : α → Bool) (es : List α)
    (h : Hits m es) :
    (es.map (recolour f m)).toFinset.card = (residualColours f m es).card + 1 := by
  rw [colour_set_hit f m es h, Finset.card_insert_of_notMem, Finset.card_image_of_injective]
  · exact Fin.castSucc_injective _
  · intro hmem
    obtain ⟨d, _, heq⟩ := Finset.mem_image.mp hmem
    exact (Fin.castSucc_ne_last d) heq

theorem colour_card_nohit (f : α → Fin k) (m : α → Bool) (es : List α)
    (h : ¬ Hits m es) :
    (es.map (recolour f m)).toFinset.card = (es.map f).toFinset.card := by
  rw [colour_set_nohit f m es h, Finset.card_image_of_injective _ (Fin.castSucc_injective _)]

variable {V : Type}

def Proper (G : SimpleGraph V) (f : Sym2 V → Fin k) : Prop :=
  ∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w → f s(u, v) ≠ f s(u, w)

def Matching (G : SimpleGraph V) (m : Sym2 V → Bool) : Prop :=
  ∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w →
    m s(u, v) = true → m s(u, w) ≠ true

theorem proper_extension_iff (G : SimpleGraph V) (f : Sym2 V → Fin k)
    (m : Sym2 V → Bool) (hf : Proper G f) :
    Proper G (recolour f m) ↔ Matching G m := by
  constructor
  · intro h u v w huv huw hn h1 h2
    exact h u v w huv huw hn (by simp [recolour, h1, h2])
  · intro h u v w huv huw hn
    by_cases h1 : m s(u, v) = true <;> by_cases h2 : m s(u, w) = true
    · exact False.elim (h u v w huv huw hn h1 h2)
    · simp only [recolour, ite_eq_left h1, ite_eq_right h2]
      exact (Fin.castSucc_ne_last _).symm
    · simp only [recolour, ite_eq_right h1, ite_eq_left h2]
      exact Fin.castSucc_ne_last _
    · simp only [recolour, ite_eq_right h1, ite_eq_right h2]
      exact fun eq => hf u v w huv huw hn (Fin.castSucc_injective _ eq)

theorem extension_iff (G : SimpleGraph V) (f : Sym2 V → Fin k)
    (m : Sym2 V → Bool) (hf : Proper G f) :
    acyclicEdgeColouring G (recolour f m) ↔
      Matching G m ∧ ∀ (v : V) (p : G.Walk v v), p.IsCycle →
        (Hits m p.edges → 2 ≤ (residualColours f m p.edges).card) ∧
        (¬ Hits m p.edges → 3 ≤ (p.edges.map f).toFinset.card) := by
  change (Proper G (recolour f m) ∧ _) ↔ _
  rw [proper_extension_iff G f m hf]
  constructor
  · rintro ⟨hm, hh⟩
    refine ⟨hm, ?_⟩
    intro v p hp
    have h := hh v p hp
    exact ⟨fun hit => by rw [colour_card_hit f m p.edges hit] at h; omega,
      fun nh => by rwa [colour_card_nohit f m p.edges nh] at h⟩
  · rintro ⟨hm, hh⟩
    refine ⟨hm, ?_⟩
    intro v p hp
    have h := hh v p hp
    by_cases hit : Hits m p.edges
    · rw [colour_card_hit f m p.edges hit]
      have := h.1 hit
      omega
    · rw [colour_card_nohit f m p.edges hit]
      exact h.2 hit

end AcyclicResearch

#print axioms AcyclicResearch.extension_iff
