import Mathlib

open SimpleGraph
open scoped Sym2

def deleteVertices {n : ℕ} (G : SimpleGraph (Fin n)) (removed : Finset (Fin n)) :
    SimpleGraph {v : Fin n // v ∉ removed} :=
  G.induce {v | v ∉ removed}

noncomputable def doubledWiener {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  ∑ v : V, ∑ w : V, G.dist v w

def wishpool_target_prop : Prop :=
  ∀ k : ℕ, 0 < k →
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (S : Finset (Fin n)),
      G.Connected ∧ S.card = k ∧ (deleteVertices G S).IsTree ∧
      ∀ erased : Finset (Fin n), erased ⊆ S →
        (deleteVertices G erased).Connected ∧ doubledWiener (deleteVertices G erased) = doubledWiener G
