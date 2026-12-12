import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Chain

/-! A digraph is given by the finite set of outneighbors at each vertex.
    A leg is stored without the common root. -/
namespace GiantSpider

variable {V : Type}

/-- No vertex sends an arc to itself. -/
def Loopless (G : V → Finset V) : Prop := ∀ u, u ∉ G u

/-- Asymmetry excludes both loops and pairs of opposite arcs. -/
def Oriented (G : V → Finset V) : Prop := ∀ u v, v ∈ G u → u ∉ G v

/-- A simple directed sequence. The empty sequence is allowed for the stack. -/
def Path (G : V → Finset V) (P : List V) : Prop :=
  P.Nodup ∧ P.IsChain (fun x y => y ∈ G x)

/-- Outneighbors of the last vertex, or none if the list is empty. -/
def out (G : V → Finset V) (P : List V) : Finset V :=
  match P.getLast? with
  | some x => G x
  | none => ∅

/-- Appending the root gives a simple directed path of exactly k edges. -/
def Leg (G : V → Finset V) (k : ℕ) (r : V) (P : List V) : Prop :=
  P.length = k ∧ (P ++ [r]).Nodup ∧ (P ++ [r]).IsChain (fun x y => y ∈ G x)

variable [DecidableEq V]

/-- The nonroot vertex sets of the legs must be pairwise disjoint. -/
def Spider (G : V → Finset V) (k l : ℕ) : Prop :=
  ∃ r : V, ∃ S : Finset (List V), S.card = l ∧ (∀ p ∈ S, Leg G k r p) ∧
    (S : Set (List V)).Pairwise (fun p q => Disjoint p.toFinset q.toFinset)

/-- All vertices seen by the search, including those already removed. -/
def seen (S : Finset (List V)) (R : List V) : Finset V :=
  R.toFinset ∪ S.biUnion List.toFinset

end GiantSpider
