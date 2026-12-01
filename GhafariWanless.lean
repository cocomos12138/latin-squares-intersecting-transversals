import SmallOrders
import FamilySquareLatin
import IntersectionFamily
import OrderCoverage
import WFamily17
import WFamily19
import WFamily20
import WFamily21
import WFamily22
import WFamily23
import WFamily24
import WFamily26

namespace GhafariWanless
open LatinCert LatinExtension

private theorem family_noPinned (b u : Nat) (h : Family.Supported b) :
    NoPinned (Family.square b u) := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Tracks.noPinned17 u
  · exact Tracks.noPinned19 u
  · exact Tracks.noPinned20 u
  · exact Tracks.noPinned21 u
  · exact Tracks.noPinned22 u
  · exact Tracks.noPinned23 u
  · exact Tracks.noPinned24 u
  · exact Tracks.noPinned26 u

/-- Ghafari–Wanless Conjecture 3. Transversals are arbitrary choices of one
    column per row forming permutations of both columns and symbols. -/
theorem conjecture3 (n : Nat) (hn : 28 ≤ n) (heven : n % 2 = 0) :
    ∃ s : Square n, IsLatin s ∧ PairwiseIntersect s ∧ NoPinned s := by
  by_cases small : n ≤ 100
  · exact Small.evenThrough100 n hn small heven
  · obtain ⟨b, u, hb, rfl⟩ := Family.coversLarge n (by omega) heven
    exact ⟨Family.square b u, Family.isLatin b u hb, Family.pairwise b u hb,
      family_noPinned b u hb⟩

#print axioms conjecture3
end GhafariWanless
