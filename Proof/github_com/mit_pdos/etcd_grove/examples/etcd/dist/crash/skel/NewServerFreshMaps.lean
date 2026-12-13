/- Lean-first (no Rocq counterpart).

**The created, unsaved WAL through the skeleton's maps** (G2, d4 hSC M1, 2026-12-11): `walOf` of `Create`'s state
`made md [] 0` (`wal.go:181`: the index-0 snapshot record, no `Save`) is born and K1's WAL slice `WOk` at every committed
bound and record set (an empty history: the sync mark `0 ≤ 0`, no read-back state). `αwMadeNil.law`
(`Specs/FacadeRun.lean`) at the skeleton's realization (`skelK`'s `αw = walOf`). Defs tier. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Maps

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Perennial.EtcdGrove.Robust

/-- **`Create`'s unsaved WAL through `walOf`** (see the file header). -/
theorem walOf_madeNil [GooseExts] (md : WalMeta) (C : List skelP.Ent) (A : List Nat) :
    walOf (.made md [] 0) ≠ .none ∧ Skel.Model.WOk C (walOf (.made md [] 0)) A := by
  refine ⟨by simp [walOf], ?_, ?_⟩
  · intro md' H m h
    simp only [walOf_made, List.map_nil] at h
    cases h
    exact Nat.le_refl _
  · intro σ hσ
    simp [walOf, Skel.Model.hist] at hσ

end Skel
end etcd_dist
end EtcdGrove
end Perennial
