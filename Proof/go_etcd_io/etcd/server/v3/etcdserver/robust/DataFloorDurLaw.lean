/- Lean-first (no Rocq counterpart).

**The store's floor raised at a durable commit** (#92 P15 (b), E 7616738695; d4-hSC, 2026-12-11): the statement of the
data store's law `dataFloorDur.law`, shared by its proof in the store (d4-hsc-revlive) and its consumer on the server
side (`rmOpt_of_floor`, `SnapRmFloor.lean`: a lent start's removal facts' supply `SrvLent.rmOpt`). Go: `snapshot`'s
`Commit` (server.go:2144) makes the KV durable at a consistent index at least the applied index `ai`, `SaveSnap` then
`Release` (:2165) removes the snapshot files below `ai`; the store's index floor, removal counter and take ceiling are
raised to `ai` at that commit. The take ticket is code's free half (Option U: no revival mark is ever minted, so the
mark disjunct of p15-b-draft.md's text is dead and dropped). Defs tier.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataRep
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalStore

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Robust

open Iris Iris.BI Fs backend

section law
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- (#92 P15 (b)) **The store's floor raised at a durable commit**: a commit of `D` with `cl.Out D` (bSynced) at
index ≥ `ai` raises the store's index floor, removal counter and ticket ceiling to `ai`, at the body's `run true` or
`live j true m`. -/
abbrev dataFloorDur.law (cl : DataCl GF) : Prop :=
  (∀ Dl Dc D, cl.KBc Dl Dc ∗ cl.Out D ⊢ ⌜cl.idx D ≤ cl.idx Dl ∧ cl.idx D ≤ cl.idx Dc⌝) →   -- KBout at the client
  ∀ (c : DataN) (g : DataG) (γt : GName) (ph : DataPh) (J i0 : Ino) (D : backend.Data) (ai : w64) (x0 : Nat),
    (ph = .run true ∨ ∃ j m, ph = .live j true m) → uint.nat ai ≤ cl.idx D →
    ⊢ isDataStore c cl g γt -∗ dataView g (ph, J, i0) -∗ walBornG g.γbn -∗ □ cl.Out D -∗
      dataTakeFree g x0 -∗
      |NC={⊤}=> dataView g (ph, J, i0) ∗ dataTakeFree g (max x0 (uint.nat ai)) ∗
        dbIdxLb c.γix ai ∗ □ (∀ j : w64, ⌜uint.nat j < uint.nat ai⌝ -∗ dataRmG c g j)

end law

end Robust
end EtcdGrove
end Perennial
