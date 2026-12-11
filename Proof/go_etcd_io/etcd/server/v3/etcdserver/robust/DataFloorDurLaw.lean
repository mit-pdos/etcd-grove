/- Lean-first (no Rocq counterpart).

**The store's floor raised at a durable commit** (#92 P15 (b), E 7616738695; d4-hSC, 2026-12-11): the statement of the
data store's law `dataFloorDur.law`, shared by its proof in the store (`DataFloorDur.lean`, d4-hsc-revlive) and its
consumer on the server side (`rmOpt_of_floor`: a lent start's removal facts' supply `SrvLent.rmOpt`). Go: `snapshot`'s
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

/-- (#92 P15 (b), E 7616738695; (C) revised, E 7617223469, γco 7617400540; the credit, E 7618405276) **The store's floor
raised at a durable commit**: a commit of `D` at index ≥ `ai`, synced by the backend `γB` (`bSynced`) at the store's
current open `o` (`dataCurO`: at `run true` code's half of the generation's current open `γco`, at `live j true o` the
view's open; the mode's saved output `dataOutw o cl.Out` at `γB`'s `gout`, the tag at the view's inode), raises the
store's index floor, removal counter and ticket ceiling to `ai`. The later credit reads the open's commit invariant
out of the handle registry at `run true` (the payload's tie to the floor is there). -/
abbrev dataFloorDur.law (cl : DataCl GF) : Prop :=
  (∀ Dl Dc D, cl.KBc Dl Dc ∗ cl.Out D ⊢ ⌜cl.idx D ≤ cl.idx Dl ∧ cl.idx D ≤ cl.idx Dc⌝) →   -- KBout at the client
  ∀ (c : DataN) (g : DataG) (γt : GName) (ph : DataPh) (J i0 : Ino) (o : DataO) (D : backend.Data) (ai : w64)
    (x0 : Nat) (γB : BNames) (gout : GName),
    uint.nat ai ≤ cl.idx D →
    ⊢ £ 1 -∗ isDataStore c cl g γt -∗ dataView g (ph, J, i0) -∗ dataCurO g ph o -∗ walBornG g.γbn -∗
      backend.bSynced γB D -∗ backend.bModeTag γB (some i0) -∗ backend.bModeGout γB gout -∗
      savedPredOwn gout DFrac.discard (dataOutw o cl.Out) -∗ dataTakeFree g x0 -∗
      |NC={⊤}=> dataView g (ph, J, i0) ∗ dataCurO g ph o ∗ dataTakeFree g (max x0 (uint.nat ai)) ∗
        dbIdxLb c.γix ai ∗ □ (∀ j : w64, ⌜uint.nat j < uint.nat ai⌝ -∗ dataRmG c g j)

end law

end Robust
end EtcdGrove
end Perennial
