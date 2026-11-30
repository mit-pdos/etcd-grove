/-
`appendEntry(ents, discarded, si, e)` (R3-38, wal.go:1633-1644 at the fork's `fc5c79be4`): `readEnt` on the
log `ents` above the start index `si` (`discarded` its flag). Proved in
`Proof/go_etcd_io/etcd/server/v3/storage/wal/appendEntry.lean`. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.wal.WAL__saveEntry

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open Fs WalEnc WalFs

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- **`appendEntry(ents, discarded, si, e)`** (wal.go:1633-1644): the log `es` (held by `ents`, owned with its
capacity) with `e` added as raft's log does (`readEnt (uint.nat si) (es, discarded) e`): `ok`, the new log and
flag, when it is `some`; not `ok`, the log and flag unchanged, when `none` (an entry past the end of a log not
cleared). -/
abbrev go_etcd_io.etcd.server.v3.storage.wal.appendEntry.spec (P : WalPbIn GF) : Prop :=
  ∀ (sl : GoSlice) (esL : List Loc) (es : List EntryM) (disc : Bool) (si : w64) (el : Loc) (e : EntryM),
  {{ sl ↦* esL ∗ ownSliceCap Loc sl (DFrac.own 1) ∗ walEntsIn P esL es ∗ P.entIn el e }}
    (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.appendEntry)) (Val #sl)) (Val #disc))
      (Val #si)) (Val #el))
  {{ (sl' : GoSlice) (disc' ok : Bool), RET (PairV (PairV #sl' #disc') #ok);
      ∃ (esL' : List Loc) (es' : List EntryM), sl' ↦* esL' ∗ ownSliceCap Loc sl' (DFrac.own 1) ∗
        walEntsIn P esL' es' ∗
        ⌜match readEnt (uint.nat si) (es, disc) e with
          | some r => ok = true ∧ es' = r.1 ∧ disc' = r.2
          | none => ok = false ∧ es' = es ∧ disc' = disc⌝ }}

end spec

end EtcdGrove
end Perennial
