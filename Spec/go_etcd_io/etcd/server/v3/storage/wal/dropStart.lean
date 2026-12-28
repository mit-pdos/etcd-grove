/-
`dropStart(alt, altDiscarded, ok, start)` (R3-38, wal.go:1646-1653 at the fork's `fc5c79be4`): the log read
without the start snapshot's dropped record, or `ErrSliceOutOfRange` (wrapped) when an entry was past its end.
Proved in `Proof/go_etcd_io/etcd/server/v3/storage/wal/dropStart.lean`. Lean-first.
-/
module

public import Spec.errors.ErrReadable
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.walpb.PbSnapshot
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.PkgInit

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- **`dropStart(alt, altDiscarded, ok, start)`** (wal.go:1646-1653): with `ok`, `alt` and `altDiscarded`
and a nil error; without, a non-nil error, on which `errors.Is` returns (`errIsTerm`, 2026-12-02: `ReadAll`'s error arm)
and which a program can read (`errReadable`, 2026-12-24). -/
abbrev go_etcd_io.etcd.server.v3.storage.wal.dropStart.spec : Prop :=
  ∀ (sl : GoSlice) (disc ok : Bool) (sp : Loc) (s : w64 × w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ walSnapIdTerm sp s }}
    (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.dropStart)) (Val #sl)) (Val #disc))
      (Val #ok)) (Val #sp))
  {{ (sl' : GoSlice) (disc' : Bool) (err : GoInterface), RET (PairV (PairV #sl' #disc') #err);
      ⌜if ok then sl' = sl ∧ disc' = disc ∧ err = GoInterface.nil else err ≠ GoInterface.nil⌝ ∗
      (⌜err = GoInterface.nil⌝ ∨ (errIsTerm err ∗ errReadable err)) }}

end spec

end EtcdGrove
end Perennial
