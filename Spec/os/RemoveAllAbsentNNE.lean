/- Lean-first (no Rocq counterpart).

`os.RemoveAll(d/b)` of an absent `b` held in any claim `N ∋ b` at any fraction, with no error (2026-12-11,
`WAL.renameWAL.specNE`'s; `notes/specs-only/ledger.md`, the `wal.Create.specNE` entry): `os.RemoveAll.specAbsentN`
(`Spec/go_etcd_io/etcd/server/v3/storage/wal/CreateCallees.lean`) where the file system does not fail (`FsNoErr`) and the
paths fit: `nil`, nothing changed.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.wal.CreateCallees

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open Fs

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev os.RemoveAll.specAbsentNNE [os.Assumptions] : Prop :=
  ∀ (d b : GoString) (j : Ino) (R : Roots) (qd : Qp) (N : NameSet) (dqn : DFrac) (h : NamesH)
    (qc : Qp),
  NameOk b → N.Mem b → h.cur !! b = none → FsNoErr → PathFits d → PathFits (child d b) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R d (DFrac.own qd) j ∗
      osNames j N dqn h ∗ osCallPerm (callKey R d) qc }}
    (App (Val (@! os.RemoveAll)) (Val #(child d b)))
  {{ RET #interface.nil; osPathS R d (DFrac.own qd) j ∗ osNames j N dqn h ∗ osCallPerm (callKey R d) qc }}

end spec

end EtcdGrove
end Perennial
