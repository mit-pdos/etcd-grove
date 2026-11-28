/-
`keyIndex.get` (`key_index.go`). Lean-first (no Rocq counterpart); see `Model.lean`, `Defs.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Defs
public import Spec.go_uber_org.zap.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.storage.mvcc

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- `ki.get(lg, atRev)` (a zap logger, `zapLoggerOk lg`): if the key index is empty (`isEmpty`), `lg.Panic`
panics with its message; else the key's revision, create revision and version at `atRev`, or
`ErrRevisionNotFound` (`kiGet`, `kiGetValL`), with the revision's lease (since etcd-io/etcd#22550;
the model leaves leases out: one `LP` allows for the revision) or `lease.NoLease`. A read, at any fraction. -/
abbrev mvcc.keyIndex.get.spec : Prop :=
  ∀ (LP : Revision → w64 → Prop) (p : Loc) (gs : GoSlice) (ki : mvcc.KeyIndex) (k : GoString) (dq : DFrac) (lg : Loc)
    (atRev : w64) (e : GoInterfaceOk),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
      zapLoggerOk lg ∗ mvcc.kiKey p k ∗ mvcc.ownKi LP p gs ki dq ∗
      globalAddr ErrRevisionNotFound ↦□ GoInterface.ok e }}
    (App (App (Val (p @!! go.GoType.PointerType keyIndex.ty @!! go!"get")) (Val #lg)) (Val #atRev))
  {{ (r : val), RET r;
      if mvcc.kiIsEmpty ki then
        ⌜r = PanicV #(interface.mkOk go.string #(go!"'get' got an unexpected empty keyIndex"))⌝ ∗ mvcc.ownKi LP p gs ki dq
      else ⌜∃ cs ld, r = mvcc.kiGetValL ki atRev (GoInterface.ok e) cs ld ∧
          ∀ x, mvcc.kiGet ki atRev = some x → LP (mvcc.revVal x.1) ld⌝ ∗ mvcc.ownKi LP p gs ki dq }}

end spec

end EtcdGrove
end Perennial
