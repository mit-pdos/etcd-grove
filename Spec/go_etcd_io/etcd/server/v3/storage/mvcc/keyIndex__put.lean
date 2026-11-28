/-
`keyIndex.put` (`key_index.go`). Lean-first (no Rocq counterpart); see `Model.lean`, `Defs.lean`.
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

/-- `ki.put(lg, main, sub, leaseID)` (a zap logger, `zapLoggerOk lg`): with a revision above `modified`, the revision
is appended to the last generation (`kiPut`; a first generation is made if there is none),
possibly reallocating the generations slice; else `lg.Panic` panics with its message, the key
index unchanged (the check precedes every write). -/
abbrev mvcc.keyIndex.put.spec : Prop :=
  ∀ (LP : Revision → w64 → Prop) (p : Loc) (gs : GoSlice) (ki : mvcc.KeyIndex) (lg : Loc) (main sub leaseID : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
      zapLoggerOk lg ∗ mvcc.ownKi LP p gs ki (DFrac.own 1) ∗
      ⌜LP { Main' := main, Sub' := sub } leaseID⌝ }}
    (App (App (App (App (Val (p @!! go.GoType.PointerType keyIndex.ty @!! go!"put")) (Val #lg))
      (Val #main)) (Val #sub)) (Val #leaseID))
  {{ (r : val), RET r;
      if mvcc.Rev.lt ki.modified ⟨main, sub⟩ then
        ⌜r = #()⌝ ∗ ∃ gs' : GoSlice, mvcc.ownKi LP p gs' (mvcc.kiPut ki ⟨main, sub⟩) (DFrac.own 1)
      else
        ⌜r = PanicV #(interface.mkOk go.string #(go!"'put' with an unexpected smaller revision"))⌝ ∗
          mvcc.ownKi LP p gs ki (DFrac.own 1) }}

end spec

end EtcdGrove
end Perennial
