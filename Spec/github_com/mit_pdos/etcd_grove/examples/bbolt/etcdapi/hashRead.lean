/- Lean-first (no Rocq counterpart).

`hashRead(tx)`: the whole database of the transaction `tx` (at the view `T`), as etcd's `backend.Hash`
reads it (W3b): the root's cursor (`Tx.Cursor.spec`, B3: the bucket names in bytewise order) visits
the names, each bucket read by `forEach`. A fresh `[]Bkt` of `dumpA T.cur` (every bucket in name order,
each with its entries in key order). Over any share `q` of a read-only transaction, the whole of a
writable one (`Tx.Bucket.spec`'s premise). The panic "a name at the root is not a bucket's" is
unreachable: every name the cursor gives is a bucket of `T.cur`, which `Tx.Bucket` finds.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.SrvDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Net
open bbolt (Data BktData BoltEnt bktEnts)

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable [package_sem' : net.Assumptions]
variable [eg : EtcdapiGS] [π : NetProtoGS] [σ : NetSlotGS]

/-- See the file header. -/
abbrev hashRead.spec : Prop :=
  ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] (tx : Loc) (γ : bbolt.BoltName) (q : Qp)
    (T : bbolt.TxView),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi ∗
      bbolt.boltTx tx γ q T ∗ ⌜T.rw = true → q = 1⌝ }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.hashRead)) (Val #tx))
  {{ (sl : GoSlice), RET #sl; bbolt.boltTx tx γ q T ∗ dumpOwn (DFrac.own 1) sl (dumpA T.cur) }}

end spec

end bbolt_etcdapi
end EtcdGrove
end Perennial
