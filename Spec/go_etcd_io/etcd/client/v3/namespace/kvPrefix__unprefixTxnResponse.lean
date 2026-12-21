/-
`(*kvPrefix).unprefixTxnResponse(resp)` (`client/v3/namespace/kv.go`, #100). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.namespace.Base
public import Proof.go_etcd_io.etcd.client.v3.namespace.Unpfx

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 client

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.client.v3.«namespace».Assumptions]

/-- `kv.unprefixTxnResponse(resp)` drops the prefix `q`'s length from every key of the transaction response's
`Responses`, nested transactions' included, whose `Key` fields it owns (`opRespsMsgK`), each key at least that
long (`OpRespM.keysGeL`). -/
abbrev kvPrefix.unprefixTxnResponse.spec : Prop :=
  ∀ (kv resp : Loc) (q : GoString) (sl : GoSlice) (ps : List Loc) (rs : List OpRespM),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.«namespace» ∗
      structFieldRef go_etcd_io.etcd.client.v3.«namespace».kvPrefix go!"pfx" kv ↦□ q ∗
      structFieldRef etcdserverpb.TxnResponse go!"Responses" resp ↦□ sl ∗ sl ↦*□ ps ∗ opRespsMsgK ps rs ∗
      ⌜OpRespM.keysGeL q.length rs⌝ }}
    (App (Val (kv @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.«namespace».kvPrefix.ty @!!
      go!"unprefixTxnResponse")) (Val #resp))
  {{ RET #(); opRespsMsgK ps (OpRespM.unpfxL q.length rs) }}

end spec

end EtcdGrove
end Perennial
