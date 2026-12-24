/-
`(*kvPrefix).unprefixGetResponse(resp)` (`client/v3/namespace/kv.go`, #100). Lean-first (no Rocq counterpart).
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

/-- `kv.unprefixGetResponse(resp)` drops the prefix `q`'s length from every key of the range response's `Kvs`
(the slice at any fraction), whose `Key` fields it owns (`kvsKeyOwn`), each key at least that long
(`Key[len(kv.pfx):]` does not panic). The rest of the response is untouched, so that it applies to a get's reply
(`of_kvsIsK`) and to a transaction's nested range reply, owned whole (`of_kvsIsO`). -/
abbrev kvPrefix.unprefixGetResponse.spec : Prop :=
  ∀ (kv resp : Loc) (q : GoString) (sl : GoSlice) (ps : List Loc) (keys : List GoString)
    (dq dqs : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.«namespace» ∗
      structFieldRef go_etcd_io.etcd.client.v3.«namespace».kvPrefix go!"pfx" kv ↦□ q ∗
      structFieldRef etcdserverpb.RangeResponse go!"Kvs" resp ↦{dq} sl ∗ sl ↦*{dqs} ps ∗ kvsKeyOwn ps keys ∗
      ⌜∀ k ∈ keys, q.length ≤ k.length⌝ }}
    (App (Val (kv @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.«namespace».kvPrefix.ty @!!
      go!"unprefixGetResponse")) (Val #resp))
  {{ RET #(); structFieldRef etcdserverpb.RangeResponse go!"Kvs" resp ↦{dq} sl ∗ sl ↦*{dqs} ps ∗
      kvsKeyOwn ps (keys.map (List.drop q.length)) }}

open Iris.ProofMode in
/-- **For a get's reply**: its `Kvs` read-only, its key-values' `Key` fields owned. -/
theorem kvPrefix.unprefixGetResponse.of_kvsIsK (H : kvPrefix.unprefixGetResponse.spec (GF := GF) (hG := hG))
    (kv resp : Loc) (q : GoString) (sl : GoSlice) (ps : List Loc) (kvs : List EtcdKv) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.«namespace» ∗
      structFieldRef go_etcd_io.etcd.client.v3.«namespace».kvPrefix go!"pfx" kv ↦□ q ∗
      structFieldRef etcdserverpb.RangeResponse go!"Kvs" resp ↦□ sl ∗ sl ↦*□ ps ∗ kvsIsK ps kvs ∗
      ⌜∀ v ∈ kvs, q.length ≤ v.key.length⌝ }}
    (App (Val (kv @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.«namespace».kvPrefix.ty @!!
      go!"unprefixGetResponse")) (Val #resp))
  {{ RET #(); kvsIsK ps (kvs.map (EtcdKv.unpfx q.length)) }} := by
  iintro %Φ ⟨#Hinit, #Hq, #Hk, #Hsl, Hkvs, %hlen⟩ HΦ
  ihave ⟨Hkeys, Hback⟩ := kvsIsK_keys q.length ps kvs $$ Hkvs
  iapply (H kv resp q sl ps (kvs.map EtcdKv.key) DFrac.discard DFrac.discard) $$ [Hkeys]
  · iframe Hinit Hq Hk Hsl Hkeys
    ipureintro; simpa using hlen
  iintro !> ⟨-, -, Hkeys⟩
  iapply HΦ
  iapply Hback $$ Hkeys

open Iris.ProofMode in
/-- **For a transaction's inner get reply**, owned whole. -/
theorem kvPrefix.unprefixGetResponse.of_kvsIsO (H : kvPrefix.unprefixGetResponse.spec (GF := GF) (hG := hG))
    (kv resp : Loc) (q : GoString) (sl : GoSlice) (ps : List Loc) (kvs : List EtcdKv) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.«namespace» ∗
      structFieldRef go_etcd_io.etcd.client.v3.«namespace».kvPrefix go!"pfx" kv ↦□ q ∗
      structFieldRef etcdserverpb.RangeResponse go!"Kvs" resp ↦ sl ∗ sl ↦* ps ∗ kvsIsO ps kvs ∗
      ⌜∀ v ∈ kvs, q.length ≤ v.key.length⌝ }}
    (App (Val (kv @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.«namespace».kvPrefix.ty @!!
      go!"unprefixGetResponse")) (Val #resp))
  {{ RET #(); structFieldRef etcdserverpb.RangeResponse go!"Kvs" resp ↦ sl ∗ sl ↦* ps ∗
      kvsIsO ps (kvs.map (EtcdKv.unpfx q.length)) }} := by
  iintro %Φ ⟨#Hinit, #Hq, Hk, Hsl, Hkvs, %hlen⟩ HΦ
  ihave ⟨Hkeys, Hback⟩ := kvsIsO_keys q.length ps kvs $$ Hkvs
  iapply (H kv resp q sl ps (kvs.map EtcdKv.key) (DFrac.own 1) (DFrac.own 1)) $$ [Hk Hsl Hkeys]
  · iframe Hinit Hq Hk Hsl Hkeys
    ipureintro; simpa using hlen
  iintro !> ⟨Hk, Hsl, Hkeys⟩
  iapply HΦ
  iframe Hk Hsl
  iapply Hback $$ Hkeys

end spec

end EtcdGrove
end Perennial
