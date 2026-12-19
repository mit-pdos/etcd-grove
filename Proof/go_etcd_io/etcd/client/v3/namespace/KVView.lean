/-
Lean-first (no Rocq counterpart).

# A `clientv3.KV` interface value as a view of etcd's store under a prefix (#100, 2026-12-19)

`kvViewAt v pfx γ wl dup`: the `clientv3.KV` interface value `v` acts on the keys of etcd's KV `γ` under the
prefix `pfx`, with `pfx` stripped. It is the interface-level contract that `client/v3/namespace`'s `kvPrefix`
meets (`NewKV`), and that the raw `*kv` meets at the empty prefix. etcd_safe's kv workload calls its client's
`KV` through it, once it is a `namespace.NewKV(cli.KV, "ns/")` (#100).

**The requests.** The view sends what the caller asked, prefixed (`OpFull.pfx`, `CmpModel.pfx`,
`TxnModel.pfx`). The key becomes `pfx ++ key`. A range end becomes `pfx ++ end`. The empty end stays empty.
The from-key end `[0]` becomes the end of the prefix's range (`prefixRangeEnd pfx`, `GetPrefixRangeEnd`'s).
Every fact about the store is the raw spec's fact about the prefixed request. These are the facts of
`kv.Get.spec`, `kv.Put.spec`, `kv.Delete.spec`, `kv.Do.spec` and `txn.Commit.spec`, with the same state
`σ` of the whole store and the same atomic updates on `etcdKV γ σ`. A client that owns the whole store keeps
the invariant that every key lies under the prefix (the kv workload's, H3); that invariant makes the
prefixed requests act on the stripped store.

**The responses.** The key-values in a response are those of the raw response, each key stripped of
`pfx.length` bytes (`…RespM.unpfx`). The caller owns each `KeyValue`'s `Key` field (`kvIsK`): the wrapper
writes it (`resp.Kvs[i].Key = resp.Kvs[i].Key[len(pfx):]`), and an outer wrapper does so again. Persisting
gives the raw specs' read-only predicates (`rangeRespMsgK_persist`, ...).

**The prefix's premise** (`nsPfxOk`). `namespace.prefixInterval` computes the from-key end by incrementing
the prefix's last byte with carry, but keeps the carried bytes as `0x00` instead of dropping them. For a
prefix ending in `0xff` that is not all `0xff` (`"a\xff"`), the end is `"b\x00"`, not `"b"`. The range then
holds keys outside the namespace, and stripping them panics
(`issues/etcd-namespace-prefix-ff-fromkey-panic.md`, upstream etcd-io/etcd#22930). `nsPfxOk q` is the exact
condition under which `prefixInterval` computes `pfxEnd`: `q`'s last byte is not `0xff`, or every byte is.
`NewKV`'s law takes it on its own prefix `q` only, not on the composed `p ++ q`. A nested `NewKV(NewKV(kv,
"a"), "\xff")` acts correctly, and `nsPfxOk ("a" ++ "\xff")` is false.

**What is left out** (the kv workload does not need it): `GetStream`, `Compact`, and a transaction's leased
writing arm (`txn.Commit.spec`'s fourth, `isKvL`). The view also takes the wrapper's own refusals as
premises instead of describing them: an empty key (`ErrEmptyKey`) and an invalid sort option
(`ErrInvalidSortOption`).

**The laws** (statements here, proved in the linking modules):
- `kvViewRaw.law`: the raw `*kv` of `isKvW` is the view at `[]` (from the proved `kv.*.spec`). It needs the
  owned `Key` fields of the decoded responses, which today's gRPC reply models do not give: see
  `/shared/tmp/etcd-grove-d4/dec19/ns100-iface.md`, step 2.
- `NewKV.spec` (`Spec/go_etcd_io/etcd/client/v3/namespace/NewKV.lean`, once the package is translated):
  `kvViewAt v p` and `nsPfxOk q` give `kvViewAt (NewKV v q) (p ++ q)`.
-/
module

public import Spec.go_etcd_io.etcd.client.v3.kv__Do
public import Spec.go_etcd_io.etcd.client.v3.txn__Commit
public import Spec.go_etcd_io.etcd.client.v3.txn__Then
public import Proof.go_etcd_io.etcd.cache.v3.InvEtcdTxnOwn

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 client

/-! ## The prefix, pure -/

/-- **A prefix `namespace.prefixInterval` handles** (see the file header): its last byte is not `0xff`, or
all its bytes are (the empty prefix included). -/
def nsPfxOk (q : GoString) : Prop :=
  q.getLast? ≠ some (W8 255) ∨ ∀ b ∈ q, b = W8 255

instance (q : GoString) : Decidable (nsPfxOk q) := by unfold nsPfxOk; infer_instance

/-- **A range end under the prefix `p`**: empty stays empty (a single key), `[0]` (from the key on) becomes
the end of `p`'s range, any other end is prefixed. -/
def pfxEnd (p e : GoString) : GoString :=
  if e = [] then [] else if e = [W8 0] then prefixRangeEnd p else p ++ e

/-- **An operation under the prefix `p`**: its key and range end prefixed (`kvPrefix.prefixOp` of a
non-transaction operation). -/
def OpFull.pfx (p : GoString) (o : OpFull) : OpFull :=
  { o with key := p ++ o.key, base := { o.base with rangeEnd := pfxEnd p o.base.rangeEnd } }

/-- **A comparison under the prefix `p`** (`kvPrefix.prefixCmps`). -/
def CmpModel.pfx (p : GoString) (c : CmpModel) : CmpModel :=
  { c with key := p ++ c.key, rangeEnd := pfxEnd p c.rangeEnd }

mutual
/-- **A transaction operation under the prefix `p`** (`kvPrefix.prefixOp`, a nested transaction's
recursively). -/
def TxnOp.pfx (p : GoString) : TxnOp → TxnOp
  | .get o => .get (o.pfx p)
  | .put k v l => .put (p ++ k) v l
  | .delete o => .delete (o.pfx p)
  | .putKeep k v => .putKeep (p ++ k) v
  | .putIgnVal k l => .putIgnVal (p ++ k) l
  | .txn cs ts es => .txn (cs.map (CmpModel.pfx p)) (TxnOp.pfxL p ts) (TxnOp.pfxL p es)
/-- `TxnOp.pfx` of each operation. -/
def TxnOp.pfxL (p : GoString) : List TxnOp → List TxnOp
  | [] => []
  | t :: ts => TxnOp.pfx p t :: TxnOp.pfxL p ts
end

/-- **A transaction under the prefix `p`**. -/
def TxnModel.pfx (p : GoString) (t : TxnModel) : TxnModel :=
  { cmps := t.cmps.map (CmpModel.pfx p), thenOps := TxnOp.pfxL p t.thenOps,
    elseOps := TxnOp.pfxL p t.elseOps }

/-- **A comparison of bounded size** (`opSizeOk`'s bound, for a comparison): its key and range end. -/
def cmpSizeOk (c : CmpModel) : Prop := c.key.length + c.rangeEnd.length ≤ 2 ^ 30

mutual
/-- **An operation tree whose prefixed requests are of bounded size**: every leaf's `opSizeOk (o.pfx p)`,
every nested comparison's `cmpSizeOk (c.pfx p)` (what `kvPrefix.prefixOp`'s `prefixInterval` needs: its
`make` of `len(pfx)+len(key)` bytes). -/
def OpT.pfxSizeOk (p : GoString) : OpT → Prop
  | .leaf o => opSizeOk (o.pfx p)
  | .txn _ cs ts es => (∀ c ∈ cs, cmpSizeOk (c.pfx p)) ∧ OpT.pfxSizeOkL p ts ∧ OpT.pfxSizeOkL p es
/-- `OpT.pfxSizeOk` of each tree. -/
def OpT.pfxSizeOkL (p : GoString) : List OpT → Prop
  | [] => True
  | t :: ts => OpT.pfxSizeOk p t ∧ OpT.pfxSizeOkL p ts
end

/-- **A key-value with its key's first `n` bytes dropped** (`unprefix…Response`'s `Key[len(pfx):]`). -/
def EtcdKv.unpfx (n : Nat) (v : EtcdKv) : EtcdKv := { v with key := v.key.drop n }

/-- A range response's key-values unprefixed (`unprefixGetResponse`). -/
def RangeRespM.unpfx (n : Nat) (m : RangeRespM) : RangeRespM :=
  { m with kvs := m.kvs.map (EtcdKv.unpfx n) }

/-- A put response's previous key-value unprefixed (`unprefixPutResponse`). -/
def PutRespM.unpfx (n : Nat) (m : PutRespM) : PutRespM :=
  { m with prev := m.prev.map (EtcdKv.unpfx n) }

/-- A delete response's previous key-values unprefixed (`unprefixDeleteResponse`). -/
def DelRespM.unpfx (n : Nat) (m : DelRespM) : DelRespM :=
  { m with prevs := m.prevs.map (EtcdKv.unpfx n) }

mutual
/-- A transaction operation's response unprefixed (`unprefixTxnResponse`'s switch). -/
def OpRespM.unpfx (n : Nat) : OpRespM → OpRespM
  | .range rev kvs more count => .range rev (kvs.map (EtcdKv.unpfx n)) more count
  | .put rev prev => .put rev (prev.map (EtcdKv.unpfx n))
  | .delete rev k prevs => .delete rev k (prevs.map (EtcdKv.unpfx n))
  | .txn rev ok rs => .txn rev ok (OpRespM.unpfxL n rs)
/-- `OpRespM.unpfx` of each response. -/
def OpRespM.unpfxL (n : Nat) : List OpRespM → List OpRespM
  | [] => []
  | r :: rs => OpRespM.unpfx n r :: OpRespM.unpfxL n rs
end

/-- A transaction response unprefixed (`unprefixTxnResponse`). -/
def TxnRespM.unpfx (n : Nat) (m : TxnRespM) : TxnRespM :=
  { m with resps := OpRespM.unpfxL n m.resps }

/-! ## Responses whose keys the caller owns -/

namespace client

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **The `*mvccpb.KeyValue` `l` holds `v`, its `Key` field owned** (`txn.kvIs` but the `Key` field at
`1`; the key's bytes read-only). -/
def kvIsK (l : Loc) (v : EtcdKv) : IProp GF :=
  iprop(∃ keySl valSl : GoSlice,
    structFieldRef mvccpb.KeyValue go!"Key" l ↦ keySl ∗ keySl ↦*□ v.key ∗
    structFieldRef mvccpb.KeyValue go!"CreateRevision" l ↦□ v.createRev ∗
    structFieldRef mvccpb.KeyValue go!"ModRevision" l ↦□ v.modRev ∗
    structFieldRef mvccpb.KeyValue go!"Version" l ↦□ v.version ∗
    structFieldRef mvccpb.KeyValue go!"Value" l ↦□ valSl ∗ valSl ↦*□ v.value ∗
    structFieldRef mvccpb.KeyValue go!"Lease" l ↦□ v.lease ∗ ⌜l ≠ null⌝)

/-- The `*mvccpb.KeyValue`s `ps` hold, in order, `kvs`, their `Key` fields owned. -/
def kvsIsK (ps : List Loc) (kvs : List EtcdKv) : IProp GF :=
  iprop([∗list] p;v ∈ ps;kvs, kvIsK p v)

/-- **A `*pb.RangeResponse` holding `m`, its key-values' `Key` fields owned** (`rangeRespMsg` but
`kvsIsK`). -/
def rangeRespMsgK (l : Loc) (m : RangeRespM) : IProp GF :=
  iprop(rangeRespRecv l m ∗ ∃ (sl : GoSlice) (ps : List Loc),
    structFieldRef etcdserverpb.RangeResponse go!"Kvs" l ↦□ sl ∗ sl ↦*□ ps ∗ kvsIsK ps m.kvs)

/-- **A `*pb.PutResponse` holding `m`, its previous key-value's `Key` field owned**. -/
def putRespMsgK (l : Loc) (m : PutRespM) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ ∃ h pk : Loc,
    structFieldRef etcdserverpb.PutResponse go!"Header" l ↦□ h ∗ hdrFull h m.hdr ∗
    structFieldRef etcdserverpb.PutResponse go!"PrevKv" l ↦□ pk ∗
    match m.prev with
    | none => iprop(⌜pk = null⌝)
    | some v => iprop(⌜pk ≠ null⌝ ∗ kvIsK pk v))

/-- **A `*pb.DeleteRangeResponse` holding `m`, its previous key-values' `Key` fields owned**. -/
def delRespMsgK (l : Loc) (m : DelRespM) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ ∃ (h : Loc) (sl : GoSlice) (ps : List Loc),
    structFieldRef etcdserverpb.DeleteRangeResponse go!"Header" l ↦□ h ∗ hdrFull h m.hdr ∗
    structFieldRef etcdserverpb.DeleteRangeResponse go!"Deleted" l ↦□ m.deleted ∗
    structFieldRef etcdserverpb.DeleteRangeResponse go!"PrevKvs" l ↦□ sl ∗ sl ↦*□ ps ∗
    kvsIsK ps m.prevs)

mutual
/-- **A `*pb.ResponseOp` holding `m`, its key-values' `Key` fields owned** (`opRespMsg` but `kvsIsK`/
`kvIsK`, recursively). -/
def opRespMsgK (p : Loc) : OpRespM → IProp GF
  | .range rev kvs more count => iprop(⌜p ≠ null⌝ ∗ ∃ (w r h : Loc) (sl : GoSlice) (ps : List Loc),
      structFieldRef etcdserverpb.ResponseOp go!"Response" p ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.ResponseOp_ResponseRange.ty) #w :
          GoInterface) ∗
      structFieldRef etcdserverpb.ResponseOp_ResponseRange go!"ResponseRange" w ↦□ r ∗ ⌜r ≠ null⌝ ∗
      structFieldRef etcdserverpb.RangeResponse go!"Header" r ↦□ h ∗ ⌜h ≠ null⌝ ∗
      structFieldRef etcdserverpb.ResponseHeader go!"Revision" h ↦□ rev ∗
      structFieldRef etcdserverpb.RangeResponse go!"Kvs" r ↦□ sl ∗ sl ↦*□ ps ∗ kvsIsK ps kvs ∗
      structFieldRef etcdserverpb.RangeResponse go!"More" r ↦□ more ∗
      structFieldRef etcdserverpb.RangeResponse go!"Count" r ↦□ count)
  | .put rev prev => iprop(⌜p ≠ null⌝ ∗ ∃ (w r h pk : Loc),
      structFieldRef etcdserverpb.ResponseOp go!"Response" p ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.ResponseOp_ResponsePut.ty) #w :
          GoInterface) ∗
      structFieldRef etcdserverpb.ResponseOp_ResponsePut go!"ResponsePut" w ↦□ r ∗ ⌜r ≠ null⌝ ∗
      structFieldRef etcdserverpb.PutResponse go!"Header" r ↦□ h ∗ ⌜h ≠ null⌝ ∗
      structFieldRef etcdserverpb.ResponseHeader go!"Revision" h ↦□ rev ∗
      structFieldRef etcdserverpb.PutResponse go!"PrevKv" r ↦□ pk ∗
      match prev with
      | none => iprop(⌜pk = null⌝)
      | some v => iprop(⌜pk ≠ null⌝ ∗ kvIsK pk v))
  | .delete rev n prevs => iprop(⌜p ≠ null⌝ ∗ ∃ (w r : Loc),
      structFieldRef etcdserverpb.ResponseOp go!"Response" p ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.ResponseOp_ResponseDeleteRange.ty)
          #w : GoInterface) ∗
      structFieldRef etcdserverpb.ResponseOp_ResponseDeleteRange go!"ResponseDeleteRange" w ↦□ r ∗
      ⌜r ≠ null⌝ ∗ ∃ (h : Loc) (sl : GoSlice) (ps : List Loc),
      structFieldRef etcdserverpb.DeleteRangeResponse go!"Header" r ↦□ h ∗ ⌜h ≠ null⌝ ∗
      structFieldRef etcdserverpb.ResponseHeader go!"Revision" h ↦□ rev ∗
      structFieldRef etcdserverpb.DeleteRangeResponse go!"Deleted" r ↦□ n ∗
      structFieldRef etcdserverpb.DeleteRangeResponse go!"PrevKvs" r ↦□ sl ∗ sl ↦*□ ps ∗
      kvsIsK ps prevs)
  | .txn rev ok resps => iprop(⌜p ≠ null⌝ ∗ ∃ (w r h : Loc) (sl : GoSlice) (ps : List Loc),
      structFieldRef etcdserverpb.ResponseOp go!"Response" p ↦□
        (interface.mkOk (go.GoType.PointerType etcdserverpb.ResponseOp_ResponseTxn.ty) #w :
          GoInterface) ∗
      structFieldRef etcdserverpb.ResponseOp_ResponseTxn go!"ResponseTxn" w ↦□ r ∗ ⌜r ≠ null⌝ ∗
      structFieldRef etcdserverpb.TxnResponse go!"Header" r ↦□ h ∗ ⌜h ≠ null⌝ ∗
      structFieldRef etcdserverpb.ResponseHeader go!"Revision" h ↦□ rev ∗
      structFieldRef etcdserverpb.TxnResponse go!"Succeeded" r ↦□ ok ∗
      structFieldRef etcdserverpb.TxnResponse go!"Responses" r ↦□ sl ∗ sl ↦*□ ps ∗
      opRespsMsgK ps resps)

/-- The `*pb.ResponseOp`s `ps` hold, in order, the messages `ms`, their keys owned. -/
def opRespsMsgK : List Loc → List OpRespM → IProp GF
  | [], [] => iprop(True)
  | p :: ps, m :: ms => iprop(opRespMsgK p m ∗ opRespsMsgK ps ms)
  | _, _ => iprop(False)
end

/-- **A `*pb.TxnResponse` holding `m`, its key-values' `Key` fields owned**. -/
def txnRespMsgK (l : Loc) (m : TxnRespM) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ ∃ (h : Loc) (sl : GoSlice) (ps : List Loc),
    structFieldRef etcdserverpb.TxnResponse go!"Header" l ↦□ h ∗ hdrFull h m.hdr ∗
    structFieldRef etcdserverpb.TxnResponse go!"Succeeded" l ↦□ m.succeeded ∗
    structFieldRef etcdserverpb.TxnResponse go!"Responses" l ↦□ sl ∗ sl ↦*□ ps ∗
    opRespsMsgK ps m.resps)

/-! ## What the view's calls return -/

/-- **What a view's get returns**: on success, the reply `m` of the prefixed range (`rangeStOk` of
its wire model) with its keys stripped (`rangeRespMsgK resp (m.unpfx pfx.length)`); or a client error. -/
def getOutV (pfx : GoString) (o : OpFull) (Q : KVState → IProp GF) (resp : Loc) (err : GoInterface) :
    IProp GF :=
  iprop((⌜err = GoInterface.nil⌝ ∗ ∃ m : RangeRespM,
      rangeRespMsgK resp (m.unpfx pfx.length) ∗ rangeStOk (rangeWireOf (o.pfx pfx)) Q m) ∨
    (⌜err ≠ GoInterface.nil ∧ resp = null⌝ ∗ kvErr err))

/-- **What a view's put returns** (`kv.Put.spec`'s post at the prefixed put, its previous key-value's key
stripped). -/
def putOutV (γ : KVNames) (dup : Bool) (pfx : GoString) (o : OpFull) (Q : KVState → IProp GF)
    (resp : Loc) (err : GoInterface) : IProp GF :=
  iprop((⌜err = GoInterface.nil⌝ ∗ ∃ m : PutRespM,
      putRespMsgK resp (m.unpfx pfx.length) ∗ putStOk γ (putWireOf (o.pfx pfx)) Q m) ∨
    (⌜err ≠ GoInterface.nil ∧ resp = null⌝ ∗ kvErr err ∗
      (⌜dup = false⌝ -∗ ∃ d : GoString, go_etcd_io.etcd.cache.v3.descIs err d ∗
        ⌜d ≠ go_etcd_io.etcd.cache.v3.dupKeyDesc ∧ d ≠ go_etcd_io.etcd.cache.v3.tooManyOpsDesc⌝ ∗
        (⌜d = go_etcd_io.etcd.cache.v3.keyNotFoundDesc⌝ -∗
          ∃ σ : KVState, Q σ ∗ ⌜putRefusedAt (putWireOf (o.pfx pfx)) σ⌝))))

/-- **What a view's delete returns** (`kv.Delete.spec`'s post at the prefixed delete, its previous
key-values' keys stripped). -/
def delOutV (pfx : GoString) (o : OpFull) (Q : KVState → IProp GF) (resp : Loc) (err : GoInterface) :
    IProp GF :=
  iprop((⌜err = GoInterface.nil⌝ ∗ ∃ m : DelRespM,
      delRespMsgK resp (m.unpfx pfx.length) ∗ delStOk (deleteWireOf (o.pfx pfx)) Q m) ∨
    (⌜err ≠ GoInterface.nil ∧ resp = null⌝ ∗ kvErr err))

/-- **What a view's `Do` of a range, put or delete returns**: by the operation's type, `getOutV`,
`putOutV` or `delOutV` of the `OpResponse`'s `get`, `put` or `del` field, the other fields nil
(`doOthersNil`, as `kv.Do`'s `doOut`). -/
def doOutV (γ : KVNames) (dup : Bool) (pfx : GoString) (o : OpFull) (Q : KVState → IProp GF)
    (r : go_etcd_io.etcd.client.v3.OpResponse) (err : GoInterface) : IProp GF :=
  iprop(⌜doOthersNil o r⌝ ∗
    (if o.t = W64 1 then getOutV pfx o Q r.get' err
    else if o.t = W64 2 then putOutV γ dup pfx o Q r.put' err
    else delOutV pfx o Q r.del' err))

theorem doOutV_get {γ : KVNames} {dup : Bool} {pfx : GoString} {o : OpFull} {Q : KVState → IProp GF}
    {r : go_etcd_io.etcd.client.v3.OpResponse} {err : GoInterface} (h : o.t = W64 1) :
    doOutV γ dup pfx o Q r err ⊢ getOutV pfx o Q r.get' err := by
  unfold doOutV; simp only [h, ↓reduceIte]
  iintro ⟨-, H⟩; iexact H

theorem doOutV_put {γ : KVNames} {dup : Bool} {pfx : GoString} {o : OpFull} {Q : KVState → IProp GF}
    {r : go_etcd_io.etcd.client.v3.OpResponse} {err : GoInterface} (h : o.t = W64 2) :
    doOutV γ dup pfx o Q r err ⊢ putOutV γ dup pfx o Q r.put' err := by
  unfold doOutV; simp only [h, show (W64 2 = W64 1) = False by decide, ↓reduceIte]
  iintro ⟨-, H⟩; iexact H

/-- `doOutV`'s nil fields, kept. -/
theorem doOutV_others {γ : KVNames} {dup : Bool} {pfx : GoString} {o : OpFull} {Q : KVState → IProp GF}
    {r : go_etcd_io.etcd.client.v3.OpResponse} {err : GoInterface} :
    doOutV γ dup pfx o Q r err ⊢ ⌜doOthersNil o r⌝ ∗ doOutV γ dup pfx o Q r err := by
  unfold doOutV
  iintro ⟨%h, H⟩
  isplitr
  · ipureintro; exact h
  isplitr
  · ipureintro; exact h
  iexact H

theorem doOutV_intro_get {γ : KVNames} {dup : Bool} {pfx : GoString} {o : OpFull} {Q : KVState → IProp GF}
    {r : go_etcd_io.etcd.client.v3.OpResponse} {err : GoInterface} (h : o.t = W64 1) (hn : doOthersNil o r) :
    getOutV pfx o Q r.get' err ⊢ doOutV γ dup pfx o Q r err := by
  unfold doOutV; simp only [h, ↓reduceIte]
  iintro H
  isplitr
  · ipureintro; exact hn
  iexact H

theorem doOutV_intro_put {γ : KVNames} {dup : Bool} {pfx : GoString} {o : OpFull} {Q : KVState → IProp GF}
    {r : go_etcd_io.etcd.client.v3.OpResponse} {err : GoInterface} (h : o.t = W64 2) (hn : doOthersNil o r) :
    putOutV γ dup pfx o Q r.put' err ⊢ doOutV γ dup pfx o Q r err := by
  unfold doOutV; simp only [h, show (W64 2 = W64 1) = False by decide, ↓reduceIte]
  iintro H
  isplitr
  · ipureintro; exact hn
  iexact H

theorem doOutV_intro_del {γ : KVNames} {dup : Bool} {pfx : GoString} {o : OpFull} {Q : KVState → IProp GF}
    {r : go_etcd_io.etcd.client.v3.OpResponse} {err : GoInterface} (h1 : o.t ≠ W64 1) (h2 : o.t ≠ W64 2)
    (hn : doOthersNil o r) :
    delOutV pfx o Q r.del' err ⊢ doOutV γ dup pfx o Q r err := by
  unfold doOutV; simp only [h1, h2, ↓reduceIte]
  iintro H
  isplitr
  · ipureintro; exact hn
  iexact H

theorem doOutV_del {γ : KVNames} {dup : Bool} {pfx : GoString} {o : OpFull} {Q : KVState → IProp GF}
    {r : go_etcd_io.etcd.client.v3.OpResponse} {err : GoInterface} (h1 : o.t ≠ W64 1) (h2 : o.t ≠ W64 2) :
    doOutV γ dup pfx o Q r err ⊢ delOutV pfx o Q r.del' err := by
  unfold doOutV; simp only [h1, h2, ↓reduceIte]
  iintro ⟨-, H⟩; iexact H

/-- **What a view's `Commit` returns** (`txn.Commit.spec`'s post at the prefixed transaction `W =
txnWireOf (t.pfx pfx)`, the reply's keys stripped). -/
def txnOutV (γ : KVNames) (dup : Bool) (pfx : GoString) (t : TxnModel) (Q : KVState → IProp GF)
    (resp : Loc) (err : GoInterface) : IProp GF :=
  iprop((⌜err = GoInterface.nil⌝ ∗ ∃ (m : TxnRespM) (σ : KVState),
      txnRespMsgK resp (m.unpfx pfx.length) ∗
      (if txn.txnReadonly (txnWireOf (t.pfx pfx)) then
        (if txn.txnSerializable (txnWireOf (t.pfx pfx)) then iprop(True) else iprop(□ Q σ))
       else Q σ) ∗
      ⌜m.succeeded = (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs (txnWireOf (t.pfx pfx))).1 ∧
        opRespsRel false ((txnWireOf (t.pfx pfx)).branch m.succeeded)
          (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs (txnWireOf (t.pfx pfx))).2.2 m.resps ∧
        m.hdr.revision = W64 ((if txn.txnReadonly (txnWireOf (t.pfx pfx)) then σ.rev else
          (σ.commit (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs
            (txnWireOf (t.pfx pfx))).2.1).rev : Nat) : Int) ∧
        kvRevFits σ.rev ∧ kvLogOk σ ∧
        (txn.txnReadonly (txnWireOf (t.pfx pfx)) = false →
          kvLogOk (σ.commit (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs
            (txnWireOf (t.pfx pfx))).2.1)) ∧
        ¬ txnRefusedAt (txnWireOf (t.pfx pfx)) σ ∧
        (txn.txnReadonly (txnWireOf (t.pfx pfx)) = false →
          txn.PathsLeaseOk σ.kvs σ.leases.ids ((txnWireOf (t.pfx pfx)).branch m.succeeded)) ∧
        txnRefusal (txnWireOf (t.pfx pfx)) = none⌝ ∗
      client.txnRevLb γ (txnWireOf (t.pfx pfx)) m) ∨
    (⌜err ≠ GoInterface.nil ∧ resp = null⌝ ∗ kvErr err ∗
      (⌜dup = false⌝ -∗ ∃ d : GoString, go_etcd_io.etcd.cache.v3.descIs err d ∗
        ((⌜d = go_etcd_io.etcd.cache.v3.keyNotFoundDesc⌝ -∗
            ∃ σ : KVState, Q σ ∗ ⌜txnRefusedAt (txnWireOf (t.pfx pfx)) σ⌝) ∧
          ⌜d = go_etcd_io.etcd.cache.v3.dupKeyDesc ∨ d = go_etcd_io.etcd.cache.v3.tooManyOpsDesc →
            ∃ e : v3rpc.CheckErr,
              txnRefusal (txnWireOf (t.pfx pfx)) = some e ∧ e.desc = d⌝))))

/-- **What `Commit` of the transaction `W` (the prefixed one) takes of the caller**: `txn.Commit.spec`'s
precondition but the builder (the transaction's shape, its workload's bound, and the update a refusal-free
transaction fires), without the leased writing arm. -/
def commitPreV (γ : KVNames) (wl : Option KVWl) (dup : Bool) (W : TxnModel) (Q : KVState → IProp GF) :
    IProp GF :=
  iprop(⌜txnDepthOk W ∧ (txnRefusal W = none →
        txnNestOk W ∧ (txn.txnReadonly W = true → txnModelIn W))⌝ ∗
      ⌜txn.txnReadonly W = false → KVOp.inWO wl (.txn W)⌝ ∗
      (⌜txnRefusal W ≠ none⌝ ∨
      □?dup (⌜txn.txnReadonly W = true ∧ Q = fun _ => iprop(True)⌝ ∨
        (⌜txn.txnReadonly W = true ∧ txn.txnSerializable W = false⌝ ∗
          □ AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
            <{ etcdKV γ σ ∗ ⌜kvRoom σ⌝, COMM □ Q σ }>) ∨
        (⌜txn.txnReadonly W = false ∧ txn.txnPlainK W⌝ ∗
          AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
            <{ etcdKV γ (kvOpStep (.txn W) σ) ∗ ⌜kvRoom σ⌝, COMM Q σ }>))) ∗
      ⌜txnSizeOk W⌝)

/-! ## The view -/

/-- **A transaction builder of the view at `pfx`** (`t`, a `clientv3.Txn` interface value, with abstract
state `B`, as the cache's `txnBuilderSpecO`): `If`, `Then` and `Else` append the caller's comparisons and
operations, unprefixed, to the state, for comparisons and operations whose prefixed sizes are bounded
(`cmpSizeOk`, `OpT.pfxSizeOkL`, as `opSizeOk` of `Get`'s: the wrapper's `prefixInterval` allocates
`len(pfx)+len(key)` bytes); `Commit` sends the prefixed transaction (`commitPreV`, `txnOutV`). -/
def txnViewSpec (t : GoInterfaceOk) (pfx : GoString) (γ : KVNames) (wl : Option KVWl) (dup : Bool)
    (B : TxnBuild → IProp GF) : IProp GF :=
  iprop(
    (□ ∀ (b : TxnBuild) (sl : GoSlice) (ms : List CmpModel),
      {{ B b ∗ cmpsAt sl ms ∗ ⌜b.cif = false ∧ b.cthen = false ∧ b.celse = false ∧
            ∀ m ∈ ms, cmpSizeOk (m.pfx pfx)⌝ }}
        (App (Val #(methods t.ty go!"If" t.v)) (Val #sl))
      {{ RET #(GoInterface.ok t);
          B { b with model := { b.model with cmps := b.model.cmps ++ ms }, cif := true } }}) ∗
    (□ ∀ (b : TxnBuild) (sl : GoSlice) (ts : List OpT) (ops : List TxnOp),
      {{ B b ∗ opsTAt sl ts ∗ ⌜OpT.txnOps ts = some ops ∧ b.cthen = false ∧ b.celse = false ∧
            OpT.pfxSizeOkL pfx ts⌝ }}
        (App (Val #(methods t.ty go!"Then" t.v)) (Val #sl))
      {{ RET #(GoInterface.ok t);
          B { b with model := { b.model with thenOps := b.model.thenOps ++ ops }, cthen := true } }}) ∗
    (□ ∀ (b : TxnBuild) (sl : GoSlice) (ts : List OpT) (ops : List TxnOp),
      {{ B b ∗ opsTAt sl ts ∗ ⌜OpT.txnOps ts = some ops ∧ b.celse = false ∧ OpT.pfxSizeOkL pfx ts⌝ }}
        (App (Val #(methods t.ty go!"Else" t.v)) (Val #sl))
      {{ RET #(GoInterface.ok t);
          B { b with model := { b.model with elseOps := b.model.elseOps ++ ops }, celse := true } }}) ∗
    (□ ∀ (b : TxnBuild) (Q : KVState → IProp GF),
      {{ levelTok 0 ∗ B b ∗ commitPreV γ wl dup (txnWireOf (b.model.pfx pfx)) Q }}
        (App (Val #(methods t.ty go!"Commit" t.v)) (Val #()))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
          txnOutV γ dup pfx b.model Q resp err }}))

instance txnViewSpec_persistent (t : GoInterfaceOk) (pfx : GoString) (γ : KVNames) (wl : Option KVWl)
    (dup : Bool) (B : TxnBuild → IProp GF) : Persistent (txnViewSpec t pfx γ wl dup B) := by
  unfold txnViewSpec; infer_instance

set_option linter.unusedVariables false in
/-- **The view's `Get`** (a part of `kvViewAt`; `wl` and `dup` unused, for a uniform signature). -/
def kvViewGet (v : GoInterfaceOk) (pfx : GoString) (γ : KVNames) (wl : Option KVWl) (dup : Bool) :
    IProp GF :=
  iprop(□ ∀ (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (key : GoString) (opts_sl : GoSlice)
        (opts : List (OpFull → OpFull)) (R : IProp GF) (Q : KVState → IProp GF),
      {{ levelTok 0 ∗ ctxOk ctx cd ∗ ctxErrClient ctx cd ∗ optsAtRes opts_sl opts R ∗ R ∗
          sortNamesIf (opGetModel key opts).base.sortSet ∗
          ⌜¬ opGetPanics opts ∧ (opGetModel key opts).t = W64 1 ∧ key ≠ [] ∧
            sortValid (opGetModel key opts) = true ∧ opSizeOk ((opGetModel key opts).pfx pfx)⌝ ∗
          □ (⌜Q = fun _ => iprop(True)⌝ ∨
            (⌜(rangeWireOf ((opGetModel key opts).pfx pfx)).base.serializable = false⌝ ∗
              AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
              <{ etcdKV γ σ ∗ ⌜kvRoom σ⌝, COMM □ Q σ }>)) }}
        (App (App (App (Val #(methods v.ty go!"Get" v.v)) (Val #(GoInterface.ok ctx))) (Val #key))
          (Val #opts_sl))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ R ∗
          getOutV pfx (opGetModel key opts) Q resp err }})

instance kvViewGet_persistent (v : GoInterfaceOk) (pfx : GoString) (γ : KVNames) (wl : Option KVWl)
    (dup : Bool) : Persistent (kvViewGet (GF := GF) v pfx γ wl dup) := by
  unfold kvViewGet; infer_instance

/-- **The view's `Put`** (a part of `kvViewAt`). -/
def kvViewPut (v : GoInterfaceOk) (pfx : GoString) (γ : KVNames) (wl : Option KVWl) (dup : Bool) :
    IProp GF :=
  iprop(□ ∀ (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (key val : GoString)
        (opts_sl : GoSlice) (opts : List (OpFull → OpFull)) (Q : KVState → IProp GF),
      {{ levelTok 0 ∗ ctxOk ctx cd ∗ ctxErrClient ctx cd ∗ optsAt opts_sl opts ∗
          ⌜¬ (opPutModel key val opts).putPanics ∧ (opPutModel key val opts).t = W64 2 ∧ key ≠ [] ∧
            (putWireOf ((opPutModel key val opts).pfx pfx)).leaseID = W64 0 ∧
            KVOp.inWO wl (.put (putWireOf ((opPutModel key val opts).pfx pfx))) ∧
            opSizeOk ((opPutModel key val opts).pfx pfx)⌝ ∗
          □?dup (AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
            <{ etcdKV γ (kvOpStep (.put (putWireOf ((opPutModel key val opts).pfx pfx))) σ) ∗
              ⌜kvRoom σ⌝, COMM Q σ }>) }}
        (App (App (App (App (Val #(methods v.ty go!"Put" v.v)) (Val #(GoInterface.ok ctx))) (Val #key))
          (Val #val)) (Val #opts_sl))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
          putOutV γ dup pfx (opPutModel key val opts) Q resp err }})

instance kvViewPut_persistent (v : GoInterfaceOk) (pfx : GoString) (γ : KVNames) (wl : Option KVWl)
    (dup : Bool) : Persistent (kvViewPut (GF := GF) v pfx γ wl dup) := by
  unfold kvViewPut; infer_instance

/-- **The view's `Delete`** (a part of `kvViewAt`). -/
def kvViewDelete (v : GoInterfaceOk) (pfx : GoString) (γ : KVNames) (wl : Option KVWl) (dup : Bool) :
    IProp GF :=
  iprop(□ ∀ (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (key : GoString) (opts_sl : GoSlice)
        (opts : List (OpFull → OpFull)) (Q : KVState → IProp GF),
      {{ levelTok 0 ∗ ctxOk ctx cd ∗ ctxErrClient ctx cd ∗ optsAt opts_sl opts ∗
          ⌜¬ opDeletePanics key opts ∧ (opDeleteModel key opts).t = W64 3 ∧ key ≠ [] ∧
            KVOp.inWO wl (.deleteRange (deleteWireOf ((opDeleteModel key opts).pfx pfx))) ∧
            opSizeOk ((opDeleteModel key opts).pfx pfx)⌝ ∗
          □?dup (AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
            <{ etcdKV γ (kvOpStep (.deleteRange (deleteWireOf ((opDeleteModel key opts).pfx pfx))) σ) ∗
              ⌜kvRoom σ⌝, COMM Q σ }>) }}
        (App (App (App (Val #(methods v.ty go!"Delete" v.v)) (Val #(GoInterface.ok ctx))) (Val #key))
          (Val #opts_sl))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
          delOutV pfx (opDeleteModel key opts) Q resp err }})

instance kvViewDelete_persistent (v : GoInterfaceOk) (pfx : GoString) (γ : KVNames) (wl : Option KVWl)
    (dup : Bool) : Persistent (kvViewDelete (GF := GF) v pfx γ wl dup) := by
  unfold kvViewDelete; infer_instance

/-- **The view's `Do` (of a range, put or delete)** (a part of `kvViewAt`). -/
def kvViewDo (v : GoInterfaceOk) (pfx : GoString) (γ : KVNames) (wl : Option KVWl) (dup : Bool) :
    IProp GF :=
  iprop(□ ∀ (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (op : go_etcd_io.etcd.client.v3.Op)
        (o : OpFull) (Q : KVState → IProp GF),
      {{ levelTok 0 ∗ ctxOk ctx cd ∗ ctxErrClient ctx cd ∗ opFullAt op o ∗
          doRunOk γ wl dup (o.pfx pfx) Q ∗ ⌜o.key ≠ [] ∧ opSizeOk (o.pfx pfx)⌝ }}
        (App (App (Val #(methods v.ty go!"Do" v.v)) (Val #(GoInterface.ok ctx))) (Val #op))
      {{ (r : go_etcd_io.etcd.client.v3.OpResponse) (err : GoInterface), RET (PairV #r #err); levelTok 0 ∗
          doOutV γ dup pfx o Q r err }})

instance kvViewDo_persistent (v : GoInterfaceOk) (pfx : GoString) (γ : KVNames) (wl : Option KVWl)
    (dup : Bool) : Persistent (kvViewDo (GF := GF) v pfx γ wl dup) := by
  unfold kvViewDo; infer_instance

/-- **The view's `Txn`** (a part of `kvViewAt`). -/
def kvViewTxn (v : GoInterfaceOk) (pfx : GoString) (γ : KVNames) (wl : Option KVWl) (dup : Bool) :
    IProp GF :=
  iprop(□ ∀ (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)),
      {{ ctxOk ctx cd ∗ ctxErrClient ctx cd }}
        (App (Val #(methods v.ty go!"Txn" v.v)) (Val #(GoInterface.ok ctx)))
      {{ (t : GoInterfaceOk), RET #(GoInterface.ok t);
          ∃ B : TxnBuild → IProp GF, B TxnBuild.empty ∗ txnViewSpec t pfx γ wl dup B }})

instance kvViewTxn_persistent (v : GoInterfaceOk) (pfx : GoString) (γ : KVNames) (wl : Option KVWl)
    (dup : Bool) : Persistent (kvViewTxn (GF := GF) v pfx γ wl dup) := by
  unfold kvViewTxn; infer_instance

/-- **The `clientv3.KV` interface value `v` is a view of etcd's KV `γ` under `pfx`** (see the file
header): the triples of its `Get`, `Put`, `Delete`, `Do` (of a range, put or delete) and `Txn`, each the
raw `*kv`'s spec (`kv.Get.spec`, `kv.Put.spec`, `kv.Delete.spec`, `kv.Do.spec`, `kv.Txn.spec` with
`txn.*.spec`) at the prefixed request, the reply's keys stripped and their `Key` fields owned. Members
registered at the workload `wl`, writes sent once unless `dup` (as `isKvW`). -/
def kvViewAt (v : GoInterfaceOk) (pfx : GoString) (γ : KVNames) (wl : Option KVWl) (dup : Bool) :
    IProp GF :=
  iprop(kvViewGet v pfx γ wl dup ∗ kvViewPut v pfx γ wl dup ∗ kvViewDelete v pfx γ wl dup ∗
    kvViewDo v pfx γ wl dup ∗ kvViewTxn v pfx γ wl dup)


instance kvViewAt_persistent (v : GoInterfaceOk) (pfx : GoString) (γ : KVNames) (wl : Option KVWl)
    (dup : Bool) : Persistent (kvViewAt (GF := GF) v pfx γ wl dup) := by
  unfold kvViewAt; infer_instance

/-- **The raw `*kv` is the view at the empty prefix** (the law's statement; proved over the `kv.*.spec`s and
`txn.*.spec`s in a linking module, `notes/decisions.md`, "Import tiers: a proof takes a linked lemma as a
law"). -/
abbrev kvViewRaw.law : Prop :=
  ∀ (api : Loc) (v : GoInterfaceOk) (γ : KVNames) (wl : Option KVWl) (dup : Bool),
    GoInterface.ok v = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.kv.ty) #api →
    (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ isKvW api γ wl dup ⊢
      kvViewAt v [] γ wl dup)

end defs

end client

end EtcdGrove
end Perennial
