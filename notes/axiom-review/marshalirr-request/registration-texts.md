# The 11 request registrations: old and new texts (71f42a675e0)

> Copy for the repository of a file given to coordinator-E on 2026-12-23. **The fingerprints are from before the lean merge**
> (commit 0098be12131); the final ones are in `request-premises-list.md`, "Final fingerprints".

FINAL (2026-12-23, d8f5efd632a on p2-marshalirr): DeleteRange's and Txn's receive sides also hold `delRangeReqBytesNil` / `txnReqBytesNil`
(approved in #91 7983203967; codecs `pbDeleteRangeRequestU_codecOkE`, `pbTxnRequestU_codecOkE` proved with them). The other nine texts are unchanged.
Old models are 71f42a675e0's; since a9b680c9451 `txn.putRequestIs` (inside Put's and Txn's old receive side) has its new text.

New: `pbXRequestT` becomes `{ pbXRequestU with }`; the axiom statement itself keeps its words. Checked by ChkReg.lean.

## PutRequest
### Axiom (words unchanged)
```lean
-- Proof/go_etcd_io/etcd/client/v3/PerTypeKV.lean:321
axiom pbPutRequestT_reg :
    grpcReqModelOf GF etcdserverpb.PutRequest.ty = some (pbPutRequestT (GF := GF))
```
### Old model
```lean
def pbPutRequestT : ProtoMsgT GF := { pbPutRequest with }
-- Proof/go_etcd_io/etcd/client/v3/InvKVConn.lean:1984
def pbPutRequest : ProtoMsg GF where
  ty := etcdserverpb.PutRequest.ty
  M := OpFull
  tree := putReqTree
  send inp o := iprop(∃ (req : etcdserverpb.PutRequest) (k v : GoString), inp ↦ req ∗
    req.Key' ↦*□ k ∗ req.Value' ↦*□ v ∗ ⌜o = putReqOp req k v ∧ req.unknownFields' = slice.nil⌝)
  wireLen := opWireLen
  recv r o := txn.putRequestIsU r o
  recv_persistent _ _ := inferInstance
  blank l := iprop(l ↦ (zero_val etcdserverpb.PutRequest))
  own l := iprop(∃ v : etcdserverpb.PutRequest, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H
```
### New model
```lean
def pbPutRequestT : ProtoMsgT GF := { pbPutRequestU with }
-- Proof/go_etcd_io/etcd/client/v3/KVRequestCodec.lean:184
def pbPutRequestU : ProtoMsg GF :=
  { pbPutRequest with send := putReqSendU, recv := putReqRecvU,
                      recv_persistent := fun l o => putReqRecvU_persistent l o }
-- Proof/go_etcd_io/etcd/client/v3/KVRequestCodec.lean:172
def putReqSendU (l : Loc) (o : OpFull) : IProp GF :=
  iprop(∃ c : PutReqC, (pbPutReqO (GF := GF)).ownC l c ∗
    ⌜putReqToM c = o ∧ c.uf = [] ∧ opWireLen o < grpcMsgMax⌝)
-- Proof/go_etcd_io/etcd/client/v3/KVRequestCodec.lean:177
def putReqRecvU (l : Loc) (o : OpFull) : IProp GF :=
  iprop(∃ c : PutReqC, (pbPutReqC (GF := GF)).data.roC l c ∗ ⌜putReqToM c = o ∧ opWireLen o < grpcMsgMax⌝)
```

## DeleteRangeRequest
### Axiom (words unchanged)
```lean
-- Proof/go_etcd_io/etcd/client/v3/PerTypeKVRest.lean:1132
axiom pbDeleteRangeRequestT_reg :
    grpcReqModelOf GF etcdserverpb.DeleteRangeRequest.ty = some (pbDeleteRangeRequestT (GF := GF))
```
### Old model
```lean
def pbDeleteRangeRequestT : ProtoMsgT GF := { pbDeleteRangeRequest with }
-- Proof/go_etcd_io/etcd/client/v3/InvKVConn.lean:2078
def pbDeleteRangeRequest : ProtoMsg GF where
  ty := etcdserverpb.DeleteRangeRequest.ty
  M := OpFull
  tree := delReqTree
  send inp o := iprop(∃ (req : etcdserverpb.DeleteRangeRequest) (k e : GoString), inp ↦ req ∗
    req.Key' ↦*□ k ∗ req.RangeEnd' ↦*□ e ∗
    ⌜o = deleteReqOp req k e ∧ req.unknownFields' = slice.nil⌝)
  wireLen := opWireLen
  recv r o := txn.deleteRangeRequestIsU r o
  recv_persistent _ _ := inferInstance
  blank l := iprop(l ↦ (zero_val etcdserverpb.DeleteRangeRequest))
  own l := iprop(∃ v : etcdserverpb.DeleteRangeRequest, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H
```
### New model
```lean
def pbDeleteRangeRequestT : ProtoMsgT GF := { pbDeleteRangeRequestU with }
-- Proof/go_etcd_io/etcd/client/v3/KVRequestCodec.lean:391
def pbDeleteRangeRequestU : ProtoMsg GF :=
  { pbDeleteRangeRequest with send := delRangeReqSendU, recv := delRangeReqRecvU,
                              recv_persistent := fun l o => delRangeReqRecvU_persistent l o }
-- Proof/go_etcd_io/etcd/client/v3/KVRequestCodec.lean:377
def delRangeReqSendU (l : Loc) (o : OpFull) : IProp GF :=
  iprop(∃ c : DelRangeReqC, (pbDelRangeReqO (GF := GF)).ownC l c ∗
    ⌜delRangeReqToM c = o ∧ c.uf = [] ∧ opWireLen o < grpcMsgMax⌝)
-- Proof/go_etcd_io/etcd/client/v3/KVRequestCodec.lean:382
def delRangeReqRecvU (l : Loc) (o : OpFull) : IProp GF :=
  iprop(∃ c : DelRangeReqC, (pbDelRangeReqC (GF := GF)).data.roC l c ∗ delRangeReqBytesNil l c ∗
    ⌜delRangeReqToM c = o ∧ opWireLen o < grpcMsgMax⌝)
-- Proof/go_etcd_io/etcd/api/v3/etcdserverpb/PbDeleteRangeRequest.lean
def delRangeReqBytesNil (l : Loc) (c : DelRangeReqC) : IProp GF :=
  iprop(∃ s1 s2 : GoSlice, l.[etcdserverpb.DeleteRangeRequest, go!"Key"] ↦□ s1 ∗
    l.[etcdserverpb.DeleteRangeRequest, go!"RangeEnd"] ↦□ s2 ∗
    ⌜(c.key = [] → s1 = slice.nil) ∧ (c.rangeEnd = [] → s2 = slice.nil)⌝)
```

## TxnRequest
### Axiom (words unchanged)
```lean
-- Proof/go_etcd_io/etcd/client/v3/PerTypeTxn.lean:1505
axiom pbTxnRequestT_reg {GF : BundledGFunctors} [GooseExts] [GooseSemantics] [GooseInterp]
    [GoGlobalContext] [HeapGS HasLC.hasLC GF] [go.Semantics] [go_etcd_io.etcd.client.v3.Assumptions] :
    grpcReqModelOf GF etcdserverpb.TxnRequest.ty = some (pbTxnRequestT (GF := GF))
```
### Old model
```lean
def pbTxnRequestT : ProtoMsgT GF := { pbTxnRequest with }
-- Proof/go_etcd_io/etcd/client/v3/InvKVConn.lean:2123
def pbTxnRequest : ProtoMsg GF where
  ty := etcdserverpb.TxnRequest.ty
  M := TxnModel
  tree := txnReqTree
  send inp t := iprop(∃ req : etcdserverpb.TxnRequest, inp ↦ req ∗ txnReqFrozenAt req t ∗
    ⌜req.unknownFields' = slice.nil ∧ txnModelDepth t ≤ EtcdPb.pbRecursionLimit⌝)
  wireLen := txnWireLen
  recv r t := iprop(txn.txnRequestIs0U r t ∗ txnWireOk r t)
  recv_persistent _ _ := inferInstance
  blank l := iprop(l ↦ (zero_val etcdserverpb.TxnRequest))
  own l := iprop(∃ v : etcdserverpb.TxnRequest, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H
```
### New model
```lean
def pbTxnRequestT : ProtoMsgT GF := { pbTxnRequestU with }
-- Proof/go_etcd_io/etcd/client/v3/TxnReqCodec.lean:399
def pbTxnRequestU : ProtoMsg GF :=
  { pbTxnRequest with send := txnReqSendU, recv := txnReqRecvU,
                      recv_persistent := fun l t => txnReqRecvU_persistent l t }
-- Proof/go_etcd_io/etcd/client/v3/TxnReqCodec.lean:383
def txnReqSendU (l : Loc) (t : TxnModel) : IProp GF :=
  iprop(∃ c : TxnReqC, (pbTxnReqO (GF := GF)).ownC l c ∗
    ⌜txnReqToM c = t ∧ txnReqUfNil c ∧ txnReqOkM c ∧ txnWireLen t < grpcMsgMax ∧
      txnReqDepth c ≤ pbRecursionLimit⌝)
-- Proof/go_etcd_io/etcd/client/v3/TxnReqCodec.lean:391
def txnReqRecvU (l : Loc) (t : TxnModel) : IProp GF :=
  iprop(∃ c : TxnReqC, (pbTxnReqC (GF := GF)).data.roC l c ∗ txnReqBytesNil l c ∗
    ⌜txnReqToM c = t ∧ txnReqOkM c ∧ txnWireLen t < grpcMsgMax ∧ txnReqDepth c ≤ pbRecursionLimit⌝)
-- Proof/go_etcd_io/etcd/api/v3/etcdserverpb/PbTxnRequestOwn.lean
mutual
/-- **Every empty `Key` and `RangeEnd` below the `*RequestOp` `l` is a `nil` slice** (persistent). -/
def reqOpBytesNil (l : Loc) : ReqOpC → IProp GF
  | ⟨o, _⟩ => iprop(∃ iv : GoInterface, l.[etcdserverpb.RequestOp, go!"Request"] ↦□ iv ∗ reqOpUBytesNil iv o)
/-- The member's (a put's `Key` and `Value` are not covered: nothing reads whether they are `nil`). -/
def reqOpUBytesNil (iv : GoInterface) : Option ReqOpU → IProp GF
  | none => iprop(True)
  | some (.range r) => iprop(∃ w q : Loc, ⌜iv = interface.mkOk reqOpTyR #w ∧ w ≠ null⌝ ∗
      w.[etcdserverpb.RequestOp_RequestRange, go!"RequestRange"] ↦□ q ∗ rangeReqBytesNil q r)
  | some (.put _) => iprop(True)
  | some (.delRange r) => iprop(∃ w q : Loc, ⌜iv = interface.mkOk reqOpTyD #w ∧ w ≠ null⌝ ∗
      w.[etcdserverpb.RequestOp_RequestDeleteRange, go!"RequestDeleteRange"] ↦□ q ∗ delRangeReqBytesNil q r)
  | some (.txn t) => iprop(∃ w q : Loc, ⌜iv = interface.mkOk reqOpTyT #w ∧ w ≠ null⌝ ∗
      w.[etcdserverpb.RequestOp_RequestTxn, go!"RequestTxn"] ↦□ q ∗ txnReqBytesNil q t)
/-- **Every empty `Key` and `RangeEnd` of the comparisons and operations of the `*TxnRequest` `l`, at every depth, is
a `nil` slice** (persistent). -/
def txnReqBytesNil (l : Loc) : TxnReqC → IProp GF
  | .mk cs ss fs _ => iprop(
      (∃ (s1 : GoSlice) (ps1 : List Loc),
        l.[etcdserverpb.TxnRequest, go!"Compare"] ↦□ s1 ∗ s1 ↦*□ ps1 ∗ ([∗list] q;c ∈ ps1;cs, cmpBytesNil q c)) ∗
      (∃ (s2 : GoSlice) (ps2 : List Loc),
        l.[etcdserverpb.TxnRequest, go!"Success"] ↦□ s2 ∗ s2 ↦*□ ps2 ∗ reqOpsBytesNil ps2 ss) ∗
      (∃ (s3 : GoSlice) (ps3 : List Loc),
        l.[etcdserverpb.TxnRequest, go!"Failure"] ↦□ s3 ∗ s3 ↦*□ ps3 ∗ reqOpsBytesNil ps3 fs))
/-- Each operation's. -/
def reqOpsBytesNil : List Loc → List ReqOpC → IProp GF
  | [], [] => iprop(True)
  | q :: qs, c :: cs => iprop(reqOpBytesNil q c ∗ reqOpsBytesNil qs cs)
  | _, _ => iprop(False)
end
-- Proof/go_etcd_io/etcd/api/v3/etcdserverpb/PbRangeRequest.lean
def rangeReqBytesNil (l : Loc) (c : RangeReqC) : IProp GF :=
  iprop(∃ s1 s2 : GoSlice, l.[etcdserverpb.RangeRequest, go!"Key"] ↦□ s1 ∗
    l.[etcdserverpb.RangeRequest, go!"RangeEnd"] ↦□ s2 ∗
    ⌜(c.key = [] → s1 = slice.nil) ∧ (c.rangeEnd = [] → s2 = slice.nil)⌝)
-- Proof/go_etcd_io/etcd/api/v3/etcdserverpb/PbCompare.lean
def cmpBytesNil (l : Loc) (c : CmpC) : IProp GF :=
  iprop(∃ s1 s2 : GoSlice, l.[etcdserverpb.Compare, go!"Key"] ↦□ s1 ∗
    l.[etcdserverpb.Compare, go!"RangeEnd"] ↦□ s2 ∗
    ⌜(c.key = [] → s1 = slice.nil) ∧ (c.rangeEnd = [] → s2 = slice.nil)⌝)
```

## CompactionRequest
### Axiom (words unchanged)
```lean
-- Proof/go_etcd_io/etcd/client/v3/PerTypeKVRest.lean:1137
axiom pbCompactionRequestT_reg :
    grpcReqModelOf GF etcdserverpb.CompactionRequest.ty = some (pbCompactionRequestT (GF := GF))
```
### Old model
```lean
def pbCompactionRequestT : ProtoMsgT GF := { pbCompactionRequest with }
-- Proof/go_etcd_io/etcd/client/v3/InvKVConn.lean:2214
def pbCompactionRequest : ProtoMsg GF where
  ty := etcdserverpb.CompactionRequest.ty
  M := CompactReqM
  tree := compactReqTree
  send inp o := iprop(∃ req : etcdserverpb.CompactionRequest, inp ↦ req ∗
    ⌜o = ⟨req.Revision', req.Physical'⟩ ∧ req.unknownFields' = slice.nil⌝)
  wireLen _ := 13
  recv _ _ := iprop(True)
  recv_persistent _ _ := inferInstance
  recvOwn r o := iprop(∃ req : etcdserverpb.CompactionRequest, r ↦ req ∗
    ⌜o = ⟨req.Revision', req.Physical'⟩⌝ ∗ ∃ (du : DFrac) (u : List w8), req.unknownFields' ↦*{du} u)
  blank l := iprop(l ↦ (zero_val etcdserverpb.CompactionRequest))
  own l := iprop(∃ v : etcdserverpb.CompactionRequest, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H
```
### New model
```lean
def pbCompactionRequestT : ProtoMsgT GF := { pbCompactionRequestU with }
-- Proof/go_etcd_io/etcd/client/v3/KVRequestCodec.lean:491
def pbCompactionRequestU : ProtoMsg GF :=
  { pbCompactionRequest with send := compactReqSendU, recvOwn := compactReqRecvOwnU }
-- Proof/go_etcd_io/etcd/client/v3/KVRequestCodec.lean:482
def compactReqSendU (l : Loc) (o : CompactReqM) : IProp GF :=
  iprop(∃ c : CompactReqC, (pbCompactReqO (GF := GF)).ownC l c ∗ ⌜compactReqToM c = o ∧ c.uf = []⌝)
-- Proof/go_etcd_io/etcd/client/v3/KVRequestCodec.lean:487
def compactReqRecvOwnU (l : Loc) (o : CompactReqM) : IProp GF :=
  iprop(∃ c : CompactReqC, (pbCompactReqO (GF := GF)).ownC l c ∗ ⌜compactReqToM c = o⌝)
```

## LeaseGrantRequest
### Axiom (words unchanged)
```lean
-- Proof/go_etcd_io/etcd/client/v3/PerTypeLease.lean:547
axiom pbLeaseGrantRequestT_reg :
    grpcReqModelOf GF etcdserverpb.LeaseGrantRequest.ty = some (pbLeaseGrantRequestT (GF := GF))
```
### Old model
```lean
def pbLeaseGrantRequestT : ProtoMsgT GF := { pbLeaseGrantRequest with }
-- Proof/go_etcd_io/etcd/client/v3/InvLease.lean:139
def pbLeaseGrantRequest : ProtoMsg GF where
  ty := etcdserverpb.LeaseGrantRequest.ty
  M := w64 × w64
  tree := leaseGrantReqTree
  send inp m := iprop(∃ req : etcdserverpb.LeaseGrantRequest, inp ↦ req ∗
    ⌜m = (req.TTL', req.ID') ∧ req.unknownFields' = slice.nil⌝)
  wireLen _ := wireSlack
  recv r m := iprop(⌜r ≠ null⌝ ∗ structFieldRef etcdserverpb.LeaseGrantRequest go!"TTL" r ↦□ m.1 ∗
    ∃ u : List w8, EtcdPb.pbUfRo etcdserverpb.LeaseGrantRequest r u)
  recv_persistent _ _ := inferInstance
  recvOwn r m := iprop(structFieldRef etcdserverpb.LeaseGrantRequest go!"ID" r ↦ m.2)
  blank l := iprop(l ↦ (zero_val etcdserverpb.LeaseGrantRequest))
  own l := iprop(∃ v : etcdserverpb.LeaseGrantRequest, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H
```
### New model
```lean
def pbLeaseGrantRequestT : ProtoMsgT GF := { pbLeaseGrantRequestU with }
-- Proof/go_etcd_io/etcd/client/v3/LeaseRequestCodec.lean:168
def pbLeaseGrantRequestU : ProtoMsg GF :=
  { pbLeaseGrantRequest with send := leaseGrantReqSendU, recv := leaseGrantReqRecvU,
                             recv_persistent := fun _ _ => by unfold leaseGrantReqRecvU; infer_instance,
                             recvOwn := leaseGrantReqRecvOwnU }
-- Proof/go_etcd_io/etcd/client/v3/LeaseRequestCodec.lean:156
def leaseGrantReqSendU (l : Loc) (m : w64 × w64) : IProp GF :=
  iprop(∃ c : LeaseGrantReqC, (pbLeaseGrantReqO (GF := GF)).ownC l c ∗ ⌜leaseGrantReqToM c = m ∧ c.uf = []⌝)
-- Proof/go_etcd_io/etcd/client/v3/LeaseRequestCodec.lean:160
def leaseGrantReqRecvU (l : Loc) (_ : w64 × w64) : IProp GF := iprop(⌜l ≠ null⌝)
-- Proof/go_etcd_io/etcd/client/v3/LeaseRequestCodec.lean:164
def leaseGrantReqRecvOwnU (l : Loc) (m : w64 × w64) : IProp GF :=
  iprop(∃ c : LeaseGrantReqC, (pbLeaseGrantReqO (GF := GF)).ownC l c ∗ ⌜leaseGrantReqToM c = m⌝)
```

## LeaseRevokeRequest
### Axiom (words unchanged)
```lean
-- Proof/go_etcd_io/etcd/client/v3/PerTypeLease.lean:557
axiom pbLeaseRevokeRequestT_reg :
    grpcReqModelOf GF etcdserverpb.LeaseRevokeRequest.ty = some (pbLeaseRevokeRequestT (GF := GF))
```
### Old model
```lean
def pbLeaseRevokeRequestT : ProtoMsgT GF := { pbLeaseRevokeRequest with }
-- Proof/go_etcd_io/etcd/client/v3/InvLease.lean:188
def pbLeaseRevokeRequest : ProtoMsg GF where
  ty := etcdserverpb.LeaseRevokeRequest.ty
  M := w64
  tree := leaseRevokeReqTree
  send inp m := iprop(∃ req : etcdserverpb.LeaseRevokeRequest, inp ↦ req ∗
    ⌜m = req.ID' ∧ req.unknownFields' = slice.nil⌝)
  wireLen _ := wireSlack
  recv r m := iprop(⌜r ≠ null⌝ ∗ structFieldRef etcdserverpb.LeaseRevokeRequest go!"ID" r ↦□ m ∗
    ∃ u : List w8, EtcdPb.pbUfRo etcdserverpb.LeaseRevokeRequest r u)
  recv_persistent _ _ := inferInstance
  blank l := iprop(l ↦ (zero_val etcdserverpb.LeaseRevokeRequest))
  own l := iprop(∃ v : etcdserverpb.LeaseRevokeRequest, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H
```
### New model
```lean
def pbLeaseRevokeRequestT : ProtoMsgT GF := { pbLeaseRevokeRequestU with }
-- Proof/go_etcd_io/etcd/client/v3/LeaseRequestCodec.lean:289
def pbLeaseRevokeRequestU : ProtoMsg GF :=
  { pbLeaseRevokeRequest with send := leaseRevokeReqSendU, recv := leaseRevokeReqRecvU,
                              recv_persistent := fun l m => leaseRevokeReqRecvU_persistent l m }
-- Proof/go_etcd_io/etcd/client/v3/LeaseRequestCodec.lean:277
def leaseRevokeReqSendU (l : Loc) (m : w64) : IProp GF :=
  iprop(∃ c : LeaseRevokeReqC, (pbLeaseRevokeReqO (GF := GF)).ownC l c ∗ ⌜leaseRevokeReqToM c = m ∧ c.uf = []⌝)
-- Proof/go_etcd_io/etcd/client/v3/LeaseRequestCodec.lean:281
def leaseRevokeReqRecvU (l : Loc) (m : w64) : IProp GF :=
  iprop(∃ c : LeaseRevokeReqC, (pbLeaseRevokeReqC (GF := GF)).data.roC l c ∗ ⌜leaseRevokeReqToM c = m⌝)
```

## AuthEnableRequest
### Axiom (words unchanged)
```lean
-- Proof/go_etcd_io/etcd/client/v3/PerTypeAuth.lean:678
axiom pbAuthEnableRequestT_reg :
    grpcReqModelOf GF etcdserverpb.AuthEnableRequest.ty = some (pbAuthEnableRequestT (GF := GF))
```
### Old model
```lean
def pbAuthEnableRequestT : ProtoMsgT GF := { pbAuthEnableRequest with }
-- Proof/go_etcd_io/etcd/client/v3/InvAuthConn.lean:229
def pbAuthEnableRequest : ProtoMsg GF where
  ty := etcdserverpb.AuthEnableRequest.ty
  M := Unit
  tree := authEnableReqTree
  send inp _ := iprop(∃ req : etcdserverpb.AuthEnableRequest, inp ↦ req ∗
    ⌜req.unknownFields' = slice.nil⌝)
  wireLen _ := wireSlack
  recv r _ := iprop(⌜r ≠ null⌝ ∗ ∃ (u : List w8) (us : GoSlice),
    r.[etcdserverpb.AuthEnableRequest, go!"unknownFields"] ↦□ us ∗ us ↦*□ u)
  recv_persistent _ _ := inferInstance
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthEnableRequest))
  own l := iprop(∃ v : etcdserverpb.AuthEnableRequest, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H
```
### New model
```lean
def pbAuthEnableRequestT : ProtoMsgT GF := { pbAuthEnableRequestU with }
-- Proof/go_etcd_io/etcd/client/v3/AuthMsgCodec.lean:158
def pbAuthEnableRequestU : ProtoMsg GF :=
  { pbAuthEnableRequest with send := authEnableReqSendU, recv := authEnableReqRecvU,
                             recv_persistent := fun l m => authEnableReqRecvU_persistent l m }
-- Proof/go_etcd_io/etcd/client/v3/AuthMsgCodec.lean:147
def authEnableReqSendU (l : Loc) (_ : Unit) : IProp GF :=
  iprop(∃ c : AuthEnableReqC, (pbAuthEnableReqO (GF := GF)).ownC l c ∗ ⌜c.uf = []⌝)
-- Proof/go_etcd_io/etcd/client/v3/AuthMsgCodec.lean:150
def authEnableReqRecvU (l : Loc) (_ : Unit) : IProp GF :=
  iprop(∃ c : AuthEnableReqC, (pbAuthEnableReqC (GF := GF)).data.roC l c)
```

## AuthUserAddRequest
### Axiom (words unchanged)
```lean
-- Proof/go_etcd_io/etcd/client/v3/PerTypeAuth.lean:656
axiom pbAuthUserAddRequestT_reg :
    grpcReqModelOf GF etcdserverpb.AuthUserAddRequest.ty = some (pbAuthUserAddRequestT (GF := GF))
```
### Old model
```lean
def pbAuthUserAddRequestT : ProtoMsgT GF := { pbAuthUserAddRequest with }
-- Proof/go_etcd_io/etcd/client/v3/InvAuthConn.lean:164
def pbAuthUserAddRequest : ProtoMsg GF where
  ty := etcdserverpb.AuthUserAddRequest.ty
  M := UserAddW
  tree := userAddReqTree
  send inp m := iprop(∃ req : etcdserverpb.AuthUserAddRequest, inp ↦ req ∗
    ⌜req.Name' = m.name ∧ req.Password' = m.pw ∧ req.HashedPassword' = [] ∧
      req.unknownFields' = slice.nil⌝ ∗
    userOptsFalse req.Options')
  wireLen m := m.name.length + m.pw.length + wireSlack
  recv r m := iprop(⌜r ≠ null⌝ ∗ structFieldRef etcdserverpb.AuthUserAddRequest go!"Name" r ↦□ m.name ∗
    (∃ u : List w8, EtcdPb.pbUfRo etcdserverpb.AuthUserAddRequest r u) ∗
    ∃ o : Loc, structFieldRef etcdserverpb.AuthUserAddRequest go!"Options" r ↦□ o ∗ userOptsFalse o)
  recv_persistent _ _ := inferInstance
  recvOwn r m := iprop(structFieldRef etcdserverpb.AuthUserAddRequest go!"Password" r ↦ m.pw ∗
    structFieldRef etcdserverpb.AuthUserAddRequest go!"HashedPassword" r ↦ ([] : GoString))
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthUserAddRequest))
  own l := iprop(∃ v : etcdserverpb.AuthUserAddRequest, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H
```
### New model
```lean
def pbAuthUserAddRequestT : ProtoMsgT GF := { pbAuthUserAddRequestU with }
-- Proof/go_etcd_io/etcd/client/v3/AuthUserAddCodec.lean:136
def pbAuthUserAddRequestU : ProtoMsg GF :=
  { pbAuthUserAddRequest with send := authUserAddReqSendU, recv := authUserAddReqRecvU,
                              recv_persistent := fun _ _ => by unfold authUserAddReqRecvU; infer_instance,
                              recvOwn := authUserAddReqRecvOwnU }
-- Proof/go_etcd_io/etcd/client/v3/AuthUserAddCodec.lean:121
def authUserAddReqSendU (l : Loc) (m : UserAddW) : IProp GF :=
  iprop(∃ c : AuthUserAddReqC, (pbAuthUserAddReqO (GF := GF)).ownC l c ∗
    ⌜authUserAddReqToM c = m ∧ c.uf = [] ∧ userAddReqOk c ∧ (∀ o, c.options = some o → o.uf = [])⌝)
-- Proof/go_etcd_io/etcd/client/v3/AuthUserAddCodec.lean:126
def authUserAddReqRecvU (l : Loc) (_ : UserAddW) : IProp GF := iprop(⌜l ≠ null⌝)
-- Proof/go_etcd_io/etcd/client/v3/AuthUserAddCodec.lean:131
def authUserAddReqRecvOwnU (l : Loc) (m : UserAddW) : IProp GF :=
  iprop(∃ c : AuthUserAddReqC, (pbAuthUserAddReqO (GF := GF)).ownC l c ∗
    ⌜authUserAddReqToM c = m ∧ userAddReqOk c⌝)
```

## AuthUserGrantRoleRequest
### Axiom (words unchanged)
```lean
-- Proof/go_etcd_io/etcd/client/v3/PerTypeAuth.lean:661
axiom pbAuthUserGrantRoleRequestT_reg :
    grpcReqModelOf GF etcdserverpb.AuthUserGrantRoleRequest.ty =
      some (pbAuthUserGrantRoleRequestT (GF := GF))
```
### Old model
```lean
def pbAuthUserGrantRoleRequestT : ProtoMsgT GF := { pbAuthUserGrantRoleRequest with }
-- Proof/go_etcd_io/etcd/client/v3/InvAuthConn.lean:184
def pbAuthUserGrantRoleRequest : ProtoMsg GF where
  ty := etcdserverpb.AuthUserGrantRoleRequest.ty
  M := GoString × GoString
  tree := userGrantRoleReqTree
  send inp m := iprop(∃ req : etcdserverpb.AuthUserGrantRoleRequest, inp ↦ req ∗
    ⌜req.User' = m.1 ∧ req.Role' = m.2 ∧ req.unknownFields' = slice.nil⌝)
  wireLen m := m.1.length + m.2.length + wireSlack
  recv r m := iprop(auth.userGrantRoleReqIs r m.1 m.2 ∗ ∃ u : List w8, EtcdPb.pbUfRo etcdserverpb.AuthUserGrantRoleRequest r u)
  recv_persistent _ _ := inferInstance
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthUserGrantRoleRequest))
  own l := iprop(∃ v : etcdserverpb.AuthUserGrantRoleRequest, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H
```
### New model
```lean
def pbAuthUserGrantRoleRequestT : ProtoMsgT GF := { pbAuthUserGrantRoleRequestU with }
-- Proof/go_etcd_io/etcd/client/v3/AuthMsgCodec.lean:259
def pbAuthUserGrantRoleRequestU : ProtoMsg GF :=
  { pbAuthUserGrantRoleRequest with send := authUserGrantRoleReqSendU, recv := authUserGrantRoleReqRecvU,
                                    recv_persistent := fun l m => authUserGrantRoleReqRecvU_persistent l m }
-- Proof/go_etcd_io/etcd/client/v3/AuthMsgCodec.lean:246
def authUserGrantRoleReqSendU (l : Loc) (m : GoString × GoString) : IProp GF :=
  iprop(∃ c : AuthUserGrantRoleReqC, (pbAuthUserGrantRoleReqO (GF := GF)).ownC l c ∗
    ⌜authUserGrantRoleReqToM c = m ∧ c.uf = []⌝)
-- Proof/go_etcd_io/etcd/client/v3/AuthMsgCodec.lean:250
def authUserGrantRoleReqRecvU (l : Loc) (m : GoString × GoString) : IProp GF :=
  iprop(∃ c : AuthUserGrantRoleReqC, (pbAuthUserGrantRoleReqC (GF := GF)).data.roC l c ∗
    ⌜authUserGrantRoleReqToM c = m⌝)
```

## AuthRoleAddRequest
### Axiom (words unchanged)
```lean
-- Proof/go_etcd_io/etcd/client/v3/PerTypeAuth.lean:667
axiom pbAuthRoleAddRequestT_reg :
    grpcReqModelOf GF etcdserverpb.AuthRoleAddRequest.ty = some (pbAuthRoleAddRequestT (GF := GF))
```
### Old model
```lean
def pbAuthRoleAddRequestT : ProtoMsgT GF := { pbAuthRoleAddRequest with }
-- Proof/go_etcd_io/etcd/client/v3/InvAuthConn.lean:198
def pbAuthRoleAddRequest : ProtoMsg GF where
  ty := etcdserverpb.AuthRoleAddRequest.ty
  M := GoString
  tree := roleAddReqTree
  send inp m := iprop(∃ req : etcdserverpb.AuthRoleAddRequest, inp ↦ req ∗
    ⌜req.Name' = m ∧ req.unknownFields' = slice.nil⌝)
  wireLen m := m.length + wireSlack
  recv r m := iprop(auth.roleAddReqIs r m ∗ ∃ u : List w8, EtcdPb.pbUfRo etcdserverpb.AuthRoleAddRequest r u)
  recv_persistent _ _ := inferInstance
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthRoleAddRequest))
  own l := iprop(∃ v : etcdserverpb.AuthRoleAddRequest, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H
```
### New model
```lean
def pbAuthRoleAddRequestT : ProtoMsgT GF := { pbAuthRoleAddRequestU with }
-- Proof/go_etcd_io/etcd/client/v3/AuthMsgCodec.lean:376
def pbAuthRoleAddRequestU : ProtoMsg GF :=
  { pbAuthRoleAddRequest with send := authRoleAddReqSendU, recv := authRoleAddReqRecvU,
                              recv_persistent := fun l m => authRoleAddReqRecvU_persistent l m }
-- Proof/go_etcd_io/etcd/client/v3/AuthMsgCodec.lean:365
def authRoleAddReqSendU (l : Loc) (m : GoString) : IProp GF :=
  iprop(∃ c : AuthRoleAddReqC, (pbAuthRoleAddReqO (GF := GF)).ownC l c ∗ ⌜authRoleAddReqToM c = m ∧ c.uf = []⌝)
-- Proof/go_etcd_io/etcd/client/v3/AuthMsgCodec.lean:368
def authRoleAddReqRecvU (l : Loc) (m : GoString) : IProp GF :=
  iprop(∃ c : AuthRoleAddReqC, (pbAuthRoleAddReqC (GF := GF)).data.roC l c ∗ ⌜authRoleAddReqToM c = m⌝)
```

## AuthRoleGrantPermissionRequest
### Axiom (words unchanged)
```lean
-- Proof/go_etcd_io/etcd/client/v3/PerTypeAuth.lean:672
axiom pbAuthRoleGrantPermissionRequestT_reg :
    grpcReqModelOf GF etcdserverpb.AuthRoleGrantPermissionRequest.ty =
      some (pbAuthRoleGrantPermissionRequestT (GF := GF))
```
### Old model
```lean
def pbAuthRoleGrantPermissionRequestT : ProtoMsgT GF := { pbAuthRoleGrantPermissionRequest with }
-- Proof/go_etcd_io/etcd/client/v3/InvAuthConn.lean:213
def pbAuthRoleGrantPermissionRequest : ProtoMsg GF where
  ty := etcdserverpb.AuthRoleGrantPermissionRequest.ty
  M := GoString × auth.PermW
  tree := roleGrantPermissionReqTree
  send inp m := iprop(∃ req : etcdserverpb.AuthRoleGrantPermissionRequest, inp ↦ req ∗
    ⌜req.Name' = m.1 ∧ req.unknownFields' = slice.nil⌝ ∗ auth.ownPermW req.Perm' m.2)
  wireLen m := m.1.length + m.2.key.length + m.2.rangeEnd.length + wireSlack
  recv r m := iprop(auth.roleGrantPermissionReqIs r m.1 (some m.2) ∗ ∃ u : List w8, EtcdPb.pbUfRo etcdserverpb.AuthRoleGrantPermissionRequest r u)
  recv_persistent _ _ := inferInstance
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthRoleGrantPermissionRequest))
  own l := iprop(∃ v : etcdserverpb.AuthRoleGrantPermissionRequest, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H
```
### New model
```lean
def pbAuthRoleGrantPermissionRequestT : ProtoMsgT GF := { pbAuthRoleGrantPermissionRequestU with }
-- Proof/go_etcd_io/etcd/client/v3/AuthGrantPermCodec.lean:137
def pbAuthRoleGrantPermissionRequestU : ProtoMsg GF :=
  { pbAuthRoleGrantPermissionRequest with
    send := authRoleGrantPermissionReqSendU, recv := authRoleGrantPermissionReqRecvU,
    recv_persistent := fun l m => authRoleGrantPermissionReqRecvU_persistent l m }
-- Proof/go_etcd_io/etcd/client/v3/AuthGrantPermCodec.lean:123
def authRoleGrantPermissionReqSendU (l : Loc) (m : GoString × auth.PermW) : IProp GF :=
  iprop(∃ c : AuthRoleGrantPermissionReqC, (pbAuthRoleGrantPermissionReqO (GF := GF)).ownC l c ∗
    ⌜authRoleGrantPermissionReqToM c = m ∧ c.uf = [] ∧ grPermReqOk c ∧ (∀ p, c.perm = some p → p.uf = [])⌝)
-- Proof/go_etcd_io/etcd/client/v3/AuthGrantPermCodec.lean:128
def authRoleGrantPermissionReqRecvU (l : Loc) (m : GoString × auth.PermW) : IProp GF :=
  iprop(∃ c : AuthRoleGrantPermissionReqC, (pbAuthRoleGrantPermissionReqC (GF := GF)).data.roC l c ∗
    ⌜authRoleGrantPermissionReqToM c = m ∧ grPermReqOk c⌝)
```
