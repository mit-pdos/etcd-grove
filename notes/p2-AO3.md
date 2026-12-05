# #84 part 2 AO3: the auth-on table `etcdSvcOn` (2026-12-05)

Branch `p2-AO3/2026-12-05`, off `p2-serve/2026-12-04` at f0338d5adb (AO2 done but `LeaseTimeToLive`). Not landed;
an independent axiom review of the switch comes first. Prepared at coordinator's request (AO3 brief); `notes/p2-AO.md`
has AO2 (the entries, both directions per entry).

**Interim (b), 2026-12-05** (after the review refuted `df11a127bb`, `notes/axiom-review/p2-AO3.md`; coordinator's
choice): `/etcdserverpb.Auth/Authenticate` at auth on is routed to `etcdSvcRest`, as `LeaseTimeToLive` is, so
`etcdSvcOn` defines **14 entries** (13 unary, `Watch`) and **2 names go to `etcdSvcRest`** (no law):
* `Lease/LeaseTimeToLive`: its reply's keys await coordinator-E (#84 7441759406);
* `Auth/Authenticate`: AO2's entry allowed every error with no content, and clientv3's `getToken` turns
  `ErrAuthNotEnabled` into a successful `New`, so a fake server answering it met the entry while `New_user_dist`'s
  post (`passwordChecked`/`enabledVerdict` at `Γ.au mid`) was false (`examples/axiomcx/authnotenabled`). An entry
  that carries `CheckPassword`'s verdict needs the member's `Authenticate` spec to carry it first: three `Spec/`
  changes, drafted in the review note as the follow-up (a). Over the lawless `etcdSvcRest` no program can meet an
  `Authenticate` entry, so `New_user_dist` is again an axiom over an undefined entry, its status before AO3.

The entry `authon.etcdAuthenticateSpecV` and its lemmas (`_M`, `_D`, `Serve_dist.authnPos.law`) stay in
`SvcOnDefs.lean`/`AuthOnAuthn.lean`, unused by the table, for (a). The text below describes `df11a127bb`; where it
says fifteen entries, read fourteen with `Authenticate` routed as above.

## What changed (the trusted text a reviewer must read)

1. **`etcdSvc`'s auth-on arm**: `etcdSvcRest Γ mid name` → `etcdSvcOn Γ mid name` (`S2Interim.lean`). The auth-off
   arm is unchanged (no Auth entry in it).
2. **`etcdSvcOn Γ mid`** (new, `S2Interim.lean`): the fifteen AO2 entries, every unary one flagged `nr = false`;
   `/etcdserverpb.Lease/LeaseTimeToLive` still `etcdSvcRest Γ mid`'s (its reply's keys await coordinator-E, #84
   7441759406, and `Lease_TimeToLiveOn_dist` promises an answer, so the name may not be `none`); every other name
   `none`. `authon.etcdWatchSvcOn Γ mid` is the Watch stream. `Authenticate` is registered without metadata
   (`isGrpcRpc`), so its entry is `etcdAuthenticateSpecV Γ` at any metadata with every error allowed (`GrpcSpec.md`'s
   text, written out: `GrpcSpec.md` would name the heap-holding `ProtoMsg`s).
3. **The wire parts** the new entries need (`S2Interim.lean`): `LeaseRevoke`'s and the six Auth methods' (the
   `pb….wire` parts spelled out at their GF-free trees, as the lease wires are: the `ProtoMsg`s are declared under
   `HeapGS`).
4. **The entries and their vocabulary moved, texts unchanged**, from the `AuthOn*.lean` files (AO2) into
   `SvcOnDefs.lean` (new), declared over `GooseGlobalGS` instead of `HeapGS` (heap-free), below `S2Interim.lean`
   (which imports it). The `AuthOn*.lean` files keep their proofs (each moved block left a one-line marker).
   `DistView` moved from `S2Interim.lean` to `DistViewDef.lean` (unchanged), below both. Names unchanged, so every
   importer still resolves them through `S2Interim`.
5. `etcdSvcRest`'s docstring, `etcdSvc`'s and the file header describe the new state; `etc/heapfree-roots.txt`
   gains `etcdSvcOn` and `authon.etcdWatchSvcOn` as roots.

No `Spec/` file, axiom statement or `sorry` changed. The full VM build passes with the switch (no existing proof
relied on `etcdSvcRest` for an auth-on name: none unfolds `etcdSvc` at auth on), heapfree passes, gates-p2 passes.

### `etcdSvc` and `etcdSvcRest`, before

```lean
/-- **The entries of etcd's table that no law describes** (interim, axiomatized; heap-free, the same on
every machine). `etcdSvc` takes every entry of an auth-on view from it (since #84 part 2 W (c),
2026-12-05, an auth-off view's are defined: KV, lease, `Watch`, and no other method). It has no law: no proof learns an entry of it, so nothing calls such a method through grpc's
`Invoke` (`isGrpcRpcMd` needs the entry) or opens such a stream, and a server serves it through
`Server.Serve` only by registering no method under its names (`grpcServes`: every call there gets
`Unimplemented`). The cross-machine axioms of those methods (`Lease_*_dist`, `Watch_dist`, `Auth_*_dist`,
the `*On_dist` KV ones) are their contracts; `Serve_dist` is the only server of these entries. A table is
data, so the axiom is consistent (`GrpcSvc` is inhabited). Retired entry by entry as each method's view
spec is written (`notes/etcdsvc-b.md`). -/
axiom etcdSvcRest [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [GoGlobalContext]
    [GoLocalContext] [go.Semantics] [go_etcd_io.etcd.client.v3.Assumptions]
    {GF : BundledGFunctors} [GooseGlobalGS .hasLC GF]
    (Γ : DistView) (mid : w64) : GrpcSvc GF

/-- **etcd's service table for the member `mid` of the cluster view `Γ`** (heap-free: every machine
holds the same table). With auth off (`Γ.auth = false`), etcd's KV methods are `etcdKvSvc Γ.kv`'s: the
view specs at the cluster's KV names, flagged as never refusing; its lease methods `etcdLeaseSvc`'s at
the member's lessor (#84 part 2, L); its `Watch` stream `etcdWatchSvc Γ.kv mid`'s (#84 part 2, W (c),
2026-12-05); and every other method has no entry (`none`: a server serves it by registering nothing
under its name, every call gets `Unimplemented`, and no client spec can call it). With auth on every
entry is `etcdSvcRest Γ mid`'s (no law).

What serving it claims (`Serve_dist`, `grpcServesEnt`): an auth-off member's KV handlers, through its
interceptors, meet the view specs (its in-process specs at names `kvCongr` to `Γ.kv`, `etcdPutSpecV_M`,
...) and never return a refusal (`grpcRunNRMd`): with auth off no auth refusal occurs, and the member is
a voter for its whole life (`ServeDist.lean`; `notes/etcdsvc-b.md`).

The guard `Γ.auth = false` is interim: there are no auth modes (one KV model, `nomode` N1-N4); once the
KV view specs are single (N4) the guard goes and auth-on members serve the same entries. -/
def etcdSvc (Γ : DistView) (mid : w64) : GrpcSvc GF := fun name =>
  if Γ.auth = false then
    (etcdKvSvc (GF := GF) Γ.kv name <|> etcdLeaseSvc (GF := GF) (Γ.ls mid) Γ.kv.lm name <|>
      etcdWatchSvc (GF := GF) Γ.kv mid name)
  else etcdSvcRest Γ mid name
```

### After (`etcdSvcRest`, the Watch stream, `etcdSvcOn`, `etcdSvc`)

```lean
/-- **The entries of etcd's table that no law describes** (interim, axiomatized; heap-free, the same on
every machine). `etcdSvc` takes two entries of an auth-on view from it, `Lease/LeaseTimeToLive` and
`Auth/Authenticate` (`etcdSvcOn`; since #84 part 2 AO3, 2026-12-05, an auth-on view's other entries are defined, until then all were this axiom's; since W (c),
2026-12-05, an auth-off view's are defined: KV, lease, `Watch`, and no other method). It has no law: no proof learns an entry of it, so nothing calls such a method through grpc's
`Invoke` (`isGrpcRpcMd` needs the entry) or opens such a stream, and a server serves it through
`Server.Serve` only by registering no method under its names (`grpcServes`: every call there gets
`Unimplemented`). The cross-machine axioms of those methods (`Lease_*_dist`, `Watch_dist`, `Auth_*_dist`,
the `*On_dist` KV ones) are their contracts; `Serve_dist` is the only server of these entries. A table is
data, so the axiom is consistent (`GrpcSvc` is inhabited). Retired entry by entry as each method's view
spec is written (`notes/etcdsvc-b.md`). -/
axiom etcdSvcRest [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [GoGlobalContext]
    [GoLocalContext] [go.Semantics] [go_etcd_io.etcd.client.v3.Assumptions]
    {GF : BundledGFunctors} [GooseGlobalGS .hasLC GF]
    (Γ : DistView) (mid : w64) : GrpcSvc GF

/-- **etcd's `Watch` stream at an auth-on view**: `/etcdserverpb.Watch/Watch` at the watch messages' wire parts,
requests `watchUpVOn`, responses `etcdWatchDnVOn`, clients' fact `etcdWatchSpecVOn`; no other method. -/
def authon.etcdWatchSvcOn (Γ : DistView) (mid : w64) : GrpcSvc GF := fun name =>
  if name = go!"/etcdserverpb.Watch/Watch" then
    some (.stream ⟨watchReqWire, watchRespWire, authon.watchUpVOn Γ mid, authon.etcdWatchDnVOn Γ mid,
      authon.etcdWatchSpecVOn Γ mid⟩)
  else none

/-- **etcd's table at the member `mid` of an auth-on view `Γ`** (#84 part 2 AO3; heap-free; `notes/p2-AO3.md`): the
fourteen of the fifteen entries written in AO2 (`SvcOnDefs.lean`, each proved both ways in `AuthOn*.lean`), every unary one flagged
as possibly refusing (`nr = false`: an auth-on member refuses a call its check rejects), at its messages' wire parts:

* `KV`: `Put`, `Range`, `DeleteRange`, `Txn` (`authon.etcdPutSpecVOn Γ`, `etcdRangeSpecVOn Γ mid`,
  `etcdDeleteSpecVOn Γ`, `etcdTxnSpecVOn Γ mid`);
* `Lease`: `LeaseGrant`, `LeaseRevoke`, `LeaseLeases` (`etcdLeaseGrantSpecVOn Γ mid`, `etcdLeaseRevokeSpecVOn Γ mid`,
  `etcdLeaseLeasesSpecVOn Γ mid`);
* `Watch` (`etcdWatchSvcOn Γ mid`, a stream);
* `Auth`: `UserAdd`, `UserGrantRole`, `RoleAdd`, `RoleGrantPermission`, `AuthEnable` (`etcdUserAddSpecV Γ`, ...).

Two methods stay `etcdSvcRest Γ mid`'s (no law), since their axioms promise an answer and a `none` name may carry no
promise:
* `Lease/LeaseTimeToLive`, until the decision on its reply's keys (#84 7441759406; `Lease_TimeToLiveOn_dist`);
* `Auth/Authenticate` (`New_user_dist`), until its member spec carries `CheckPassword`'s verdict. AO2's entry
  (`authon.etcdAuthenticateSpecV`, every error allowed with no content) was refuted
  (`notes/axiom-review/p2-AO3.md`): clientv3's `getToken` turns `ErrAuthNotEnabled` into a successful `New`, so a
  fake server answering it met the entry while `New_user_dist`'s post (`passwordChecked`/`enabledVerdict` at
  `Γ.au mid`) was false. The entry and its lemmas stay in `SvcOnDefs.lean`/`AuthOnAuthn.lean`, unused, for the
  `Spec/` change that would let it carry that verdict.

Every other name has no entry. -/
def etcdSvcOn (Γ : DistView) (mid : w64) : GrpcSvc GF := fun name =>
  if name = go!"/etcdserverpb.KV/Put" then
    some (.unary ⟨client.putReqWire, client.putRespWire, authon.etcdPutSpecVOn Γ, false⟩)
  else if name = go!"/etcdserverpb.KV/Range" then
    some (.unary ⟨client.rangeReqWire, client.rangeRespWire, authon.etcdRangeSpecVOn Γ mid, false⟩)
  else if name = go!"/etcdserverpb.KV/DeleteRange" then
    some (.unary ⟨client.delReqWire, client.delRespWire, authon.etcdDeleteSpecVOn Γ, false⟩)
  else if name = go!"/etcdserverpb.KV/Txn" then
    some (.unary ⟨client.txnReqWire, client.txnRespWire, authon.etcdTxnSpecVOn Γ mid, false⟩)
  else if name = go!"/etcdserverpb.Lease/LeaseGrant" then
    some (.unary ⟨leaseGrantReqWire, leaseGrantRespWire, authon.etcdLeaseGrantSpecVOn Γ mid, false⟩)
  else if name = go!"/etcdserverpb.Lease/LeaseRevoke" then
    some (.unary ⟨leaseRevokeReqWire, leaseRevokeRespWire, authon.etcdLeaseRevokeSpecVOn Γ mid, false⟩)
  else if name = go!"/etcdserverpb.Lease/LeaseLeases" then
    some (.unary ⟨leaseLeasesReqWire, leaseLeasesRespWire, authon.etcdLeaseLeasesSpecVOn Γ mid, false⟩)
  else if name = go!"/etcdserverpb.Lease/LeaseTimeToLive" then
    etcdSvcRest Γ mid name
  else if name = go!"/etcdserverpb.Watch/Watch" then
    authon.etcdWatchSvcOn Γ mid name
  else if name = go!"/etcdserverpb.Auth/Authenticate" then
    etcdSvcRest Γ mid name
  else if name = go!"/etcdserverpb.Auth/UserAdd" then
    some (.unary ⟨userAddReqWire, authEmptyRespWire go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddResponse.ty,
      authon.etcdUserAddSpecV Γ, false⟩)
  else if name = go!"/etcdserverpb.Auth/UserGrantRole" then
    some (.unary ⟨userGrantRoleReqWire, authEmptyRespWire go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserGrantRoleResponse.ty,
      authon.etcdUserGrantRoleSpecV Γ, false⟩)
  else if name = go!"/etcdserverpb.Auth/RoleAdd" then
    some (.unary ⟨roleAddReqWire, authEmptyRespWire go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleAddResponse.ty,
      authon.etcdRoleAddSpecV Γ, false⟩)
  else if name = go!"/etcdserverpb.Auth/RoleGrantPermission" then
    some (.unary ⟨roleGrantPermissionReqWire,
      authEmptyRespWire go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionResponse.ty,
      authon.etcdRoleGrantPermissionSpecV Γ, false⟩)
  else if name = go!"/etcdserverpb.Auth/AuthEnable" then
    some (.unary ⟨authEnableReqWire, authEmptyRespWire go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableResponse.ty,
      authon.etcdAuthEnableSpecV Γ, false⟩)
  else none

/-- **etcd's service table for the member `mid` of the cluster view `Γ`** (heap-free: every machine
holds the same table). With auth off (`Γ.auth = false`), etcd's KV methods are `etcdKvSvc Γ.kv`'s: the
view specs at the cluster's KV names, flagged as never refusing; its lease methods `etcdLeaseSvc`'s at
the member's lessor (#84 part 2, L); its `Watch` stream `etcdWatchSvc Γ.kv mid`'s (#84 part 2, W (c),
2026-12-05); and every other method has no entry (`none`: a server serves it by registering nothing
under its name, every call gets `Unimplemented`, and no client spec can call it). With auth on (#84 part 2
AO3, 2026-12-05) its entries are `etcdSvcOn Γ mid`'s: fourteen auth-on entries, possibly refusing, `LeaseTimeToLive`
and `Authenticate` still `etcdSvcRest Γ mid`'s (no law), every other method none. Until AO3 every auth-on entry was `etcdSvcRest`'s.

What serving it claims (`Serve_dist`, `grpcServesEnt`): an auth-off member's KV handlers, through its
interceptors, meet the view specs (its in-process specs at names `kvCongr` to `Γ.kv`, `etcdPutSpecV_M`,
...) and never return a refusal (`grpcRunNRMd`): with auth off no auth refusal occurs, and the member is
a voter for its whole life (`ServeDist.lean`; `notes/etcdsvc-b.md`).

The guard `Γ.auth = false` is interim: there are no auth modes (one KV model, `nomode` N1-N4); once the
KV view specs are single (N4) the guard goes and auth-on members serve the same entries. -/
def etcdSvc (Γ : DistView) (mid : w64) : GrpcSvc GF := fun name =>
  if Γ.auth = false then
    (etcdKvSvc (GF := GF) Γ.kv name <|> etcdLeaseSvc (GF := GF) (Γ.ls mid) Γ.kv.lm name <|>
      etcdWatchSvc (GF := GF) Γ.kv mid name)
  else etcdSvcOn Γ mid name
```

### The new wire parts

```lean
/-- A `LeaseRevokeRequest`'s wire part (`pbLeaseRevokeRequest.wire`; #84 part 2 AO3, the auth-on table). -/
abbrev leaseRevokeReqWire : ProtoWire :=
  ⟨etcdserverpb.LeaseRevokeRequest.ty, w64, EtcdGrove.leaseRevokeReqTree, inferInstance⟩
/-- A `LeaseRevokeResponse`'s wire part (`pbLeaseRevokeResponse.wire`; AO3). -/
abbrev leaseRevokeRespWire : ProtoWire :=
  ⟨etcdserverpb.LeaseRevokeResponse.ty, LeaseRevokeRespM, EtcdGrove.leaseRevokeRespTree, inferInstance⟩

section authwire
variable [GooseExts] [go_gctx : GoGlobalContext]
open go_etcd_io.etcd.api.v3

/-- An `AuthenticateRequest`'s wire part (`pbAuthenticateRequest.wire`; with the response's, unused by `etcdSvcOn` while
`Authenticate` is `etcdSvcRest`'s, kept for its entry). -/
abbrev authenticateReqWire : ProtoWire :=
  ⟨etcdserverpb.AuthenticateRequest.ty, GoString × GoString, EtcdGrove.authenticateReqTree, inferInstance⟩
/-- An `AuthenticateResponse`'s wire part (`pbAuthenticateResponse.wire`). -/
abbrev authenticateRespWire : ProtoWire :=
  ⟨etcdserverpb.AuthenticateResponse.ty, GoString, EtcdGrove.authenticateRepTree, inferInstance⟩
/-- An `AuthUserAddRequest`'s wire part (`pbAuthUserAddRequest.wire`). -/
abbrev userAddReqWire : ProtoWire :=
  ⟨etcdserverpb.AuthUserAddRequest.ty, UserAddW, EtcdGrove.userAddReqTree, inferInstance⟩
/-- An `AuthUserGrantRoleRequest`'s wire part (`pbAuthUserGrantRoleRequest.wire`). -/
abbrev userGrantRoleReqWire : ProtoWire :=
  ⟨etcdserverpb.AuthUserGrantRoleRequest.ty, GoString × GoString, EtcdGrove.userGrantRoleReqTree, inferInstance⟩
/-- An `AuthRoleAddRequest`'s wire part (`pbAuthRoleAddRequest.wire`). -/
abbrev roleAddReqWire : ProtoWire :=
  ⟨etcdserverpb.AuthRoleAddRequest.ty, GoString, EtcdGrove.roleAddReqTree, inferInstance⟩
/-- An `AuthRoleGrantPermissionRequest`'s wire part (`pbAuthRoleGrantPermissionRequest.wire`). -/
abbrev roleGrantPermissionReqWire : ProtoWire :=
  ⟨etcdserverpb.AuthRoleGrantPermissionRequest.ty, GoString × auth.PermW, EtcdGrove.roleGrantPermissionReqTree,
    inferInstance⟩
/-- An `AuthEnableRequest`'s wire part (`pbAuthEnableRequest.wire`). -/
abbrev authEnableReqWire : ProtoWire :=
  ⟨etcdserverpb.AuthEnableRequest.ty, Unit, EtcdGrove.authEnableReqTree, inferInstance⟩
/-- An empty auth response's wire part (`pbAuthUserAddResponse.wire`, ...: no field the client reads), at its
message type `ty`. -/
abbrev authEmptyRespWire (ty : go.GoType) : ProtoWire :=
  ⟨ty, Unit, EtcdGrove.emptyRepTree ty, inferInstance⟩

end authwire
```

### The entries and their vocabulary (`SvcOnDefs.lean`, every definition; instances and the one lemma omitted)

```lean
/-- **R1 at a member, restated** (C1's review, `notes/p2-AO.md` "R1 restated"; persistent): every token the
member's authority `γa` issued at an index `≥ 1` is bound by the requested log `γl`. A member fact, owed by
the serving member (M1 + M2, waiting on the N3 lead); the bridges take it as a hypothesis. -/
def R1At (γa : auth.AuthNames) (γl : GName) : IProp GF :=
  iprop(□ (∀ (t u : GoString), auth.tokIssued γa t u -∗ ⌜tokIdxPos t⌝ -∗ tokLogD γl t u))

/-- **A stamped header's user at the view** (persistent; see the file header): the empty user, or the call's
token is `token` and either the log binds it to the header's user, or it has the simple shape at index `0`
(`WithRoot`'s internal token: a member's own, which no client is given). -/
def hdrBindV (γl : GName) (tok : Option GoString) (hm : apply.HeaderModel) : IProp GF :=
  iprop(⌜hm.username = (zeroValDef : GoString)⌝ ∨ ∃ token : GoString, ⌜tok = some token⌝ ∗
    (⌜auth.tokShape token ∧ ¬ tokIdxPos token⌝ ∨ tokLogD γl token hm.username))

/-- **`histAu` at the view** (`ProposeOn.lean`'s text, the requested log's name `γl` in place of a member's
`ServerRaftNames`: `srvReqLogLb γ` is `monoListLbOwn γ.raft.log`, `histAu_eq_V`). -/
def histAuV (γl : GName) (γk : KVNames) (Gb : apply.HeaderModel → IProp GF) (rq₀ : apply.IRRModel)
    (Q : List auth.AuthState → IProp GF) : IProp GF :=
  iprop(□ AU <{ ∃∃ (hs : List auth.AuthState), authHistView γk hs }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
    <{ ∃ (hm : apply.HeaderModel) (L : List EntryModel) (e : EntryModel),
         Gb hm ∗ monoListLbOwn γl L ∗ monoListLbOwn γl (L ++ [e]) ∗
         ⌜apply.irrDecode e.data = some (apply.withHeader rq₀ hm) ∧ admStates γk L = hs ∧
          auth.adminOk (hs.getLastD srvAuthSt0)
            (some (auth.authInfoM (apply.principalOf (apply.withHeader rq₀ hm)))) ∧
          authDet (apply.withHeader rq₀ hm) (hs.getLastD srvAuthSt0) ∧
          admStates γk (L ++ [e]) =
            hs ++ [adminNext (apply.withHeader rq₀ hm) (hs.getLastD srvAuthSt0)]⌝ ∗
         authHistView γk (hs ++ [adminNext (apply.withHeader rq₀ hm) (hs.getLastD srvAuthSt0)]),
       COMM □ Q hs }>)

/-- **What an admin call's success tells the caller, at the view** (persistent; `v3rpc.adminReplied` at the
view's names: the requested log `γl` in place of the member's committed one, the publication dropped, the
header bound by `hdrBindV`). -/
def adminRepliedV (γl : GName) (γk : KVNames) (tok : Option GoString) (rq : apply.IRRModel)
    (Q : List auth.AuthState → IProp GF) : IProp GF :=
  iprop(∃ (hm : apply.HeaderModel) (L : List EntryModel),
    ⌜adminDoneM true γk (apply.withHeader rq hm) L⌝ ∗ monoListLbOwn γl L ∗ adminQh γk rq Q hm L ∗
    hdrBindV γl tok hm)

/-- **What a successful `UserAdd` of `name` tells the caller, at the view** (`v3rpc.userAddReplied`'s). -/
def userAddRepliedV (γl : GName) (γk : KVNames) (tok : Option GoString) (name : GoString)
    (Q : List auth.AuthState → IProp GF) : IProp GF :=
  iprop(∃ um : apply.UserAddModel, ⌜um.name = name ∧ um.noPassword = false ∧ um.pwSure⌝ ∗
    adminRepliedV γl γk tok (irrUserAdd um) Q)

/-- **A write's grant with C2's bound** (`writeGrantG`'s text, the requested log `γk.rlog` bounded at the
grant's prefix `L`: option (i), coordinator-E #84 7439488860). -/
def writeGrantGL (γk : KVNames) (Gb : apply.HeaderModel → IProp GF)
    (rq₀ : apply.IRRModel) (L₀ : List EntryModel) (σ : KVState) : IProp GF :=
  iprop(∃ (hm : apply.HeaderModel) (L : List EntryModel), Gb hm ∗
    authHistLb γk (admStates γk L) ∗ monoListLbOwn γk.rlog L ∗
    ⌜L₀ <+: L ∧ grantedAt γk (apply.withHeader rq₀ hm) L ∧
      kvStateOf (kvModel γk L) (kvLeases γk L) = σ ∧
      ∀ g, rqRevGrantId γk.lm rq₀ = some g →
        ∀ r ≤ σ.rev, ∀ kv ∈ (σ.at r).kvs, kv.lease ≠ W64 0 → kv.lease ≠ g⌝)

/-- **A write's reply grant at the view** (`v3rpc.writeGrantOn` at the view's names: the publication dropped, the
header bound by `hdrBindV`). -/
def writeGrantVOn (γl : GName) (γk : KVNames) (tok : Option GoString) (rq : apply.IRRModel) : IProp GF :=
  iprop(∃ (hm : apply.HeaderModel) (L : List EntryModel),
    ⌜grantedAt γk (apply.withHeader rq hm) L⌝ ∗ hdrBindV γl tok hm)

/-- **A `Put`'s reply at the view** (`putStOkV` without the revision's lower bound, which the auth-on member
does not give). -/
def putStOkVOn (o : OpFull) (Q : KVState → IProp GF) (m : PutRespM) : IProp GF :=
  iprop(∃ σ : KVState, Q σ ∗ ⌜m.hdr.revision = W64 ((σ.rev + 1 : Nat) : Int) ∧
    m.prev = (if o.base.prevKV then (σ.store.lookup o.key).map (KVRec.toKv o.key) else none) ∧
    kvRevFits (σ.rev + 1) ∧ kvLogOk σ ∧ kvLogOk (kvOpStep (.put o) σ)⌝)

/-- **The auth-on `KV/Put` entry of `Γ`** (`client.etcdPutSpecOnW` at the view; the update told C2's grant). -/
def etcdPutSpecVOn (Γ : DistView) :
    GrpcMd → OpFull → (PutRespM → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (o : OpFull) (Φ : PutRespM → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop((□ ∀ d, Ψe d) ∗ ∃ Q : KVState → IProp GF, ⌜o.leaseID = W64 0 ∨ Γ.kv.lm = .revocable⌝ ∗
      (∃ L₀ : List EntryModel, monoListLbOwn Γ.kv.rlog L₀ ∗
        kvAu1G Γ.kv (kvOpStep (.put o))
          (writeGrantGL Γ.kv (hdrBindV Γ.kv.rlog (auth.mdTokenOf md)) (irrPut o) L₀) Q) ∗
      ∀ m : PutRespM, putStOkVOn o Q m -∗
        writeGrantVOn Γ.kv.rlog Γ.kv (auth.mdTokenOf md) (irrPut o) -∗ Φ m)

/-- **The auth-on `KV/DeleteRange` entry of `Γ`** (`client.etcdDeleteSpecOnW` at the view; the update told
C2's grant). -/
def etcdDeleteSpecVOn (Γ : DistView) :
    GrpcMd → OpFull → (DelRespM → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (o : OpFull) (Φ : DelRespM → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop((□ ∀ d, Ψe d) ∗ ∃ Q : KVState → IProp GF,
      (∃ L₀ : List EntryModel, monoListLbOwn Γ.kv.rlog L₀ ∗
        kvAu1G Γ.kv (kvOpStep (.deleteRange o))
          (writeGrantGL Γ.kv (hdrBindV Γ.kv.rlog (auth.mdTokenOf md)) (irrDeleteRange o) L₀) Q) ∗
      ∀ m : DelRespM, delStOkV o Q m -∗
        writeGrantVOn Γ.kv.rlog Γ.kv (auth.mdTokenOf md) (irrDeleteRange o) -∗ Φ m)

/-- The member facts the write entries' server side takes (persistent). -/
abbrev memberWV (T : IProp GF) (Γ : DistView) (mid : w64) : IProp GF :=
  iprop(□ (T -∗ False) ∗ R1At (Γ.au mid) Γ.kv.rlog)

/-- **An auth info's user at the view** (`hdrBindV` at a header with the info's user; `v3rpc.infoBoundT` is
`v3rpc.hdrBoundT` there, `infoBoundT_eq`). -/
def infoBindV (γl : GName) (tok : Option GoString) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) :
    IProp GF :=
  hdrBindV γl tok ⟨W64 0, info.Username', W64 0⟩

/-- **A linearizable read's floor at the view, above the caller's `L₀`** (`authFloorD` without its published
bound, the requested log's name `Γ.kv.rlog` in place of a member's `ServerRaftNames`). -/
def authFloorV (Γ : DistView) (mid : w64) (L₀ : List EntryModel) (m : Nat) : IProp GF :=
  iprop(∃ (L : List EntryModel) (i : Nat), ⌜L₀ <+: L ∧ i ≤ m⌝ ∗
    monoListLbOwn Γ.kv.rlog L ∗ auth.authStateAt (Γ.au mid) i (kvAuth Γ.kv L) ∗
    □ (∀ (E' : CoPset) (j : Nat) (st : auth.AuthState), ⌜authTieReadMask ⊆ E' ∧ i ≤ j⌝ -∗
      auth.authStateAt (Γ.au mid) j st ={E'}=∗
      ∃ L' : List EntryModel, ⌜L₀ <+: L' ∧ st = kvAuth Γ.kv L'⌝ ∗ monoListLbOwn Γ.kv.rlog L'))

/-- **A read-only transaction's checks at the view** (`v3rpc.txnAuthed` at member `mid`'s auth slot, the info's user
bound by `infoBindV`, the floor above `L₀`). -/
def txnAuthedV (Γ : DistView) (mid : w64) (L₀ : List EntryModel) (tok : Option GoString) (t : TxnModel) :
    IProp GF :=
  iprop(∃ (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (m : Nat),
    txnClassFrom (.on (Γ.au mid)) m info t ∗ infoBindV Γ.kv.rlog tok info ∗
    auth.authPubLbM (.on (Γ.au mid)) m ∗
    (if txn.txnSerializable t then iprop(True) else authFloorV Γ mid L₀ m))

/-- **A transaction's auth facts at the view**: a read-only one's checks, a writing one's grant. -/
def txnAuthVOn (Γ : DistView) (mid : w64) (L₀ : List EntryModel) (tok : Option GoString) (t : TxnModel) :
    IProp GF :=
  if txn.txnReadonly t then txnAuthedV Γ mid L₀ tok t
  else iprop(∃ tw : txn.TxnModelW, ⌜tw.toModel = t⌝ ∗ writeGrantVOn Γ.kv.rlog Γ.kv tok (irrTxn tw))

/-- **A `Txn`'s reply at the view** (`txnStOkV` without the writing case's revision lower bound, which the
auth-on member does not give). -/
def txnStOkVOn (t : TxnModel) (Q : KVState → IProp GF) (m : TxnRespM) : IProp GF :=
  iprop(∃ σ : KVState,
    (if txn.txnReadonly t then
      (if txn.txnSerializable t then iprop(True) else iprop(□ Q σ)) else Q σ) ∗
    ⌜m.succeeded = (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs t).1 ∧
      opRespsRel false (t.branch m.succeeded)
        (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs t).2.2 m.resps ∧
      m.hdr.revision = W64 ((if txn.txnReadonly t then σ.rev else
        (σ.commit (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs t).2.1).rev : Nat) : Int) ∧
      kvRevFits σ.rev ∧ kvLogOk σ ∧
      (txn.txnReadonly t = false →
        kvLogOk (σ.commit (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs t).2.1))⌝)

/-- The told grant of a writing transaction at the view, for the header binding `Gb`. -/
def txnGrantGL (γk : KVNames) (Gb : apply.HeaderModel → IProp GF) (t : TxnModel) (L₀ : List EntryModel)
    (σ : KVState) : IProp GF :=
  iprop(∃ tw : txn.TxnModelW, ⌜tw.toModel = t⌝ ∗ writeGrantGL γk Gb (irrTxn tw) L₀ σ)

/-- **The auth-on `KV/Txn` entry of `Γ` at member `mid`** (`client.etcdTxnSpecOnW` at the view; one lower bound
`L₀` of the requested log for the write's C2 grant and the read's floor). -/
def etcdTxnSpecVOn (Γ : DistView) (mid : w64) :
    GrpcMd → TxnModel → (TxnRespM → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (t : TxnModel) (Φ : TxnRespM → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop((□ ∀ d, Ψe d) ∗ ⌜txn.txnReadonly t = true → txnModelIn t⌝ ∗
      ∃ (Q : KVState → IProp GF) (L₀ : List EntryModel), monoListLbOwn Γ.kv.rlog L₀ ∗
      (⌜txn.txnReadonly t = true ∧ Q = fun _ => iprop(True)⌝ ∨
        (⌜txn.txnReadonly t = true ∧ txn.txnSerializable t = false⌝ ∗ kvReadAu Γ.kv Q) ∨
        (⌜txn.txnReadonly t = false ∧ (txn.txnPlain t ∨ (Γ.kv.lm = .revocable ∧ txnPlainL t)) ∧
            txnNestOk t⌝ ∗
          kvAu1G Γ.kv (kvOpStep (.txn t)) (txnGrantGL Γ.kv (hdrBindV Γ.kv.rlog (auth.mdTokenOf md)) t L₀) Q)) ∗
      ∀ m : TxnRespM, txnStOkVOn t Q m -∗ txnAuthVOn Γ mid L₀ (auth.mdTokenOf md) t -∗ Φ m)

/-- **A range's permission at a committed requested prefix above `L₀`** (`readAuthedD`'s, at the check's user and
revision, `authInfoM info`, with the prefix's lower bound at the view's requested log). -/
def readPermV (Γ : DistView) (L₀ : List EntryModel) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (o : OpFull) : IProp GF :=
  iprop(∃ (e : GoString) (L : List EntryModel),
    ⌜L₀ <+: L ∧ apply.authEndOf o.base.rangeEnd e ∧
      auth.permitted (kvAuth Γ.kv L) (auth.authInfoM info) o.key e .read⌝ ∗
    monoListLbOwn Γ.kv.rlog L)

/-- **A range's check at the view** (`v3rpc.rangeAuthed` at member `mid`'s auth slot, the info's user bound by
`infoBindV`; a linearizable read's floor above `L₀` and its permission at a committed prefix above `L₀`). -/
def rangeAuthedV (Γ : DistView) (mid : w64) (L₀ : List EntryModel) (tok : Option GoString) (o : OpFull) :
    IProp GF :=
  iprop(∃ (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (m : Nat),
    apply.rangeClassFrom (.on (Γ.au mid)) m info o ∗ infoBindV Γ.kv.rlog tok info ∗
    auth.authPubLbM (.on (Γ.au mid)) m ∗
    (if o.base.serializable then iprop(True) else authFloorV Γ mid L₀ m ∗ readPermV Γ L₀ info o))

/-- **The auth-on `KV/Range` entry of `Γ` at member `mid`** (`client.etcdRangeSpecOnW` at the view; `L₀` a lower
bound of the requested log for the read's floor). -/
def etcdRangeSpecVOn (Γ : DistView) (mid : w64) :
    GrpcMd → OpFull → (RangeRespM → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (o : OpFull) (Φ : RangeRespM → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop((□ ∀ d, Ψe d) ∗ ∃ (Q : KVState → IProp GF) (L₀ : List EntryModel), monoListLbOwn Γ.kv.rlog L₀ ∗
      (⌜Q = fun _ => iprop(True)⌝ ∨ (⌜o.base.serializable = false⌝ ∗ kvReadAu Γ.kv Q)) ∗
      ∀ m : RangeRespM, rangeStOkV o Q m -∗ rangeAuthedV Γ mid L₀ (auth.mdTokenOf md) o -∗ Φ m)

/-- **A principal's user at the view** (persistent; `hdrBindV` without the empty user): the call's token is `token`,
and either the log binds it to `u`, or it has the simple shape at index `0` (a member's own internal token). -/
def principalBindV (γl : GName) (tok : Option GoString) (u : GoString) : IProp GF :=
  iprop(∃ token : GoString, ⌜tok = some token⌝ ∗
    (⌜auth.tokShape token ∧ ¬ tokIdxPos token⌝ ∨ tokLogD γl token u))

/-- **A passed lease check at the view** (`leaseCheckFrom` at `.on γa`, the principal bound by `principalBindV`). -/
def leaseCheckV (γa : auth.AuthNames) (γl : GName) (tok : Option GoString) (n : Nat)
    (K : go_etcd_io.etcd.server.v3.auth.AuthInfo → IProp GF) : IProp GF :=
  iprop(auth.enabledVerdictFrom (.on γa) n false ∨
    ∃ info : go_etcd_io.etcd.server.v3.auth.AuthInfo, principalBindV γl tok info.Username' ∗
      (auth.adminVerdictFrom (.on γa) n info GoInterface.nil ∨ K info))

/-- **The auth-on `Lease/LeaseLeases` entry of `Γ` at member `mid`** (`client.etcdLeaseLeasesSpecMdW` at the view). -/
def etcdLeaseLeasesSpecVOn (Γ : DistView) (mid : w64) :
    GrpcMd → Unit → (LeaseLeasesRespM → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (_ : Unit) (Φ : LeaseLeasesRespM → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop((□ ∀ d, Ψe d) ∗ ∃ n m : Nat, auth.authPubLbM (.on (Γ.au mid)) n ∗ lease.lessorLb (Γ.ls mid) m ∗
      ∀ r : LeaseLeasesRespM, ⌜r.ids.Nodup⌝ -∗
        (∃ i : Nat, ⌜m ≤ i⌝ ∗ lease.leaseIdsAt (Γ.ls mid) i r.ids ∗
          leaseCheckV (Γ.au mid) Γ.kv.rlog (auth.mdTokenOf md) n
            (fun info => iprop([∗list] id ∈ r.ids,
              leaseKeysVerdictFrom (.on (Γ.au mid)) n info (Γ.ls mid) i id .read))) -∗
        Φ r)

/-- **The auth-on `Lease/LeaseGrant` entry of `Γ` at member `mid`** (`client.etcdLeaseGrantSpecOnW` at the view;
the update told C2's grant at whichever id the member fixes). -/
def etcdLeaseGrantSpecVOn (Γ : DistView) (mid : w64) :
    GrpcMd → w64 × w64 → (LeaseGrantRespM → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (req : w64 × w64) (Φ : LeaseGrantRespM → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop((□ ∀ d, Ψe d) ∗ ⌜req.2 = W64 0⌝ ∗ ∃ n : Nat, auth.authPubLbM (.on (Γ.au mid)) n ∗
      ∃ (Q : w64 → KVState → IProp GF) (L₀ : List EntryModel), monoListLbOwn Γ.kv.rlog L₀ ∗
      (∀ id : w64, kvAu1G Γ.kv (kvOpStep (.leaseGrant id req.1))
        (writeGrantGL Γ.kv (hdrBindV Γ.kv.rlog (auth.mdTokenOf md)) (irrLeaseGrant id req.1) L₀) (Q id)) ∗
      ∀ m : LeaseGrantRespM, ⌜m.id ≠ W64 0⌝ -∗
        (∃ (i : Nat) (l : Loc), lease.leaseLiveFrom (Γ.ls mid) i m.id l ∗ lease.leaseReqIs (Γ.ls mid) m.id req.1) -∗
        (∃ σ : KVState, Q m.id σ) -∗
        leaseCheckV (Γ.au mid) Γ.kv.rlog (auth.mdTokenOf md) n (fun _ => iprop(True)) -∗
        Φ m)

/-- **The auth-on `Lease/LeaseRevoke` entry of `Γ` at member `mid`** (`client.etcdLeaseRevokeSpecOnW` at the view;
the update told C2's grant). -/
def etcdLeaseRevokeSpecVOn (Γ : DistView) (mid : w64) :
    GrpcMd → w64 → (LeaseRevokeRespM → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (id : w64) (Φ : LeaseRevokeRespM → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop((□ ∀ d, Ψe d) ∗ ∃ n : Nat, auth.authPubLbM (.on (Γ.au mid)) n ∗
      ∃ (Q : KVState → IProp GF) (L₀ : List EntryModel), monoListLbOwn Γ.kv.rlog L₀ ∗
      kvAu1G Γ.kv (kvOpStep (.leaseRevoke id))
        (writeGrantGL Γ.kv (hdrBindV Γ.kv.rlog (auth.mdTokenOf md)) (irrLeaseRevoke id) L₀) Q ∗
      ∀ m : LeaseRevokeRespM, (∃ σ : KVState, Q σ) -∗
        leaseCheckV (Γ.au mid) Γ.kv.rlog (auth.mdTokenOf md) n (fun _ => iprop(True)) -∗
        Φ m)

/-- **The auth-on `Auth/Authenticate` entry of `Γ`**: a reply's token is bound by the requested log to the user
named in the request. Not in `etcdSvcOn` (`Authenticate` is `etcdSvcRest`'s there): as a table entry, with every
error allowed and no content, it was refuted (`notes/axiom-review/p2-AO3.md`); kept, with its lemmas, for the entry
that also carries `CheckPassword`'s verdict once the member's spec does. -/
def etcdAuthenticateSpecV (Γ : DistView) :
    GoString × GoString → (GoString → IProp GF) → IProp GF :=
  fun (m : GoString × GoString) (Φ : GoString → IProp GF) =>
    iprop(∀ t, tokLogD Γ.kv.rlog t m.1 -∗ Φ t)

/-- **The auth-on `Auth/UserAdd` entry of `Γ`** (`v3rpc.etcdUserAddSpecW` at the view). -/
def etcdUserAddSpecV (Γ : DistView) :
    GrpcMd → UserAddW → (Unit → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (m : UserAddW) (Φ : Unit → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop((□ ∀ d, Ψe d) ∗ ∃ Q : List auth.AuthState → IProp GF, ⌜m.name.length ≤ backend.maxKeySize⌝ ∗
      □ (∀ um : apply.UserAddModel, ⌜um.name = m.name ∧ um.noPassword = false ∧ um.pwSure⌝ →
        histAuV Γ.kv.rlog Γ.kv (hdrBindV Γ.kv.rlog (auth.mdTokenOf md)) (irrUserAdd um) Q) ∗
      (userAddRepliedV Γ.kv.rlog Γ.kv (auth.mdTokenOf md) m.name Q -∗ Φ ()))

/-- **The auth-on `Auth/UserGrantRole` entry of `Γ`** (`v3rpc.etcdUserGrantRoleSpecW` at the view). -/
def etcdUserGrantRoleSpecV (Γ : DistView) :
    GrpcMd → GoString × GoString → (Unit → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (ur : GoString × GoString) (Φ : Unit → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop((□ ∀ d, Ψe d) ∗ ∃ Q : List auth.AuthState → IProp GF, ⌜ur.1.length ≤ backend.maxKeySize⌝ ∗
      histAuV Γ.kv.rlog Γ.kv (hdrBindV Γ.kv.rlog (auth.mdTokenOf md)) (irrUserGrantRole ur.1 ur.2) Q ∗
      (adminRepliedV Γ.kv.rlog Γ.kv (auth.mdTokenOf md) (irrUserGrantRole ur.1 ur.2) Q -∗ Φ ()))

/-- **The auth-on `Auth/RoleAdd` entry of `Γ`** (`v3rpc.etcdRoleAddSpecW` at the view). -/
def etcdRoleAddSpecV (Γ : DistView) :
    GrpcMd → GoString → (Unit → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (name : GoString) (Φ : Unit → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop((□ ∀ d, Ψe d) ∗ ∃ Q : List auth.AuthState → IProp GF, ⌜name.length ≤ backend.maxKeySize⌝ ∗
      histAuV Γ.kv.rlog Γ.kv (hdrBindV Γ.kv.rlog (auth.mdTokenOf md)) (irrRoleAdd name) Q ∗
      (adminRepliedV Γ.kv.rlog Γ.kv (auth.mdTokenOf md) (irrRoleAdd name) Q -∗ Φ ()))

/-- **The auth-on `Auth/RoleGrantPermission` entry of `Γ`** (`v3rpc.etcdRoleGrantPermissionSpecW` at the
view). -/
def etcdRoleGrantPermissionSpecV (Γ : DistView) :
    GrpcMd → GoString × auth.PermW → (Unit → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (nw : GoString × auth.PermW) (Φ : Unit → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop((□ ∀ d, Ψe d) ∗ ∃ Q : List auth.AuthState → IProp GF, ⌜nw.1.length ≤ backend.maxKeySize⌝ ∗
      histAuV Γ.kv.rlog Γ.kv (hdrBindV Γ.kv.rlog (auth.mdTokenOf md))
        (irrRoleGrantPermission nw.1 (some nw.2)) Q ∗
      (adminRepliedV Γ.kv.rlog Γ.kv (auth.mdTokenOf md) (irrRoleGrantPermission nw.1 (some nw.2)) Q -∗
        Φ ()))

/-- **The auth-on `Auth/AuthEnable` entry of `Γ`** (`v3rpc.etcdAuthEnableSpecW` at the view). -/
def etcdAuthEnableSpecV (Γ : DistView) :
    GrpcMd → Unit → (Unit → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun md (_ : Unit) (Φ : Unit → IProp GF) (Ψe : GoString → IProp GF) =>
    iprop((□ ∀ d, Ψe d) ∗ ∃ Q : List auth.AuthState → IProp GF,
      histAuV Γ.kv.rlog Γ.kv (hdrBindV Γ.kv.rlog (auth.mdTokenOf md)) irrAuthEnable Q ∗
      (adminRepliedV Γ.kv.rlog Γ.kv (auth.mdTokenOf md) irrAuthEnable Q -∗ Φ ()))

/-- **A member's watch server `R` and facts `W`, bound to an auth-on view** (persistent): `watchSrvAtV Γ.kv mid R W`
with the member's auth mode, and its tag's, `.on (Γ.au mid)`. The persistence law stays (see the file header). -/
def watchSrvAtVOn (Γ : DistView) (mid : w64) (R : v3rpc.WSrv GF) (W : v3rpc.SrvW GF) : IProp GF :=
  iprop(⌜R.mid = mid ∧ R.E.authMode = .on (Γ.au mid)⌝ ∗ auth.modeTag R.tag (.on (Γ.au mid)) ∗
    (□ ∀ (L : mvcc.Log) (Q : KVState → IProp GF), □ W.histLb L -∗
      □ (AU <{ ∃∃ (σ : KVState), etcdKV Γ.kv σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
        <{ etcdKV Γ.kv σ ∗ ⌜kvRoom σ⌝, COMM □ Q σ }>) -∗
      |={⊤}=> ∃ (C : mvcc.Log) (lt : LeaseTable), □ Q (kvStateOf C lt) ∗ ⌜L <+: C⌝) ∗
    (□ ∀ c : Int, W.crevOk c -∗ ⌜c = -1⌝ ∨ kvCmpPermit Γ.kv c) ∗
    (□ ∀ L : mvcc.Log, W.histLb L -∗ □ W.histLb L))

/-- **The client's content of a watch request, auth on** (`v3rpc.watchUp` at an auth-on member `mid`): the request
restricted, and a create's bound published at the member's auth names. -/
def watchUpVOn (Γ : DistView) (mid : w64) (_i : Nat) (m : v3rpc.WatchReqM) : IProp GF :=
  iprop(⌜v3rpc.watchReqOk m⌝ ∗ (match m with
    | .create c => □ auth.authPubLbM (.on (Γ.au mid)) c.bound
    | _ => iprop(True)))

/-- **The server's content of the `j`-th response `m` of a watch stream `γs`, auth on** (not persistent): a member
`mid`'s `watchDnT` at the stream's token, at a TLS fact `tls` the member refutes, with R1 (`memberWV`), its server
bound to the view (`watchSrvAtVOn`). -/
def etcdWatchDnVOn (Γ : DistView) (mid : w64) (md : GrpcMd) (γs : StreamNames) (j : Nat)
    (m : v3rpc.WatchRespM) : IProp GF :=
  iprop(∃ (R : v3rpc.WSrv GF) (W : v3rpc.SrvW GF) (tls : Loc → IProp GF),
    watchSrvAtVOn Γ mid R W ∗ memberWV (tls R.s) Γ mid ∗
    v3rpc.watchDnT tls γs R W (auth.mdTokenOf md) j m)

/-- **What a client learns of a watch stream, auth on** (persistent): every response's content gives
`etcdWatchDnVOn`. -/
def etcdWatchSpecVOn (Γ : DistView) (mid : w64) (md : GrpcMd) (γs : StreamNames)
    (Dn : Nat → v3rpc.WatchRespM → IProp GF) : IProp GF :=
  iprop(□ ∀ (j : Nat) (m : v3rpc.WatchRespM), Dn j m -∗ etcdWatchDnVOn Γ mid md γs j m)
```

## What `Serve_dist` now claims at an auth-on view

`Serve_dist` (`Spec/.../ServeDist.lean`, an axiom) serves `etcdSvc Γ mid` for a member with `memberUpOnL … (Γ.au mid)`.
Until AO3 its auth-on claim was about a table with no law (nothing could call or check it). With the switch it says that
an auth-on member's handlers, through etcd's chain, meet the fifteen entries (`grpcServesEnt`: a unary entry's run
contract at its spec, possibly refusing; the stream entry's `up₀ → Up`, `Dns → dn₀` and its own spec). AO2's `_M`
lemmas prove each entry's server side **from the member's specs plus these member facts, which are hypotheses today**:

| entry | member facts its `_M` takes | named laws (hypotheses, not axioms) |
|---|---|---|
| `KV/Put`, `KV/DeleteRange` | `memberWV (srvTLSId s) Γ mid` (TLS refuted, R1), names tied (`hM`, `hk`, `hh`, `hr`) | `Serve_dist.kvWriteC2.law` (C2) |
| `KV/Txn` | as Put | `kvWriteC2.law` (C2; Txn at `etcdTxnSpecOnL`), `authFloorV_M.law` (R3: proved, `authFloorV_M_law_holds`) |
| `KV/Range` | `memberWV`, names tied | `authFloorV_M.law` (proved; `etcdRangeSpecVOn_M'` discharges it) |
| `Lease/LeaseGrant`, `Lease/LeaseRevoke` | `memberWV`, names tied, lessor `γl = Γ.ls mid` (Grant) | `Serve_dist.leaseWriteC2.law` (C2) |
| `Lease/LeaseLeases` | `memberWV`, lessor tie | none |
| `Watch/Watch` | `memberWV (srvTLSId s)`; `watchSrvAtVOn_of_member` from `isServerReadM true`, `isWatchServer` (proved) | the serving lemma is linking (`etcd_watch_served_chain`) |
| `Auth/Authenticate` (not in the table since interim (b): `etcdSvcRest`'s) | `memberWV` (R1) | `Serve_dist.authnPos.law` (the reply's token at a positive index) |
| `Auth/UserAdd`, `UserGrantRole`, `RoleAdd`, `RoleGrantPermission`, `AuthEnable` | `memberAdmV` (TLS refuted, R1, `srvRaftLogInv ρ.raft`) | none beyond R1 |

The facts every row shares: **`□ (srvTLSId s -∗ False)`** (no TLS identity: `ClientCertAuthEnabled` false in
`deployment`'s configuration, `Serve_dist`'s intended interpretation `T := False`) and **R1** (`R1At (Γ.au mid)
Γ.kv.rlog`: every token the member's authority issued at an index `≥ 1` is bound by the requested log; owed by the
member, M1 + M2, waiting on the N3 lead #84 7439464209). C2 (`kvWriteC2`, `leaseWriteC2`: `writeGrantG` gaining the
requested log's bound) and `authnPos` wait on the same lead (the apply-state invariant). So `Serve_dist`'s auth-on
claim is true of the real member exactly when those facts are; the review should check that each is true of etcd
(R1: `notes/p2-AO-C1.md`; C2: `notes/p2-AO.md` "AO0 decisions"; `authnPos`: a token `Authenticate` assigns is
`<simpleToken>.<ci>` with `ci ≥ 1`).

## What else the switch touches (for the review)

- **The `*On_dist` axioms' "why it is an axiom" text** (`KVPutOnDist.lean`, `KVGetOnDist.lean`, `KVDeleteOnDist.lean`,
  `TxnCommitOnDist.lean`, `LeaseGrantOnDist.lean`, `LeaseRevokeOnDist.lean`, `LeaseLeasesOnDist.lean`,
  `NewUserDist.lean`, `AuthUserAddDist.lean`, `AuthUserGrantRoleDist.lean`, `AuthRoleAddDist.lean`,
  `AuthRoleGrantPermissionDist.lean`, `AuthAuthEnableDist.lean`, line 38: "`etcdSvc`'s entry is `etcdSvcRest`'s,
  with no law"). Now stale for every one but `LeaseTimeToLiveOnDist.lean`: their entries are defined. Their
  statements are unchanged. **Corrected 2026-12-05** (the AO3 review, `notes/axiom-review/p2-AO3.md`): this note
  first said each axiom's post follows from its entry by AO2's `_D` lemmas, "proved for all fifteen". That is false
  for `New_user_dist`: `etcdAuthenticateSpecV_D` gives only the success token's `tokLogD`, not the post's
  `∃ mid rev, … passwordChecked (.on (Γ.au mid)) … rev nil ∨ enabledVerdict (.on (Γ.au mid)) false`, and the entry
  allows every error with no content, while `getToken` turns `ErrAuthNotEnabled` into a successful `New`. The
  review refuted the entry this way (a fake server answering `ErrAuthNotEnabled`, `examples/axiomcx/authnotenabled`).
  The other twelve unary entries' `_D` lemmas do give their axioms' posts (their error arms are pure). Since
  interim (b) `NewUserDist.lean`'s text is true again (its entry is `etcdSvcRest`'s); the twelve others' stay
  stale. Left unedited here (trusted docstrings; the replacement texts are proposed in the review).
- **`Spec/.../ServeDistCanonical.lean`**: condition L rests on "`etcdSvcRest` has no law" (a law for it re-reviews the
  gate) and C3 on "`etcdSvcRest` having no law; a law for an auth-off Maintenance or Auth method must be re-checked
  against this bound". The auth-on entries now read `Γ.ls mid` (the lease entries) and `Γ.au mid` (all) at
  `Γ.auth = true` only, where condition L already requires the tie; and C3's reply bound is premised at auth on
  (`Γ.auth = true → grpcRepliesFit`). To re-check, not edited (`Spec/`).
- **`Spec/.../ServeDist.lean`** and `NewServerDistCanonical.lean` mention `etcdSvcRest` in history and comments only.
- `WatchDist.lean`'s trigger (2) fires for auth-on views: O4 below.

## The O4 recheck: `Watch_dist` and `RequestProgress_dist` at auth-on views

`WatchDist.lean` (lines 40-58) argued, for auth-on views, from `etcdSvcRest`'s opacity (trigger (2)). With the Watch
entry defined at auth on (`authon.etcdWatchSvcOn`), the review should:
1. **Carry over the binding argument.** A program proving `grpcServes` for its server at an address of
   `membersAt eps Γ` must serve the Watch entry with a handler bound to `Γ` (`watchSrvAtVOn`: the same fire,
   compaction and persistence laws at `Γ.kv` as `watchSrvAtV`); so the streams these axioms open are answered by that
   server's own Watch handler (`grpcAddrIs_agree`), whose responses really are `watchDn` at `V`'s member values.
   Check that nothing in the argument uses `R.E.authMode = .off` (the auth-off text does not).
2. **Requests.** The axioms take no floor; a create at bound `0` meets `watchUpVOn` (`authPubLbM_zero`); progress and
   cancel requests carry nothing. Check that no create the axioms stand for needs a bound the client cannot publish.
3. **Posts.** `Watch_dist`'s (`watchStateElemP Γ.kv … Q True`) and `RequestProgress_dist`'s (`statusErrOk`) claim
   nothing of auth; an auth-on member refusing a create answers a canceled created response, or closes the stream
   with an auth error. Check both posts allow these.
4. **`WatchOn_dist`** (auth on only) gets its per-element `watchCheckedD` from `watchCreatedV_D` at the create the
   element's watch joined (`AuthOnWatch.lean`); its derivation over the entry is the client's stream proof (open).
5. Record the outcome in `notes/axiom-review/p2-watch-c.md` and `WatchDist.lean`'s header, as for W (c).

## Not done here

- `LeaseTimeToLive` (keys decision pending; its wire model untouched).
- The serving lemmas (`grpcServesEnt` of each auth-on entry from the run contracts and AO2's `_M`, the auth-on
  `watchEnt_served`, and the `Serve_dist` retirement for auth on): linking work after the review, taking the named
  laws as hypotheses.
- The stale docstrings listed above (trusted text, for the review).
