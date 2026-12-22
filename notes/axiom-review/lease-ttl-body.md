# `EtcdServer.leaseTimeToLive`: two axioms replaced by the proof over the body

Branch `p2-as-ttl/2026-12-22` (#102 item 12). Not a refutation: what changed in the trust base when
`EtcdServer.leaseTimeToLive.implOk` and `implOk_peerProto` were retired, and the checks made for the review.
The two trusted edits and the rows were accepted by coordinator-E (#102 7960823186, 7962500463).

## The trusted edits

- `grpcRunCtx` (`Proof/google_golang_org/grpc/InvGrpcBase.lean`): `http.netCtxOk` is now `http.netCtxOkC`, the form a
  context derived by `WithTimeout` keeps, which the follower's HTTP request needs.
- `http.NewRequest_implSpecP`: `"/leases/internal"` is a third literal path. The axiom's witness (`WitCli.lean`)
  rebuilds without edits.

## The rows (against `lean` `0a93fbe78e4`)

| | Axioms | What differs |
|---|---|---|
| Gone (2) | `EtcdServer.leaseTimeToLive.implOk`, `implOk_peerProto`; the opaque `leaseTimeToLive.impl` | |
| Changed (1) | `http.NewRequest_implOk` | the third path |
| Changed (5) | `grpc.Server.Serve.wp_proof`, `otelgrpc.NewServerHandler.implOk`, `grpc_prometheus.ServerMetrics.{UnaryServerInterceptor,StreamServerInterceptor,InitializeMetrics}.implOk` | `grpcRunCtx` only |
| Changed (7) | `EtcdServer.{monitorClusterVersions,monitorStorageVersion}.implOk`, `bootstrap.wp_proof{One,Restart,Unserved,_dist}`, `v3rpc.logUnaryRequestStats.implOk` | the body of `leaseTimeToLive.impl` only |

Of the five, `Serve` claims more (it hands out the context), `UnaryServerInterceptor` less (its caller hands it one),
and the other three the same: they reach `grpcRunCtx` only through `srvRawStreamIs` or `statsCtxOk`, which held
`netCtxOkC` already ("The two equivalences" below).

**Top-level statements.** Every constant `etcd_safe` (50139), `etcd_safe_nocrash` (50140) and `k8s_robust` (58240)
reach was compared by hash, with `lean` `0a93fbe78e4` on one side and `56c27e25d10` on the other. One differs, in all
three: `EtcdServer.leaseTimeToLive.impl`, an opaque before and the translated Go body now.

## The proof uses no fact of the applier

`apply.uberKVC`, `apply.isCluster`, `apply.clusterFacts` and `apply.rqOk` are in the precondition, so a branch that
strengthens them made the two axioms claim more. The path, from `EtcdServer.leaseTimeToLive.specPeer`:
`isServerReadM` → `srvReadFieldsAtM` → `srvKVInvsU` → `srvUberOn` → `uberKVC` → `rqOk`, and through `applierTriples`
to `clusterFacts`; `isCluster` through `srvUberOn` → `srvUberBase` → `uberBaseAuth` → `uberIs` → `backendOptsOk`.

Checked in Lean, by following every theorem that the linked `wp_leaseTimeToLive` and `wp_leaseTimeToLivePeer` reach
(about 24500 constants), the callees' proofs included, on a trial merge with `p2-dgver` (`f41f4690aff`):

- `apply.isCluster`, `apply.clusterFacts` and `apply.rqOk` are named by none of them;
- `srvUberOn` and `uberKVC` are named by the `Persistent` instances, and by one proof, `leaseFreshRead`'s, which
  splits `srvKVInvsU`, keeps `srvKVInvs` and drops the rest, `srvUberOn` included.

The proof files also check without an edit on trial merges with `d4-errwhy` (`e04294b17b8`, whole tree) and
`p2-dgver` (the lease chain and the server's `Link` only).

**What this does not show.**
- The check follows theorems, not the statements of the axioms the callees rest on.
- `specPeer` here has no `leaseTTLRow` clause (dropped on this branch, awaiting upamanyus, #102 7959960797). The proof
  is evidence for the axioms' other claims; that clause was never proved.

## The two equivalences

With `oldRunCtx` the text of `grpcRunCtx` before the edit (`http.netCtxOk` for `http.netCtxOkC`), and `oldStatsCtxOk`,
`oldRawStreamIs` the texts of `statsCtxOk`, `srvRawStreamIs` with `oldRunCtx` for `grpcRunCtx`, each implies the other,
given the `context` package's `isPkgInit`. `#print axioms` of both: `propext`, `Classical.choice`, `Quot.sound`. Checked
at `56c27e25d10`; the script is not in the tree. A later change to either definition needs the check again.

```lean
instance (ci : GoInterfaceOk) : Persistent (oldRunCtx (GF := GF) ci) := by unfold oldRunCtx; infer_instance
theorem new_old (ci : GoInterfaceOk) :
    isPkgInit (PROP := IProp GF) pkg_id.context ∗ grpcRunCtx (GF := GF) ci ⊢ oldRunCtx ci := by
  unfold grpcRunCtx oldRunCtx
  iintro ⟨#Hp, #H1, #H2, #H3, #H4, #H5, #H6⟩
  ihave #H4' := http.netCtxOk_of_netCtxOkC ci $$ [$Hp $H4]
  iframe H1 H2 H3 H4' H5 H6
theorem old_new (ci : GoInterfaceOk) : oldRunCtx (GF := GF) ci ∗ http.netCtxOkC ci ⊢ grpcRunCtx ci := by
  unfold grpcRunCtx oldRunCtx
  iintro ⟨⟨#H1, #H2, #H3, -, #H5, #H6⟩, #H4⟩
  iframe H1 H2 H3 H4 H5 H6
theorem stats_equiv (ci : GoInterfaceOk) : isPkgInit (PROP := IProp GF) pkg_id.context ⊢
    (oldStatsCtxOk (GF := GF) ci -∗ statsCtxOk ci) ∧ (statsCtxOk ci -∗ oldStatsCtxOk ci) := by
  unfold oldStatsCtxOk statsCtxOk
  iintro #Hp
  isplit
  · iintro ⟨#H, #H2, #H3, #H4, #H5⟩
    ihave #H' := old_new ci $$ [$H $H4]
    iframe H' H2 H3 H4 H5
  · iintro ⟨#H, #H2, #H3, #H4, #H5⟩
    ihave #H' := new_old ci $$ [$Hp $H]
    iframe H' H2 H3 H4 H5
theorem raw_equiv (st : GoInterface) (γ : StreamNames) (Req Rep : StreamMsg GF)
    (Up : Nat → Req.M → IProp GF) (Dn : Nat → Rep.M → IProp GF) (ci : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) :
    isPkgInit (PROP := IProp GF) pkg_id.context ⊢
      (oldRawStreamIs st γ Req Rep Up Dn ci cd -∗ srvRawStreamIs st γ Req Rep Up Dn ci cd) ∧
      (srvRawStreamIs st γ Req Rep Up Dn ci cd -∗ oldRawStreamIs st γ Req Rep Up Dn ci cd) := by
  unfold oldRawStreamIs srvRawStreamIs
  iintro #Hp
  isplit
  · iintro ⟨%si, H1, H2, H3, H4, H5, H6, #H, H7, H8, #Hn, H9⟩
    ihave #H' := old_new ci $$ [$H $Hn]
    iexists si
    iframe H1 H2 H3 H4 H5 H6 H' H7 H8 Hn H9
  · iintro ⟨%si, H1, H2, H3, H4, H5, H6, #H, H7, H8, #Hn, H9⟩
    ihave #H' := new_old ci $$ [$Hp $H]
    iexists si
    iframe H1 H2 H3 H4 H5 H6 H' H7 H8 Hn H9
```
