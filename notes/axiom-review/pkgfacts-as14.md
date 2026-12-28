# The package facts p2-assumed14 changes (2026-12-23, #102 item 12, #91)

Which statements get weaker or stronger because a package fact (`isPkgInit`) now says more. Same method as
`strconv-init-fact.md`: its `Signed.lean` (`strconv-init-fact/`), run for each fact on every axiom that reaches it, and
the reachability walk over the 59 top-level statements.

| Package | What its fact gains | Really new? |
|---|---|---|
| `io/ioutil` | `Discard` holds `io.Discard`'s value `discard{}` (before: some writer) | yes |
| `rs/zerolog` | the same, and `MessageFieldName` holds `"message"` | yes |
| `etcd/client/pkg/v3/types` | imports `errors` and `net` | `net`'s fact yes; `errors`' no, `fmt`'s held it (`fmt_errors`) |
| `net` | imports `internal/bytealg` | no: `os`'s fact, which `net`'s already had, holds it (`os_bytealg`) |

Each is proved by the package's `wp_initialize'`. The entailments are in `pkgfacts-as14/FactEntail.lean` (axioms `propext`,
`Classical.choice`, `Quot.sound` only).

**Axioms** (43 reach one of the facts; on the merge with lean `244a2f5791a`).

| Fact | In a precondition only (assumes more) | Postcondition, `isPkgInit` required | Postcondition, not required (claims more) | Registry equation |
|---|---|---|---|---|
| `io/ioutil` (6) | 0 | 0 | **0** | 6 |
| `types` (15) | 15 | 0 | **0** | 0 |
| `net` (43) | 37 (two of them also in a hypothesis, below) | 0 | **0** | 6 |
| `zerolog` (0) | 0 | 0 | **0** | 0 |

- `types`' 15: `bootstrap.wp_proof{One,Restart,Unserved,_dist}`, `EtcdServer.leaseTimeToLive.implOk{,_peerProto}`,
  `EtcdServer.monitor{ClusterVersions,StorageVersion}.implOk`, `storage.NewBackendQuota.wp_proof`,
  `txn.WarnOf{Expensive,Failed}Request.implOk`, `v3rpc.logUnaryRequestStats.implOk`, `rafthttp.addPeerToProber.implOk`,
  `membership.RaftCluster.String.implOk`, `netutil.normalizeHost.implOk`. The server's own fact already held `net`'s (`srv_net`).
- `bootstrap.wp_proof_dist` and `bootstrap.wp_proofUnserved` also have `net`'s fact, through `net/http`'s, in the precondition of
  `bootstrap.clientGetQ`, which they take as a hypothesis (the walk marks it "claims more": a hypothesis with a stronger precondition
  is easier to meet). It is no change: `net`'s fact gains only `internal/bytealg`'s, which it held (`os_bytealg`).
- **The six equations** are raxos's `pb*T_reqReg`/`pb*T_repReg`. The fact is `isPkgInit` of `raxos/replica/src`, in the model's
  `send` only (`pmSend`, `dReqSend`, `decsSend`, `rrSend`, `dRespSend`, `emptySend`); no `recv` has it. So a sender must have the
  stronger fact, and a receiver gains nothing.
- Control: the same walker with `internal/strconv`'s fact finds 118 and 136 places in `bootstrap.wp_proof{One,Restart}`.

**Top-level statements.** 1 of the 59 reaches a changed fact: `k8s_robust_single_process`, through its premise
`bootstrapContract`, which requires the server's `isPkgInit`. That is the precondition of an assumed contract, so the premise is
easier to meet: the theorem assumes no more. The server's fact already held `net`'s, so that gain is not new there either. No
top-level statement reaches `io/ioutil`'s or `zerolog`'s fact.
