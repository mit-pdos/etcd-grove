/-
**The interim bootstrap axiom at a first start in one process, no other member's peer address served**
(2026-11-27): `bootstrap(cfg)`'s spec at a first start of a member whose initial cluster has one peer URL per entry,
the other members in the same process and none of them serving its peer address yet
(`Spec/.../etcdserver/bootstrapUnserved.lean`). It replaces the Iris premise `Hprem₅` of
`etcd_restart_robust_single_process` (restartN's first-start contracts, `bootstrapContract` inside
`etcdstart.bootPremise`): restartN's members derive their contracts from it (`etcdstart.bootPremiseF_of_specUnserved`).
**Interim: retired when #34 proves `bootstrap`** at these clusters (its restated spec, with what
`isMemberBootstrapped`'s GETs need), as `bootstrap.specDist` and `bootstrap.specOne` retire.

**Why an axiom and not a theorem.** As `bootstrap.wp_proof_dist`'s (`bootstrapDist.lean`): `bootstrap`'s Go is
translated with its body and #34 proves it over its callees' specs, but at `bootstrap.spec`, which gives
`isMemberBootstrapped`'s GETs no right; their failure at unserved addresses is not proved yet (no spec of the HTTP
client at an address no server is registered at).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapUnserved

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [MemStorReg GF]

/-- **Interim trust boundary: `bootstrap(cfg)` at a first start, no other member's peer address served**
(`bootstrap.specUnserved`; interim, retired when #34 proves `bootstrap`). Until 2026-11-27 its content was the
closed theorem's Iris premise `Hprem₅` (restartN's first-start contracts); it is `bootstrap.spec` at `bootstrap.specDist`'s
shape, with the other members' peer addresses' rights lent for the call.

Why it is true of Go (at the etcd pin `d26dd5da6`, `server/etcdserver/`): it is `bootstrap.wp_proofOne`'s first start
(`bootstrapOne.lean`) but for `isMemberBootstrapped` (`bootstrap.go:388`). That sends, through the round tripper
`bootstrap` makes fresh (`bootstrap.go:72`, `rafthttp.NewRoundTripper`: no pooled connection), `GET <url>/members` to
each other member's peer URL (`cluster_util.go:41-55`, `:69-121`, `getRemotePeerURLs` `:131-141`: the URLs of the
members of another name, here `http://a` with `a ∈ addrs`), and answers `false` on any error, the one-member answer. Each
GET fails:
* no HTTP server answers at `a`: one is registered only by `http.register`, which takes the listener's
  `netListenerAt`, holding `addrClaim a`, which the caller lends here for the whole call;
* no raw listener at `a` answers: one may listen at `a` without the claim (`listen_au`), but `a`'s net protocols are
  net/http's opaque `httpNetCliP`/`httpNetSrvP` (`httpAddrNet a`), so it writes nothing a client reads; the GET then
  ends in an error (refused, EOF, or the client's timeout `BootstrapTimeoutEffective`, 1s by default,
  `config/config.go:345-350`);
* no proxy: the addresses are numeric loopback literals (the premise `netAddrLit`), which
  `http.ProxyFromEnvironment` (`client/pkg/transport/transport.go:42`) never proxies; no other process binds them
  (`addrsUnclaimed`).
Go evidence: `examples/etcd/restartN`'s `TestRun` probes every peer address at each first boot (`bootstrapping
cluster`, logged right before `bootstrapCluster`) and finds none accepting; with the members served in between (the
example before 2026-11-27) it finds them.

What this rests on: a `/members` answer from anything but etcd's peer handler, with a `null` element, panics
`bootstrap` (`nonissues/etcd-bootstrap-members-null-panic.md`); the lent claims exclude every responder at the
addresses, and their loopback form (the premise `netAddrLit`) excludes a proxy.

**The consistent index's rows** (bootstrap restart S4-A, 2026-12-02; reviewed by etcd-grove-03, #50
7360750935). The post's index is at the pair predicate `srvCIP cl γA.reg γA.dn` (until then `srvCITriple0 cl`),
which admits a pair at raft term `0` only when the index is a boot index, with the boot ended (`bootEnded γA`)
and the protocol's names carrying the boot flag and dead count (`ApplyNames.bt`, `.dn`). Why it holds of Go:
- every load of the index in `bootstrap` runs before `SetRaftTerm` (`bootstrap.go:273`, `:491`, `:629`), at
  raft term `0`. Each reads the stored index of the backend `ci` names at the time, which is that backend's
  opened index: the boot index.
- a retired backend is closed before the swap that retires it (`recoverSnapshot`, `bootstrap.go:490`), and
  `Close` waits for the backend's run loop (`backend.go:483-488`). No commit hook of a retired backend runs
  after the swap, so the dead backends' mirrors are fixed.
- after `bootstrap` returns, the only `SetBackend` is `applySnapshot`'s (`server.go:1083-1091`), which runs
  after the boot has ended, and it is not a boot swap. The boot's end is the post's `bootEnded`.
**The apply thread's state in a restart** (AR-9, 2026-12-02, the coordinator's decision, #50 7360985100;
a weakening of the post). `bootOkR`'s `Hthr` is `∃ k, applyThread γA ⟨k, γA.m0.1, 0, false⟩` with
`k = γA.m0.1 ∨ k = 0` and the load's supply `ciLoadSup` (until then `k = γA.m0.1` only). Why it holds of
Go: a restart with a backend file reloads the index from it (`recoverSnapshot`: `ci.ConsistentIndex()` after the
swap only `if beExist`), the loaded state `k = γA.m0.1`; one without swaps in the snapshot's backend and
loads nothing, and nothing loads it before the apply loop, so `k = 0`, with the stored pair (`srvCIPair`)
and the boot index (`bootIdx`) that the boot minted for its load. A fresh start's `bootOk` is unchanged.
No statement changes beyond what `bootOk` and `bootOkR` carry. **The restart directories' row** (AR-10 graceful
rows, step 2, 2026-12-03; coordinator-E's OK #50 7394149881; review `notes/axiom-review/restartdirs-bootstrap-posts.md`):
`bootOk`'s post now also gives `srvRestartDirs cfg.DataDir'`, both directories' claims (`bootFs.restartDir`). True of Go:
at a first start `bootstrap` creates and touches the data and member directories (`TouchDirAll`), `IsDirWriteable`
removes both `.touch` files, and nothing after writes them again or needs the whole call key (only a mkdir, rmdir or
directory rename would); the claims come from the fresh data directory's whole claim by proved splits, the shared call
key divided 1/2 + 1/4 + 1/4. (F1, 2026-12-04) `bootOk`'s `Hsdo` carries `snap.snapDirOwn`'s no-directory fact: at a first start `bootstrapSnapshot` makes `member/snap` empty (`TouchDirAll`, `bootstrap.go:243`), its probe creates and removes only the file `.touch`, and nothing later in `bootstrap` names an entry of it but `db`; the stage proof derives the fact from `TouchDirAll`'s committed bound (`bootSnap.snapDir_carve`; `notes/axiom-review/snapdirown-nodir.md`). (F1 option 2, 2026-12-04, coordinator-E #50 7426054433, 7427334283) It carries the claim's name-length fact too (every name of it holding something, in any crash keeping its committed entries, is at most 255 bytes): after the carve every claimed name but `.touch` (6 bytes) is absent, which `bootstrapSnapshot.wp_proof` proves; ext4 on the stock-ext4 configuration refuses longer components (`notes/axiom-review/snapdir-pin.md`). (#88 B9, 2026-12-05, coordinator-E's OK #88 7437441933) The backend's `isBolt` in the post now holds, under `metalock`, the committed version's synced mark (`metaR`'s `syncedB B C.txid`): exactly what the proved `bolt.Open` mints, and true of the translated bbolt fork only by its F1 fix (`upamanyus/bbolt@9084601`: `writeMeta` holds `metalock` across the meta's `fdatasync`) and `Open`'s sync of the whole file before mapping it (c5a6065/2f6fcff). A pin bump that drops either breaks a bbolt proof, not this axiom silently. Review: `notes/axiom-review/bootstrap-synced.md` (survives) **Nothing purged** (B4-R gap 3(a), 2026-12-05; coordinator-E #50 7437778064): the opened WAL's row `walHistH` in the post says `d.pur = 0`. This is true with `MaxWALFiles = 0`, which every covered deployment sets (`srvMonitorsOff`: `MaxWALFiles ↦□ 0` on every start path), so the server never purges: only a purge raises `pur` (`PurgeDefs.lean`), and a crash keeps it at `0`. If a deployment enables purging, this post must be revisited.
**The claim key's row (obligation for whoever proves `bootstrap`, #84; lease timing S5 stage B step 4, #90, ledger 2026-12-08 "Step 4, A2b", A2b/A2c as coded).** The post carries the claim-key row `Hck` (and the batch lock's `metaTMR` its half): a fresh `γA.ph.ck` allocated at the open of the backend the post returns (a restart's `recoverSnapshot` can replace the backend), its halves at the claim the hook keys see in `D`'s `Meta` (`claimOfP d.P D`, `claimNum (dget D Meta leasePrimaryClaimKeyBytes)` for `KBReal.P`); at a first start (`bootOk`) `Meta` is empty, so `W64 0`. **The open-value keys' flag** (claim tie step 4, G1(a) part 2): the post's backend row (`newPostK`/`newPostKM`, `bootBackend`'s) carries `okCl` from the open of the returned backend, at `0`, with that open's `D` recorded (`okCl γ P D`), an obligation of the same proof. These axioms' text does not change with it: their meaning does, through `newPostKM` and `KBReal.P`.

**Over every reading `Q`** (etcd-grove#94 pinH, interp-reach, 2026-12-16; ledger of that date, "bootstrap axioms
over `Q`"; coordinator-E #94 7786436695): stated for every reading `Q` of the HTTP boundary's sealed predicates
(`bootstrap.specUnservedQ`), with net/http's and transport's `Assumptions` (which pin the bodies the premises speak of to the
table), the returned round tripper's fact `transport.peerRtOkP Q` (the `Prt` slot of `bootOk`) from the premise
`bootstrap.rtQ Q` (`transport.NewTimeoutTransport.implOk`'s statement at `Q`; `rafthttp.NewRoundTripper`,
`bootstrap.go:71`). Until then `bootstrap.specUnserved` itself, now the theorem `bootstrap.wp_unservedLit`
(`BootstrapLitLinked.lean`, the axiom at `Q := httpPredsLit`). Go lines at the etcd pin `319645612`.

**`bootstrap` sends on `prt` here**, hence the premise `bootstrap.peerGetQ Q` (`Client.Get` at an `*http.Transport`,
`io.ReadAll` of the body, its `Close`, at `Q`). `bootstrapNewClusterNoWAL` (`bootstrap.go:406-407`) calls
`isMemberBootstrapped(…, prt, …)` (`:460`), which calls `getClusterFromRemotePeers` over `getRemotePeerURLs(cl, member)`
(`cluster_util.go:41-42`), the other members' peer URLs (`:131-140`), non-empty at a cluster with other members; it
builds `&http.Client{Transport: rt, …}` (`:73-74`) and sends `cc.Get(u + "/members")` for each (`:80-82`).
-/
axiom bootstrap.wp_proofUnserved [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    [_root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Assumptions]
    [_root_.Perennial.go_etcd_io.etcd.client.pkg.v3.transport.Assumptions] [_root_.Perennial.net.http.Assumptions] :
    bootstrap.specUnservedQ (GF := GF) (hG := hG)

end proof

end EtcdGrove
end Perennial
