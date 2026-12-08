# hNS H7 N5: `bootstrapNewClusterNoWAL.spec` and `bootstrapCluster.spec` over the network contract (step 1: texts, for review)

Helper n5 of the H7 lead, 2026-12-08. Plan: `h7-plan.md` §1 row 9, §3 N5. Nothing proved yet.

## 0. Findings that shape the text

1. **No axiom moves.** No `axiom` states either spec or unfolds to it: the four `bootstrap` axioms
   (`wp_proofOne`, `wp_proofRestart`, `wp_proofUnserved`, `wp_proof_dist`) are stated over their own written-out
   `specOne`/`specRestart`/`specUnserved`/`specDist`, and neither spec appears in `etc/`, `interface/` or
   `etc/tcb-collections/`. (T3's `bootOkK` etc. are untouched.)
2. **The network is the same type.** `isMemberBootstrapped.specNet` is over the same `H : http.HttpNet GF` as the
   current specs; what it adds is (a) `prt` an `*http.Transport`, (b) size bounds, (c) every other member's peer URL
   `http://a` with `http.urlHostOk a` and `(H.proto a).membersOk`, (d) the persistent right
   `http.httpProtoAt a (H.proto a)` for those addresses. So "generalize in place" = the two specs gain (a), (c), (d)
   ((b) follows from `bootGo.initMapOk`), and the HttpNet case is the instance at a chosen `H`.
3. **(a) is `transport.peerRtOk prt`**, `rafthttp.NewRoundTripper.spec`'s post (the `*Transport` fact, and
   `roundTripperOk` at every `H`): the specs take it in place of `http.roundTripperOk H prt`.
4. **(c)/(d) indexed as `etcd_dist.bootRTOk` is** (by member id: `pid ∈ bootGo.ps`, `pid ≠ bootGo.id cfg U`,
   `"http://" ++ a ∈ bootGo.dir pid`), so H7's composition discharges (d) from `bootRTOk` at
   `H := raftHttpNet (netRh γn)` (and `noProxyEnv` → `proxyOk`), and `membersOk` by `raftHttpNet_membersOk`. The proof
   maps the id index to `specNet`'s name index (`bootGo.memMap`: ids distinct by `initMapOk`).
5. **Open input for the composition: `http.urlHostOk`** (opaque, `Proof/net/http/Boundary.lean:409`). Neither
   `bootGo.bootURLsPlain` nor `bootRTOk` nor `bootstrap.firstK.law`'s premises give it. The composition needs it as a
   premise (of `bootstrap.firstK.law`: an open law, not an axiom) or from the configuration's parse
   (`types.NewURLs`' post has it, `types/URLs.lean:55`). Not N5's to settle; flagged for the lead.
6. **The plain caller cannot instantiate.** `bootstrap.wp_proof` (`Proof/.../etcdserver/bootstrap.lean:94`, proving
   `bootstrap.spec`, linked as `wp_bootstrap`) calls `bootstrapCluster` at `bootstrap.anyNet` with no protocol right
   for the peers' addresses: `bootstrap.spec`'s precondition has none. Today it goes through the pending
   `h_etcdserver_isMemberBootstrapped : isMemberBootstrapped.spec`, which `notes/bootstrap-imb-leg.md` §5 records as
   **false** with two or more members. After N5 it must get (d) from somewhere: **decision needed (§4)**.

## 1. New vocabulary (defs tier): `bootNetOk`

New file `Proof/go_etcd_io/etcd/server/v3/etcdserver/BootNet.lean` (imports `BootParts`, `RemoteCluster` for
`http.Proto.membersOk`, `client/pkg/v3/transport/Defs` for `peerRtOk`; a separate file so that `BootParts`' 100+
importers do not gain `RemoteCluster`'s cone).

```lean
/-- (hNS H7, N5) **The peers' network a first start's `isMemberBootstrapped` asks** (`bootstrap.go:388`,
`cluster_util.go:41-55`: a `GET <peer>/members` to every other member's peer URL through `prt`): for every other member
`pid` of the initial cluster (`bootGo.ps`, not this member's `bootGo.id`) and each of its peer URLs `http://a`
(`bootGo.dir`), `a` a host `url.Parse` keeps (`http.urlHostOk`), its protocol under `H` answering `GET /members` as the
decoder needs (`http.Proto.membersOk`), and registered (`http.httpProtoAt`). Indexed as `etcd_dist.bootRTOk`, which gives
the registration at `H := raftHttpNet (netRh γn)` (`raftHttpNet_membersOk`). Vacuous for a one-member cluster. -/
def bootNetOk (H : http.HttpNet GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) :
    IProp GF :=
  iprop(⌜∀ (pid : w64) (a : GoString), pid ∈ bootGo.ps U cfg.InitialClusterToken' → pid ≠ bootGo.id cfg U →
        go!"http://" ++ a ∈ bootGo.dir U cfg.InitialClusterToken' pid →
        http.urlHostOk a ∧ (H.proto a).membersOk⌝ ∗
    □ ∀ (pid : w64) (a : GoString),
      ⌜pid ∈ bootGo.ps U cfg.InitialClusterToken' ∧ pid ≠ bootGo.id cfg U ∧
        go!"http://" ++ a ∈ bootGo.dir U cfg.InitialClusterToken' pid⌝ -∗
      http.httpProtoAt a (H.proto a))

instance bootNetOk_persistent (H : http.HttpNet GF) (cfg) (U : BootURLs) : Persistent (bootNetOk H cfg U)
```

## 2. `bootstrapNewClusterNoWAL.spec` (`Spec/go_etcd_io/etcd/server/v3/etcdserver/bootstrapNewClusterNoWAL.lean`)

Before:

```lean
abbrev bootstrapNewClusterNoWAL.spec : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (H : http.HttpNet GF)
    (prt : GoInterface),
  bootCfgFresh cfg U → bootGo.bootURLsPlain U → crypto.fips140.GodebugFips140Off →
  bootGo.initMapOk U cfg.InitialClusterToken' →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      zapLoggerOk cfg.Logger' ∗ bootCfgRO cfg U ∗ http.roundTripperOk H prt }}
    (App (App (Val (@! bootstrapNewClusterNoWAL)) (Val #cfg)) (Val #prt))
  {{ (c : Loc) (err : GoInterface), RET (PairV #c #err);
      ⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗
      ∃ bc : bootstrappedCluster, c ↦ bc ∗
        ⌜bc.nodeID' = bootGo.id cfg U ∧ bc.remotes' = slice.nil ∧ bootGo.membersOk cfg U⌝ ∗
        clusterBuilt bc.cl' U cfg }}
```

After (binders and premises unchanged; only the precondition's last conjunct):

```lean
/-- **`bootstrapNewClusterNoWAL(cfg, prt)` at a first start of a new cluster**: `bootstrapCluster`'s
spec (`bootstrapCluster.spec`, whose case `bwal == nil && cfg.NewCluster` this is). (hNS H7, N5, the ledger's entry
of 2026-12-08) The round tripper is `rafthttp.NewRoundTripper`'s (`transport.peerRtOk`: an `*http.Transport`), and the
other members' peer addresses are set up on some network `H` (`bootNetOk`), which `isMemberBootstrapped`
(`isMemberBootstrapped.spec`, over `getClusterFromRemotePeers`) sends `GET /members` to; until N5 a bare
`http.roundTripperOk H prt`, which gave no right to those GETs. -/
abbrev bootstrapNewClusterNoWAL.spec : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (H : http.HttpNet GF)
    (prt : GoInterface),
  bootCfgFresh cfg U → bootGo.bootURLsPlain U → crypto.fips140.GodebugFips140Off →
  bootGo.initMapOk U cfg.InitialClusterToken' →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      zapLoggerOk cfg.Logger' ∗ bootCfgRO cfg U ∗ transport.peerRtOk prt ∗ bootNetOk H cfg U }}
    (App (App (Val (@! bootstrapNewClusterNoWAL)) (Val #cfg)) (Val #prt))
  {{ (c : Loc) (err : GoInterface), RET (PairV #c #err);
      ⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗
      ∃ bc : bootstrappedCluster, c ↦ bc ∗
        ⌜bc.nodeID' = bootGo.id cfg U ∧ bc.remotes' = slice.nil ∧ bootGo.membersOk cfg U⌝ ∗
        clusterBuilt bc.cl' U cfg }}
```

(`H` stays a binder: it is named only by `bootNetOk`. Both new conjuncts are persistent; the post is unchanged.)

## 3. `bootstrapCluster.spec` (`Spec/go_etcd_io/etcd/server/v3/etcdserver/bootstrapCluster.lean`)

Before: the text in the file today (binders `cfg w U H prt dq bw dqm mt`; precondition's `w = null` arm
`bootCfgRO cfg U ∗ http.roundTripperOk H prt`).

After: one line changes, the `w = null` arm of the precondition; binders, premises, the restart arm and the post are
unchanged:

```lean
      (if w = null then bootCfgRO cfg U ∗ transport.peerRtOk prt ∗ bootNetOk H cfg U
      else ⌜cfg.DataDir'.length < 2 ^ 60 ∧ cfg.DedicatedWALDir' ≠ []⌝ ∗
        bootFs.memberProbe (path.joinModel [cfg.DataDir', go!"member"]) ∗
        w ↦{dq} bw ∗ bw.meta' ↦{dqm} mt) }}
```

Docstring, first bullet: "a round tripper of some network `H` (`rafthttp.NewRoundTripper`'s post)" becomes "the round
tripper `rafthttp.NewRoundTripper` makes (`transport.peerRtOk`), and the other members' peer addresses set up on some
network `H` (`bootNetOk`: `isMemberBootstrapped` GETs their `/members`; hNS H7, N5)". `bootstrapCluster.spec_fresh`
(same file) restated the same way (its precondition's `http.roundTripperOk H prt` → `transport.peerRtOk prt ∗
bootNetOk H cfg U`); it stays (it is a projection of the one spec, not a second spec of the function).

## 4. Callers to move

| Where | Change |
|---|---|
| `Proof/.../etcdserver/bootstrapNewClusterNoWAL.lean` (`wp_proof`) | `hIMB : isMemberBootstrapped.specNet` in place of `.spec`; discharge `specNet`'s premises from `initMapOk`, `bootURLsPlain` (`urlStr u = "http://" ++ u.Host'`), `peerRtOk`'s pure part, `bootNetOk` (id → name index over `bootGo.memMap`, a private lemma); `ms`'s size from `NewClusterFromURLsMap`'s post. |
| `Proof/.../etcdserver/bootstrapCluster.lean` (`wp_proof`) | `$$ [Hrt]` → the two new conjuncts. |
| `Proof/.../etcdserver/bootstrapRestartBranch.lean:461,952` (and the four wrappers 1148-1309) | none: they instantiate `w ≠ null`, binders unchanged; rebuild only. |
| `Proof/.../etcdserver/bootstrap.lean` (`bootstrap.wp_proof`, plain, `bootstrap.spec`) | **decision needed**: it has `peerRtOk prt` (from `hNRT`), but no `bootNetOk H cfg U` for any `H`. Options: **(A)** `bootstrap.spec` gains `∃ H, bootNetOk H cfg U` in its precondition (the honest form of what its proof uses; ripples: `etcdstart/BootBridge.lean:183,221` take `bootstrap.spec` as hypothesis, `BootOneDefs.lean:29` `specOne_of_spec` discharges it vacuously for one member; no axiom states `bootstrap.spec`). **(B)** `bootstrap.spec` restricted to a one-member initial cluster (`notes/bootstrap-imb-leg.md` §4: "keeps its shape only for `bootstrapOne`/`bootstrapUnserved`"), `bootNetOk anyNet` vacuous. Either is a `bootstrap.spec` change outside N5's two specs: the lead's / E's call. |
| `etc/link-lean-first-server.txt:1075` | `etcdserver_isMemberBootstrapped` → `etcdserver_isMemberBootstrapped+Net`; regenerate `Link.lean` (`etc/gen-link.py --server`). `wp_bootstrapNewClusterNoWAL`/`wp_bootstrapCluster` gain `[HasExt reflectExt]` (`wp_isMemberBootstrappedNet`'s). |
| `Spec/.../etcdserver/isMemberBootstrapped.lean` (`isMemberBootstrapped.spec`, false) | after N5 nothing uses it (its only user is `bootstrapNewClusterNoWAL.wp_proof`; `h_etcdserver_isMemberBootstrapped` is only in `Link.lean`): one canonical spec per function says delete it and its `?` entry (`:1074`), and rename `specNet`→`spec`, `wp_proofNet`→`wp_proof`, `wp_isMemberBootstrappedNet`→`wp_isMemberBootstrapped`, `+Net` entry → plain. Proposed as part of N5 (removes a false pending hypothesis from the server `Link`; no axiom). |
| Docstrings | `BootValues.lean:150,157`, `bootstrapBackend.lean:4` (Spec): unchanged meaning, no edit needed; `isMemberBootstrappedNet.lean` header (says `bootstrapNewClusterNoWAL.wp_proof` takes `.spec`): updated. |

Importers to rebuild (for the VM check, after the edit): `etc/importers.py --uses bootstrapNewClusterNoWAL.spec`,
`--uses bootstrapCluster.spec`, `--uses isMemberBootstrapped.spec`.

## 5. Ledger entry (draft, for `notes/specs-only/ledger.md`)

```
## 2026-12-08: hNS H7 N5: `bootstrapNewClusterNoWAL.spec`/`bootstrapCluster.spec` take `transport.peerRtOk prt ∗ bootNetOk H cfg U` in place of `http.roundTripperOk H prt`; `isMemberBootstrapped.spec` deleted, `specNet` the one spec (proposed, awaiting OK)

- **Spec.** `Spec/go_etcd_io/etcd/server/v3/etcdserver/bootstrapNewClusterNoWAL.lean`, `bootstrapCluster.lean` (the
  `w = null` arm, and `spec_fresh`), `isMemberBootstrapped.lean`/`isMemberBootstrappedNet.lean`; new defs
  `Proof/.../etcdserver/BootNet.lean` (`bootNetOk`).
- **Defect.** A first start's `isMemberBootstrapped` (`bootstrap.go:388`, `cluster_util.go:41-55`) sends `GET /members`
  to every other member's peer URL through `prt`; the two specs gave it only `http.roundTripperOk H prt`, no right to
  those addresses, so their proofs rested on `isMemberBootstrapped.spec`, which is false with two or more members
  (`notes/bootstrap-imb-leg.md` §5: an arbitrary `H`, a `[null]` answer panics).
- **Evidence.** `isMemberBootstrapped.specNet` (proved, `wp_isMemberBootstrappedNet`) needs the `*Transport` fact, the
  peers' hosts `urlHostOk`, their protocols `membersOk` and registered (`httpProtoAt`); `bootstrap.specDist`'s
  `bootRTOk` gives the registration, indexed by member id.
- **Change.** In both specs' first-start precondition, `http.roundTripperOk H prt` → `transport.peerRtOk prt ∗
  bootNetOk H cfg U` (§1 of `notes/n3/h7-n5-specs.md`); binders, premises, posts unchanged. `isMemberBootstrapped.spec`
  deleted, `specNet` renamed `spec`. The plain `bootstrap.wp_proof` needs `bootNetOk` from `bootstrap.spec`: option (A)
  or (B) of §4, decided with this entry. Open for the composition: `http.urlHostOk` of the peers' hosts (not in
  `bootstrap.firstK.law`'s premises).
- **Decision.** Pending (H7 lead / coordinator-E).
```
