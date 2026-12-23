# The trust rows of the cluster version's monitor and bound (#102 items 10 and 11)

Date: 2026-12-22; branch `p2-dgver/2026-12-22`; approved by coordinator-E, #102 7965454310. No axiom's own text changes; definitions
below it do. Which definitions: from the hashes of the trust reports. In which direction: a signed walk of each statement (`+`: a stronger
definition makes the axiom claim more there; `-`: less), a wand's or implication's left side flipping the sign, a definition's
argument taking the sign of its parameter in the body, an invariant's content counted as held.

- The four `bootstrap.wp_proof*`: more. Their post returns the cluster's lock (`rcVerSlot`: a set version is 3.0 or this server's,
  `apply.clusterMMOk`, and never unset; `rcDgSlot`). `wp_proofRestart` also asks for more (`clusterVerLogOk`, `clusterImageOk`), proved on every
  restart arm (`restart_clusterVerLogOk`, `restart_clusterImageOk`). Go: `examples/axiomcx/clusterversion`.
- `monitorStorageVersion.implOk`, `RaftCluster.String.implOk`: the lock in the precondition only.
- No other axiom's post reaches `rcVerSlot` or `rcDgSlot`.

Three places where the walk corrected the reading:

**D1. Both `leaseTimeToLive` axioms also claim more.** Their precondition has the server's read side (`isServerReadM`), which holds the
applier's contract (`apply.uberKVC`): a triple whose own precondition asks `apply.rqOk` and the cluster's premises (`clusterFacts`). Those are
stronger, so the contract covers fewer requests and the axiom is given less. Still true of Go: `leaseTimeToLive` (`v3_server.go`)
waits for the applied index and reads the lessor, or forwards over HTTP; it never calls the applier.

**D2. `raftRespOk` has no single direction** (`monitorStorageVersion`, both `leaseTimeToLive`, `bootstrap.wp_proof_dist`). It is part of `raftProto`, and
the precondition says an address has exactly that protocol (`http.httpProtoAt`). A host at it owes the clause, and a client learns it. The
clause: a `GET /version` answer of any status is `version.versionsBodyOk` (the JSON of a `Versions` of this build's server version, a prefix
of it, or no JSON object). Whoever serves at such an address proves its handler at the protocol, this clause included. Its proofs, by
reading (which top-level theorem serves which of these handlers was not traced):
- etcd's `/version` handler, **proved**: `etcdhttp.serveVersion.wp_proof` and `versionHandler.wp_proof`, over the model of `json.Marshal`
  (`encoding.json.MarshalVersionsPtr.wp_proof`), with `etcdhttp.versionsBodyOk_versionsOf`; linked into `newPeerHandler` in
  `dist/NewPeerHandlerDistLinked.lean`.
- the mux of the transport's own handler (`RaftHandler`), which has no `/version`: a `404` or a redirect, neither a JSON object
  (`versionsBodyOk_notFound`, `versionsBodyOk_redir`; `TransportHandler.lean`).
- the handler of a restarting member (`raftSwap.lean`): an empty body; the http server's own answers: `versionsBodyOk_srvAnswers`.

The client's side is `raftProto_resp_version` (`Stream.lean`), used by `VersionPeersNet.lean`. Trusted below the handler's proof: the model of
`encoding/json` and the generated codec of `Versions`.

Go: `examples/axiomcx/peerroutes`, `TestVersion`, compares the real peer handler's body with that JSON byte for byte.

**D3. `srvApplyLoopInit`** (one more global) is in the package's initialization, a precondition: less, not "same".
