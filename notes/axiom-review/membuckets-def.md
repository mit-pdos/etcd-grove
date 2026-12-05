# Axiom review: `Recover.wp_proof` and `clusterImageOk_restModel.wp_proof` over a defined `memBucketsOk` (B1, 2026-12-04)

- **Axioms**: `membership.RaftCluster.Recover.wp_proof` (`Spec/.../membership/RaftCluster__Recover.lean`) and
  `membership.clusterImageOk_restModel.wp_proof` (`Spec/.../membership/clusterImageOk_restModel.lean`), reviewed
  against the PROPOSED definition of `membership.memBucketsOk` in `notes/recover-proof.md`, "B1 (2026-12-04)" (in
  place of the opaque, `InvRest.lean:666`). Applied 2026-12-04 with B6′ and B9 (coordinator-E, #50 7402647883).
- **Revision**: branch `recover-b1/2026-12-04` (B7 and `i85-dgver` merged); etcd fork `d60ae05955c4` (the examples'
  pin), go1.27.3.
- **Verdict**: `clusterImageOk_restModel` **survives** over the definition (it claims less than over the opaque's
  docstring). `Recover` over the definition **alone is refuted at the level of the statements** (two Go behaviours the
  opaque's docstring excluded); it **survives** with B6′ (`Recover.spec` takes `∀ k, (mem' !! k).map peerURLs =
  (mem !! k).map peerURLs`). No Lean counterexample was built (precedent `members-decode.md`: a statement not
  landed, restated in the same change); the Go side is `examples/axiomcx/membucketsdef`, `go test` passes.

## The definition's claims, each against Go

`TestDefImagesRecover`: ten images meeting every clause (ids `1`, `0x2b`, `2^64-1`; an empty name, nil and empty URL
lists, a learner, a name `ünïcode <&>`; versions none, `3.0.0`, `v3.7`, `3.8.0-alpha.0`, `3.6.0+meta`; `members_removed`
empty and deleted) go through the real `RaftCluster.Recover` without a panic and load exactly the saved records,
the saved version, no downgrade record.

Why each clause is needed (each a Go run):
- `mm.id = id`: `TestKeyIdMismatch`, `members/1 := {"id":2,...}` loads `members[1].ID = 2` (`json.Unmarshal`
  overwrites the preset `ID`). The definition excludes it; without the clause `clusterMem c mem'` would be false.
- `utf8Ok`: `TestInvalidUTF8`, a name `"n\xff"` and URL `"http://\xfe:2380"` load as `"n�"`,
  `"http://�:2380"`.
- the cluster clause: B7's `TestAtMostServerChain` (`semver-parse.md`), the long-version case included.

## Attacks on `Recover` over the bare definition (refuted)

1. **No local member** (`TestImageFactsNotInDefinition` (a)): an image of member 2 only, `Recover` on a cluster
   whose local id is 1. Go loads it (no panic: `IsLocalMemberLearner` no longer panics at this pin). The axiom's
   post re-establishes `rcLockInv` (it hands back nothing, but the mutex's invariant must hold at `Unlock`), whose
   `rcLocalIn` says `c.members` has `c.localID`: false of the state Go leaves. A program reading
   `c.Member(c.localID)` through a spec built on `rcLocalIn` would get a no-panic proof of a nil dereference.
2. **Other peer URLs** ((b)): an image of member 1 with URL `192.0.2.9`, the cluster's member 1 at `127.0.0.1`.
   After `Recover`, Go's `Members()` returns `192.0.2.9`. `bootOk`'s persistent `Hmembers` (`InvBoot.lean:420`, in
   the posts of `bootstrap.wp_proofOne`/`wp_proofRestart`/`wp_proofUnserved`/`wp_proof_dist`) says `Members()`
   returns the directory's URLs forever. A program checking `Members()[0].PeerURLs` after a `Recover` panics in Go
   and gets a proof from the two axioms. The opaque's docstring ("the static cluster's members, the directory's peer
   URLs") excluded both; a definition pure in the buckets cannot say either.

With B6′ both fail: the old lock's `rcLocalIn` and `memDom` put `c.localID` in `dom mem = dom mem'`, and `Members()`
returns the ids and peer URLs it returned before `Recover`. B6 as ruled (ids only) blocks attack 1, not attack 2.

## `clusterImageOk_restModel` over the definition (survives)

Every clause is a fact of `restModel` at a committed `L'` under the premises: the `members` writes are `ccRest`'s
`AddNode` and `restUpdateAttrs`, each `memberKey id ↦ memberEnc mm` with `mem` updated at `id` to `mm` (`memIdOk`:
`mm.id = id`), strings valid UTF-8 (the axiom's UTF-8 sentence: protobuf-validated attributes, `json.Unmarshal`ed boot
members); `members_removed` empty (`ccWideOk`: no `RemoveNode`); `cluster` empty at `restBootBk`, then only
`restSetVersion`'s `semverNorm v` with `clusterVerEntryOk`'s `semverValid v ∧ semverAtMostServer v`; no `downgrade`
key (nothing writes it). The dropped clauses (local member, static cluster) only remove claims.

## Not tried

A Lean proof of either attack (they need a program that writes the membership buckets through the backend's specs
after a bootstrap). The model fact B6′'s discharge needs (ids and peer URLs of `restModel` constant over committed
extensions) was argued from the axiom's docstring, not proved.

## Addendum (recover-proof, 2026-12-04): `Recover` refuted at a non-canonical peer-URL flag; narrowed

Found while checking the proof plan of `Recover.wp_proof` against B3's definitions (not by an `axiom` run):
`memberAt` (B3 item 2) has `peerNil = true ↔ pu = nil`, so a flagged member has no peer URLs, but the members clause
did not say so of `mem'`, and `memberEnc mm = memberEncB mm.peerNil mm` reads the flag only on an empty list. With
`mem'` = `mem` but one member's `peerNil := true` (its peer URLs non-empty), every premise holds (the buckets of
`mem` are an image of `mem'`, B6′ compares peer URLs only), `Recover` loads a non-nil slice for that member, and the
post `clusterMem c mem'` asks a nil one: the axiom gives `False`. A statement-level refutation, like attack 1/2
above: no Go panic (Go has no flag), only an unsatisfiable post.

**Narrowed** (ledger 2026-12-04, "`memBucketsOk`: the members' peer-URL nil flag canonical", branch
`membucket-peernil/2026-12-04`): the members clause's per-member conjunct gains `mm.peerNil = true → mm.peerURLs =
[]`, so `Recover.wp_proof` covers only canonical images. What gains the claim: `clusterImageOk_restModel.wp_proof`
(still survives: the new conjunct of its conclusion is the theorem `restModel_peerCanon`, `RestPeerCanon.lean`,
from `ccSet`'s `peerNil := v.isNull` with `strsOf .null = some []`, `ccZero`'s `true`/`[]`, `withAttrs` keeping both
fields), and the hypotheses `bootClusterImageR.spec`, `Finalize`'s restart premise and `Recover.specFolded` (true for
the same reason: their images are `restModel`'s). The `peerNil = false`, empty-list case is the other half of
`memberAt`'s iff: it needs the members read to say an encoded `[]` decodes non-nil (item 2, on
`recover-proof/2026-12-04`, a separate addendum to `member-readt-b3.md`).
