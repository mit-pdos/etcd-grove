# raftProto's `/members` clause gains `membersElemsOk` (P1 of #85's imb leg)

Reviewer h18, 2026-12-04 (the #85 lead's helper; the author of the change, so this is not an independent review).
Branch `i85-boottrust/2026-12-04`. Method: `.claude/skills/axiom/SKILL.md`. I tried to find an answer to a `GET
/members` that a real etcd peer, or Go's HTTP server in front of it, could send and that breaks the clause. I found
none, so **the clause survives**. Decision: coordinator-E, #85 7421090032. Ledger: `notes/specs-only/ledger.md`
(2026-12-04, "`raftProto`'s `/members` clause gains `membersElemsOk`").

## The trusted text

`raftProto Rh`'s `resp R γk st w` (`Proof/go_etcd_io/etcd/server/v3/etcdserver/api/rafthttp/Stream.lean`) promises,
for a `GET` of `membersPath` (`"/members"`) at any status:

- before: `membersBodyOk w` (no `null` element at depth 1);
- after: `membersBodyOk w ∧ membersElemsOk w`.

The new conjunct is defined in `.../rafthttp/MembersElems.lean`:

```lean
membersElemsOk w := ∀ es, encoding.json.arrElems w = some es → ∀ e ∈ es, encoding.json.isNullB e = false →
  membership.memNoStuck (membership.memberM0 (zero_val Member)) e
```

It says: every non-`null` element that the encoding/json model's slice loop cuts out of `w` decodes into a fresh
zero `Member` without jsongen's generated decoder getting stuck. `memNoStuck m0 e` is `memValid e → (memRunT m0
e).isSome`. The decoder is stuck only on a non-empty array for `peerURLs` or `clientURLs` when an earlier key
(exact or case-folded) has already set that slice. Anything that is not an array (`arrElems w = none`) meets the
clause vacuously.

The client that relies on it is `getClusterFromRemotePeers`, through `http.Proto.membersOk` and
`membersElemsOk_prefix`: the client reads a prefix of the answer, and the elements of a prefix are elements of the
whole answer (`encoding.json.arrElems_prefix`).

## Attacks

What can answer a `GET /members` at a peer address of the raft network (`raftHttpNet`)?

1. **The server's own answers**, `http.srvAnswers`: ten bodies, `"400 Bad Request…"`, `""`,
   `"431 Request Header Fields Too Large"`, `"Unsupported transfer encoding"` and `"505 HTTP Version Not
   Supported…"`. None starts with `[` after whitespace, so `arrElems` is `none` for each. This is checked by
   `decide` in `membersElemsOk_srvAnswers`, the same way `membersBodyOk_srvAnswers` is checked. They survive.
2. **Go's mux**: `404 page not found\n` (`membersElemsOk_notFound`) and the redirect bodies (empty, or `<a href=…`;
   `membersElemsOk_redir`). Neither is an array. They survive.
3. **etcd's members handler** (`server/etcdserver/api/etcdhttp/peer.go:108-123`, the pinned fork):
   - The `405` body is `"Method Not Allowed\n"` (`allowMethod`, `utils.go:28-35`). It cannot occur at a `GET`, and
     it is not an array anyway.
   - The `400` body is `"bad path\n"`. Not an array.
   - The `200` body is `json.NewEncoder(w).Encode(h.cluster.Members())`: a JSON array of objects, one per member, or
     `null`. Each object has exactly the keys of `Member`'s fields (`member.go:29-47`): `id`, `peerURLs`,
     `isLearner` (`omitempty`), `name` (`omitempty`) and `clientURLs` (`omitempty`). The embedded structs flatten
     into those keys, so no key repeats and no two keys case-fold to each other. `peerURLs` and `clientURLs` each
     occur at most once, so the generated decoder's stuck case (a second non-empty array into a slice that is
     already set) cannot occur. B3's `memNoStuck_encB` (branch `member-rt/2026-12-04`, session 94365971, in
     progress) proves this of the encoder's output, `memberEncB`.
   - `Encode` writes its whole buffer with one `Write`. A short write (a connection that breaks) leaves the client a
     prefix, and the prefix is covered by `arrElems_prefix`. The trusted clause is about `w`, the whole answer.
   This answer survives.
4. **The other handlers** on the peer mux (`/raft`, `/raft/stream/`, `/raft/snapshot`, `/raft/probing`,
   `/version`, `/leases`, `/members/promote/`, the downgrade path). Their paths differ from `membersPath`, so the
   clause does not apply to them (`raft_ne_members`, `streamPfx_ne_members`, `dgProtoOk_raft`, …).

## What the clause does not claim

It says nothing about Go's encoding/json, which never gets stuck: on a repeated key it overwrites the earlier
value. The stuck case belongs to the model (jsongen's `jsoncodec.Stuck()`; the owner ruled it a premise, see the
ledger's json-member2 entry). So the clause is a fact about real etcd answers that the model needs, not an
assumption about Go's runtime.

## Verdict

**Survives** (2026-12-04). Discharged in Lean at every server-made and mux answer. etcd's `200` answer is not
modelled in `raftHttpNet`'s handler proofs (its `200` is trusted text, as `membersBodyOk` already was), and the
argument above (with B3's `memNoStuck_encB`, once it lands) is what supports it.
