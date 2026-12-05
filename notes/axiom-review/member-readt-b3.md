# Axiom review: `MustReadMembersFromBackend.wp_proof`, whole records (B3, 2026-12-04)

- **Axiom**: `schema.membershipBackend.MustReadMembersFromBackend.wp_proof`
  (`Proof/go_etcd_io/etcd/server/v3/storage/schema/membershipBackend__MustReadMembersFromBackend.lean`, its triple in
  `Spec/.../schema/membershipBackend__MustReadMembersFromBackend.lean`), with the new post of B3 (coordinator-E, #50
  7419009237; uncommitted in the B3 worktree): `membership.membersReadT mp bk ∗ rp ↦$ (membersOfBk bk).2`
  (`Proof/go_etcd_io/etcd/server/v3/etcdserver/InvRest.lean`). The premise is unchanged: `membersDecode bk` (every
  `members` entry `memberKey mm.id ↦ memberEnc mm`, every removed key a `memberKey`), with `memberEnc mm` now
  `membership.memberEncB mm.peerNil mm`.
- **Go**: the etcd fork at the examples' pin `d60ae05955c4`: `server/storage/schema/membership.go:84-117`
  (`MustReadMembersFromBackend`, `readMembersFromBackend`), `server/storage/schema/snapshotmeta/read.go:54-79`
  (`ReadMembers`, `MustParseMemberID`), `server/etcdserver/api/membership/member.go:28-47`; encoding/json of go1.27.3.
- **Verdict: survives.** No Lean counterexample: no attack found a gap to prove.

## What the post claims

1. One record per key: `ml` holds `id` iff the `members` bucket holds `memberKey id`.
2. Every value decodes without error under `memDecodeT ⟨id,[],false,[],[],true⟩`, the pure model of the generated
   `(*Member).JSONModelUnmarshal` (`api/membership/JsonDecMemberT.lean`).
3. Each record `l` is `memDecPostT l st` for that decoding `st`: `l ↦ v'` (whole, fresh), its URL slices owned with
   `st`'s contents, its ID, learner flag and name `st`'s. Each URL slice is nil when `st.peerNil`/`st.clientNil`
   (only that direction). And `st.m.id = id`, the key.
4. The removed map is `removedMap`: `true` at each id whose key is in `members_removed`.

## Attacks tried

1. **Real encoding/json disagrees with the model's decoder on what the apply thread saves.** The new
   `TestMemberSaveReadT` (`examples/axiomcx/memberencnil/memberreadt_test.go`) tests this. It makes 20000 random
   members with the generator of `TestMemberEncBDiff`:
   - names and URLs with HTML escapes, `"`, `\`, control bytes, DEL, non-ASCII, invalid UTF-8, a lone surrogate's
     bytes, U+2028/9 and astral characters;
   - nil, empty non-nil and non-empty URL slices;
   - learners or not, and ids 0, 2^63-1, 2^63, 2^64-1 and random ones.

   It saves them through the real `MustSaveMemberToBackend` into a real backend (`betesting.NewDefaultTmpBackend`),
   50 per round, deleting one per round, and reads them back through the real `MustReadMembersFromBackend`. For
   each member, the record read equals what a Go transcription of `memDecodeT` (below) predicts from the raw bytes:
   ID, name, learner flag, both URL lists, and each URL slice nil **iff** the decoder says so. The test checks iff,
   which is stronger than the post's `→`. The decoding never errs and never gets stuck, and its id is the key. The
   removed map holds exactly the deleted id. PASS.
2. **The transcription is unfaithful** (so the test would say nothing about `memDecodeT`). The mirror follows
   `decMember`/`memLoop`/`memMember`/`memField`/`decStrs`/`strsLoop` line by line. It runs over
   `models.lab/jsoncodec`'s Go helpers, whose proved specs (`Net/Spec/models_lab/jsoncodec/`) are the pure forms
   `jAt`, `jEnd`, `jEmpty`, `jNext`, `jMem`, `jStr`, `jBool`, `jUint` stand for. It checks each premise those
   pure forms check, returning `stuck` where Lean returns `none`.

   `TestMemDecodeTMirror` checks the mirror against real `json.Unmarshal(v, &m)` (with `m := &Member{ID: id}`, as
   `ReadMembers` does) on 30 hand-written values. Each value also has a stated expected outcome, so a vacuous
   mirror fails. The values cover:
   - `null` and `[]` URL lists, and missing keys;
   - case-folded keys (`"ID"`, `"PEERURLS"`, `"ClientUrls"`);
   - an escape soup with surrogate pairs, an unpaired surrogate, `�` and raw invalid UTF-8;
   - wrong kinds (`"id":"1"`, `1.5`, `-1`, 2^64, `"peerURLs":"x"`, `[1]`);
   - a `null` element, an unknown nested key, and repeated keys (`id` twice; `peerURLs` set then `null`, `[]` or
     set again, exact or folded).

   Results: everything the mirror decodes, Go decodes to the same record, nil-ness included. Everything it calls
   `bad`, Go rejects. The only `stuck` cases are the two the model's docstring names (a non-empty array into a
   slice already set). The mirror's own fidelity to the Lean text is by reading, not by a machine check (caveat).
3. **`null` as a whole value.** `memDecodeT` accepts `null` and leaves the preset record. Real
   `json.Unmarshal(null, &m)` into the `**Member` sets `m = nil`, so `ReadMembers` stores a nil record, which
   `memDecPostT` (`l ↦ v'`) excludes. `TestMemDecodeTMirror` shows both. Blocked by the premise: `memberEncB`
   always starts with `{`. This was the pre-B3 finding `TestReview5NullMemberValue`.
4. **ID other than the key.** `ReadMembers` presets `ID` to the parsed key, and `json.Unmarshal` overwrites it with
   `"id"` (no `omitempty`). Under `membersDecode` the value is `memberEncB … mm` under `memberKey mm.id`, whose
   `"id"` is `decU64 mm.id`. `BackendMemberKey`'s hex parses back (`types.parseUint_idStr`). Checked on every
   record of the test, including ids 0 and 2^64-1.
5. **Ownership.** Each record is a fresh `&Member{…}`, and json allocates fresh URL slices (`[]` and arrays; `null`
   and a missing key leave nil, which `nil ↦* []` covers). So the `[∗map]` of whole records and slices is
   disjoint and owned by the caller. The map itself is fresh (`make` in `ReadMembers`), as is the removed map.
6. **Removed map.** `mustParseMemberIDFromBytes` of each `members_removed` key gives `true`. Under the premise each
   key is a `memberKey id`, which `removedMap` reads at the same id. Tested (one deletion per round).
7. **Cross-world.** The post's pure facts are about the ghost bucket map `bk` and pure functions, not about an
   opaque function of a pointer. No entailment is involved.
8. **A pure fact false for some `mm`.** Claim 2 says `memDecodeT` succeeds on `memberEnc mm` for *every*
   `apply.MemberM`, not only for members Go can make. That is a statement about Lean functions. The encoding's
   grammar is fixed (distinct exact keys, `decU64`, `jsonQuote`'s valid JSON strings). So the decoder meets no
   repeated key, no wrong kind and no number out of range. Every string `jsonQuote` writes is valid JSON (the 20000
   saves through the real `json.Marshal`, which `memberEncB` equals byte for byte, all decoded without error). The
   pending round-trip theorem (`memDecodeT (memberEncB …)`, `notes/recover-proof.md`) will prove it.

## Caveats and not tried

- The post claims a URL slice is nil only when the decoder says nil (`→`). A consumer that re-saves a read record
  under `memberAt` (which needs `↔`) cannot get the other direction from this post. That is a completeness gap,
  not a soundness one (Go: `[]` reads back as a non-nil empty slice, as the test checks).
- `st.m.peerNil` stays `true` in every decoded state (the decoder never sets it; `st.peerNil` is the real flag).
  This is harmless today: no post reads `st.m.peerNil`. A proof that turns `st.m` into a `MemberM` must take
  `peerNil := st.peerNil`.
- The mirror is a hand transcription, and the helpers' Go code is trusted to equal their translations.
- No Lean counterexample was attempted. The lock and read-buffer part of the triple (`rbOwnIn`, `bkRPool`) is
  unchanged by B3 and was reviewed in `members-save-delete-api.md` and `members-of-bk.md`.

## Addendum: the converse peer-URL clause (recover-proof item 2, fresh review, 2026-12-04)

- **Change reviewed**: `6f6b0b7873` on `recover-proof/2026-12-04` (ledger 2026-12-04, "the members read's records: a
  peer-URL slice decoded from an array is non-nil"). `memDecPostT`'s pure part gains
  `st.peerNil = false → v'.RaftAttributes'.PeerURLs' ≠ slice.nil`. The axiom now claims the peer slice's nil-ness both
  ways, which closes the first caveat above for the peer URLs. The client URLs keep `→` only. The reviewer did not
  write the change.
- **Verdict: survives.** No byte string, whether the premise allows it or not, makes the real read return a nil
  `PeerURLs` while `memDecodeT`'s `peerNil` is false.

**Why it holds.**
- *Where the model sets the flag.* In `memDecodeT`, `peerNil` starts `true` (`memSt0`). It changes only in
  `memField .peer`, through `SRes.apply`:
  - `.null` sets it `true`;
  - `.arr _` (`[]` or a non-empty array) sets it `false`;
  - `.keep` (a value of another kind) records an error, so `memDecodeT` is `none`.

  A non-empty array into a slice already set is `none` (stuck). So `peerNil = false` means the last peer key the
  decoder mapped held an array.
- *What Go does with an array.* Go's encoding/json (go1.27.3, `decode.go`'s `array`) decodes `[]` into a slice with
  `v.Set(reflect.MakeSlice(v.Type(), 0, 0))`, which is non-nil whatever the slice held before. It decodes a non-empty
  array by growing a fresh slice, which is also non-nil.
- *Nothing changes the record afterwards.* After `json.Unmarshal`, the record goes into the map as decoded
  (`snapshotmeta.ReadMembers`, `read.go:54-70` at `d60ae05955c4`). `Member` and its embedded structs have no
  `UnmarshalJSON`, and neither has `types.ID`.
- *Key matching agrees.* Go looks a key up by its exact name first, then by `foldName`, which maps each rune to the
  smallest rune of its `SimpleFold` orbit (`fold.go`); this is `bytes.EqualFold`. The model's `memFieldOf` checks the
  exact names first, then Perennial's `strings.equalFold`, which uses the same `SimpleFold` orbit
  (`Perennial/Spec/strings/EqualFold.lean`).
- *Under the premise the question does not arise.* `memberEncB` writes one exact `"peerURLs"` key. Its value is `null`
  exactly when `pn && peerURLs = []`, and an array otherwise.

**Cases.** Each case was added to `TestMemDecodeTMirror` unless the table says "already there". For each case the
model decodes, `sameRecord` checks `(m.PeerURLs == nil) == st.peerNil` against real `json.Unmarshal(v, &m)`, with
`m := &Member{ID: 9}`.

| Case | Model | Go |
|---|---|---|
| no `peerURLs` key (`{"id":1}`, `{}`; already there) | `peerNil = true` (initial) | nil |
| `[]`, `[ ]`, `[\t\n\r ]` | `false` | non-nil, empty |
| case-folded keys: `PeerURLs`, `peerurls`, `PEERURLS` | mapped to the peer field, `false` | the same field, non-nil |
| non-ASCII fold: `peerURLſ` (U+017F, raw and as `ſ`) | `false` (`SimpleFold` orbit of `s`) | the same field, non-nil |
| `null` then `[]`; `null` then folded `[ ]` | `false` | non-nil |
| `[]` then `null` (exact or folded); `["a"]` then `null` (already there) | `true` | nil |
| `[]` then `[]`; `["a"]` then `[ ]` | `false` | non-nil, empty |
| `[]` then `["b"]`; `["a"]` then `["b"]` (already there) | stuck (excluded by `memNoStuck`) | not compared |
| `[]` then `true`; `{}`; `"x"` and `[1]` (already there) | error, `memDecodeT = none` | Go errs |
| `[""]`, `[null]`, `["\xff\xfe"]` (invalid UTF-8) | `false` | non-nil, one element |
| `"RaftAttributes":{"peerURLs":[...]}`, `"Attributes":{"clientURLs":[]}` (the embedded structs' names) | skipped, `peerNil = true` | ignored (embedded fields are promoted, not keyed by the struct's name), nil |
| `"peer_urls":[]` | skipped | ignored, nil |

**Go evidence.**
- `TestMemberSaveReadT` now also checks the clause directly. Every saved member whose `PeerURLs` is non-nil must decode
  with `st.peerNil = false` and read back non-nil from the real `MustReadMembersFromBackend`. The test counts the
  empty non-nil ones (`[]string{}`, encoded `[]`) and requires at least one. In the run, 4304 of the 20000 members had
  an empty non-nil peer slice (and 4259 an empty non-nil client slice); all were read back non-nil. `sameRecord`'s
  iff already covered the clause before this addendum.
- `go test ./axiomcx/memberencnil/ -run 'TestMemberSaveReadT|TestMemDecodeTMirror' -count=1 -v` at go1.27.3
  (`GOTOOLCHAIN=local`, the SDK's go1.27.3) passes both tests, with the 23 new mirror cases.

**Not tried / caveats.**
- No Lean counterexample was attempted, since no Go discrepancy was found.
- The mirror is still a hand transcription of `memDecodeT`.
- The client URLs keep the one-way clause. This is a completeness gap only: Go reads `[]` back as non-nil there too,
  and no saved encoding writes `[]` for them, since `omitempty` drops it.
- The `goexperiment.jsonv2` build of encoding/json is not the one etcd ships and was not tested.
