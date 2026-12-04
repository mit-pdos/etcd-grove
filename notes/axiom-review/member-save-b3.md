# Axiom review: `MustSaveMemberToBackend.wp_proof` at the defined encoder, applied (B3, 2026-12-04)

- **Axiom**: `schema.membershipBackend.MustSaveMemberToBackend.wp_proof`
  (`Proof/go_etcd_io/etcd/server/v3/storage/schema/membershipBackend__MustSaveMemberToBackend.lean`, its triple in
  `Spec/.../schema/membershipBackend__MustSaveMemberToBackend.lean`). The axiom's text is unchanged. What changed
  (coordinator-E, #50 7419009237; uncommitted in the B3 worktree) is the vocabulary it is written in:
  - `apply.MemberM.peerNil` (`apply/MemberModel.lean`);
  - `membership.memberAt m q mm`'s `⌜mm.peerNil = true ↔ pu = slice.nil⌝` (`api/membership/Defs.lean`);
  - `apply.memberEnc mm := membership.memberEncB mm.peerNil mm` (`apply/RestModel.lean`; `memberEncB` in
    `api/membership/JsonMemberEnc.lean`), until then an opaque.
- **Go**: the etcd fork at the examples' pin `d60ae05955c4`: `server/storage/schema/membership.go:50-61`
  (`MustSaveMemberToBackend`: `json.Marshal(m)`, `LockInsideApply`, `UnsafePut`), `api/membership/member.go:28-47`;
  go1.27.3.
- **Verdict: survives.** This is a fresh review of the packet as applied. The brief review of the proposal,
  `member-save-defined-enc.md`, came to the same verdict.

## Attacks tried

1. **The saved bytes differ from `memberEncB` at the member's actual nil-ness.** `TestMemberSaveReadT`
   (`examples/axiomcx/memberencnil/memberreadt_test.go`, new) now goes through the real save path. It runs 20000
   random members through the real `MustSaveMemberToBackend` into a real backend, then reads the raw `members`
   bucket through a read transaction. Each value equals `memberEncB (PeerURLs == nil) …` byte for byte, over the
   generator's escapes, non-ASCII, invalid UTF-8, U+2028/9, nil/empty/non-empty slices, learners and boundary ids.
   PASS. `TestMemberEncBDiff` gives the same comparison against `json.Marshal` directly, and
   `membership.memberJson_eq_encB` proves that the model's encoder writes it.
2. **Two members equal as `MemberM` but saved differently** (the refutation at the opaque encoder,
   `member-save-nil-peerurls.md`). Blocked: `memberAt` makes `mm.peerNil` the slice's nil-ness, and `memberEncB`
   reads it (`null` against `[]`, `TestPeerURLsNilVsEmpty`). The client URLs are `omitempty` (nil and empty both
   omitted), and `memberEncB` omits them exactly when `clientURLs = []`.
3. **The model's nil-ness disagrees with Go's**, so `memberAt` could hold with `peerNil` wrong for what Go
   marshals. In the model:
   - a slice literal is non-null (`wp_slice_literal_nonnull`), even when empty;
   - `make` with capacity 0 returns a non-null address with no cells (`wp_slice_make3`, its `cap = 0` case);
   - the zero value is `slice.nil`.

   This matches Go, where `[]string{}` and `make([]string, 0)` are non-nil. `slice.nil ↦* xs` forces `xs = []`, so
   `peerNil = true` with non-empty `peerURLs` cannot hold. Even so, `memberEncB` writes the array then (`pn &&
   peerURLs = []`).
4. **`json.Marshal` fails or panics.** It cannot for this type: no channel, func, cyclic pointer, map or
   `Marshaler`, and `types.ID` has no JSON method, so it is written as a number. The `lg.Panic` branch is
   unreachable. The `members` bucket's existence is a premise (`UnsafePut` into a missing bucket is fatal).
5. **The member changes under the save.** `memberAt m 1 mm` owns the scalar fields and the peer URLs, and the client
   URLs are `↦*□`. `json.Marshal` only reads, and the post returns `memberAt m 1 mm` unchanged.
6. **Interaction with the read.** Saving through this axiom, then reading through `MustReadMembersFromBackend.spec`
   (reviewed fresh in `member-readt-b3.md`), gives records `memDecodeT (memberEncB mm.peerNil mm)`. The same test
   shows that real Go reads exactly those (nil-ness included). So a program that saves, reads and checks the
   record cannot prove what Go does not do.

## Not tried

- A Lean counterexample (there was no gap).
- The batch, hook and critical-section part (`csContractA`, `bkWT`, `plHookRO`, `rbPart` → `rbOwnIn`). B3 did not
  change it, and it was reviewed in `members-save-delete-api.md`.
