# `MustSaveMemberToBackend.spec` at the defined encoder (2026-12-04, recover-b3; brief review)

**Axiom:** `schema.membershipBackend.MustSaveMemberToBackend.wp_proof`
(`Spec/go_etcd_io/etcd/server/v3/storage/schema/membershipBackend__MustSaveMemberToBackend.lean`). It is reviewed
as it would read after the B3 packet (`notes/recover-proof.md`, "B3 (recover-b3, 2026-12-04): packet", items 1-3).
The packet is proposed and not applied:
- `apply.MemberM` gains `peerNil`;
- `membership.memberAt m q mm` gains `⌜mm.peerNil = true ↔ pu = slice.nil⌝`;
- `apply.memberEnc mm := membership.memberEncB mm.peerNil mm`.

The axiom's text is unchanged. Go: etcd at the examples' pin, go1.27.3.

**Verdict: survives** the attacks below. It was refuted at the opaque encoder (`member-save-nil-peerurls.md`); the
defined encoder closes that finding. No Lean counterexample was attempted.

## Attacks tried

1. **Two renderings of one record** (the 2026-11-24 finding: `"peerURLs":null` against `[]`). Blocked: `memberAt`
   now fixes the slice's nil-ness through `mm.peerNil`, and `memberEncB` reads it. `TestPeerURLsNilVsEmpty` shows
   the two renderings; `TestMemberEncBDiff` matches each of them.
2. **Bytes differing from `json.Marshal`**:
   - HTML-safe escapes `<>&`, `\"`, `\\`, control bytes, U+2028/U+2029, non-ASCII, invalid UTF-8 (coerced to
     U+FFFD by both Go and `jsonQuote`), `id` at 0, 2^63 and 2^64-1;
   - learner or not, empty or non-empty name, client URLs nil, empty or non-empty.

   `TestMemberEncBDiff` (`examples/axiomcx/memberencnil`) found no difference in 20000 random members. That the
   model's encoder writes `memberEncB` is proved separately (`membership.memberJson_eq_encB`).
3. **The client-URL slice's nil-ness**: `Attributes.ClientURLs` is `omitempty`, so nil and empty are both omitted.
   `memberEncB` omits it exactly when `clientURLs = []`. Blocked.
4. **`types.ID` with its own JSON method**: it has none (`ID.String` only), so it is written as a number. This is
   what the test observes and what `decU64` writes. Blocked.
5. **A missing `members` bucket** (`UnsafePut` into a missing bucket is fatal): excluded by the premise
   `(bk.lookup "members").isSome`.
6. **The record changing during the save**: `memberAt m 1 mm` gives full ownership of the scalar fields and the peer
   URLs, and the client URLs are `↦*□` (read-only). No other thread can write them. Blocked.

## Not tried

- A Lean proof of a counterexample (there was no gap to prove).
- The batch and critical-section part of the triple (`csContractA`, `bkWT`, `rbOwnIn`). It is unchanged by B3 and
  was reviewed in `members-save-delete-api.md`.
