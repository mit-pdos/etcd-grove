# pinB r1: net/http routes R1 and R4 (#94 batch B, 2026-12-16)

Helper r1 of zeldovich-proving-2's pinB lead. Branch `p2-pinB-r1/2026-12-16` (off `p2-pinB/2026-12-16`). Routes of
`/shared/tmp/ps2/pinA/http/SCOPE.md` section 4. No interpretation (G-6) is involved: R1 and R4 are proofs, not witnesses.

## R1: `http.ReadFull_resp_ok`, proved

`Proof/net/http/Axioms.lean`, `theorem ReadFull_resp_ok`: Perennial's `io.ReadFull.wp_proof` (`io.wp_ReadFull`, go1.27.3
`io/io.go:327`, over `ReadAtLeast` `:336-352`) of the reader contract `io.readerOk ri (fun _ _ => True) S E` with
`S r := respReader H rd R γk st r ∗ □ ∃ w, ⌜r <+: w⌝ ∗ resp R γk st w` and `E _ e := errStrOk e`, each `Read` by
`respRead_ok` (still an axiom); `io.ErrUnexpectedEOF` is an `errors.New` error (`errorString_errStrOk`). The same
shape as `ReadFull_stream_ok`.

Spec change (ledger entry: `/shared/tmp/ps2/pinB/r1/ledger.md`, for the lead to move into `notes/specs-only/ledger.md`):
`ReadFull_resp_spec`'s precondition gains `isPkgInit pkg_id.io`, `rd ≠ nil` and `□ ∃ w, ⌜r <+: w⌝ ∗ resp R γk st w`.
Why each is needed:
- `isPkgInit io`: `io.ReadFull.spec` takes it (the values of `io.EOF`, `io.ErrUnexpectedEOF`), and so does `respRead_spec`
  (`io.EOF`'s value).
- `rd ≠ nil`: the opaque `respReader` does not give it; `io.ReadFull(nil, p)` with `len(p) > 0` panics at the first
  `Read`. `RoundTrip` gives it (`respAt`).
- the prefix fact at `r`: `ReadFull` of an empty `p` returns `0, nil` with no `Read` (`ReadAtLeast`'s loop does not
  run), and the post still claims `□ ∃ w, r <+: w ∗ resp w`. Every `Read` gives the fact for what it has read, but the
  opaque `respReader` does not keep it. `RoundTrip` gives it at `[]` (`roundTripperOk`'s `□ ∃ w, resp R γk st w`).

The post is unchanged. Callers fixed:
- rafthttp's `respReader_readFullAt` (`Reader.lean`) keeps the prefix fact in its state;
- `streamReader.decodeLoop`'s spec takes `□ ∃ w, resp R γk 200 w`;
- `streamReader.dial`'s spec gives it (from `RoundTrip`'s);
- `streamReader.run` passes it on.

No top-level statement changes.

Pin rows expected to clear: `dyn http.ReadFull_resp_ok .Error`, `.Is`, `.Unwrap` (3). `tcb-baseline`: −1 axiom
(`http.ReadFull_resp_ok`). The theorem rests on `respRead_ok` and Perennial's `io`, so the rows of `respRead_ok` remain.

## R1b: `http.ReadAll_resp_ok`, `http.ReadAll_any_ok`: not provable as stated

- `ReadAll_resp_ok`, over Perennial's `io.ReadAll.wp_proof`, needs three things nothing gives:
  - `isPkgInit io` and `rd ≠ nil`: premises the callers can discharge, as in R1. Callers: `pipeline.post`,
    `streamReader.dial`, `getClusterFromRemotePeers`. They hold `RoundTrip`'s/`Client.Get`'s `respAt`; `isPkgInit io`
    comes from `iPkgInit`.
  - The length bound `∀ r, S r ⊢ ⌜r.length < 2^60⌝` of `io.ReadAll.spec`. This one has no producer. Perennial's model
    of `ReadAll` would overflow its `int` sizes past `2^63`. No net/http fact bounds a body: `respRead_spec`'s post,
    `respReader`, `resp` and `roundTripperOk` give no length. Supplying it means a new trust claim, either in
    `respRead_spec`'s post (`(r ++ ys).length < 2^60`) or as a law of `respReader`. That is an axiom change, not done
    here: it needs a ledger entry and E's approval. The prefix fact is not a problem: `ReadAll` always calls `Read` at
    least once.
- `ReadAll_any_ok`: `respReadAny` has no `Read` contract at all (opaque, no law). There is nothing to prove it from:
  it would need the producer's model (SCOPE 2b).

## R4: `http.MaxBytesReader_implOk`: plan only, not done

The translation is this repository's goose configuration (`Code/net/http.toml`), not Perennial's. `maxBytesReader`'s type
is axiomatized, because `imports` lacks `io` (its field `r io.ReadCloser`). `MaxBytesReader` and `maxBytesReader.Read`
are `trusted` (`TrustedCode/net/http.lean`).

What a proof over the bodies (go1.27.3 `request.go:1209-1214, 1226-1270`) needs:
1. `Code/net/http.toml`:
   - add `io` to `imports`, so that `maxBytesReader` and `MaxBytesError` translate. This changes the translation of
     every net/http type with an `io` field, all mechanical, and rebuilds everything above net/http;
   - translate `MaxBytesReader`, `maxBytesReader.Read`, `maxBytesReader.Close` and `MaxBytesError.Error` with their bodies.
2. `Read`'s overflow branch calls `res.requestTooLarge()` on the writer (`l.w.(requestTooLarger)`, `server.go:566-572`).
   That function writes `*response` fields (`closeAfterReply`, `requestBodyLimitHit`) and, before the header is
   written, `w.Header().Set("Connection", "close")`. `response`'s type cannot be translated (its `conn`, `bufio` fields),
   and `respHdrs` is sealed, so `response.requestTooLarge` stays trusted. **It needs its own axiom**: a
   `requestTooLarge_typedOk` stating that from `respHdrs wr hs` with `wr` a `*response` (`respHdrs_ty`), it returns
   `respHdrs wr hs'` with `hs' = hs ∨ hs' = hdrSet hs "Connection" "close"`. This is the `RespHeader_typedOk` pattern.
   It has no error, so no dyn pin row.
3. A proof of `MaxBytesReader_implSpec` over the bodies:
   - the limited reader's state `S' r` is its fields `n = n0 - len r`, `err` (sticky: `nil`, or an error with
     `mbErrTree` and the wrapped reader at `F`/`E`), the wrapped reader's `S r`/`F r`, and `respHdrs wr hs'`;
   - the type assertion to `requestTooLarger` uses `*response`'s method set;
   - `MaxBytesError` is allocated for `mbErrTree`.

   About 300-400 lines.

Net effect: one axiom traded for a smaller one (`MaxBytesReader_implOk` replaced by `requestTooLarge_typedOk`). The two
pin rows `dyn http.MaxBytesReader_implOk .As .Unwrap` clear, and no row is added. The brief says "no new axioms", and the
memory rule says trusted-code changes need coordinator-E's approval first, so this is reported as a plan, not done.

## Findings

- No FALSE axiom found.
- `ReadFull_resp_spec` (an axiom until now) claimed things not provable from the boundary's own predicates (above):
  `rd ≠ nil` and, for an empty buffer, the prefix fact. Both are true of Go in the intended reading of the opaque
  `respReader`, so it was not false, only unprovable. The new premises make it a theorem.
