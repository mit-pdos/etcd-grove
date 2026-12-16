# #94 pinH H0: the net/http unit's axioms restated so that a G-6 witness can be written (2026-12-16)

zeldovich-proving-2 (pinH). Design: #94 7776558910 (`/shared/tmp/ps2/pinH/DESIGN.md`); approved by coordinator-E,
#94 7776616491 item 1 ("a restatement: land it ahead, showing the `rfl` theorems and fp_diff naming only the restated
definitions"). No claim changes; no row clears (the model, H1/H1v or #24 phase 7 S5, comes later: E's item 3).

## Why

The pin gate's witnesses (`etc/PinCheck.lean`, "Witnesses") match an axiom's statement as written: only opaques that
occur in it can be replaced (a `val` body by a model, a sealed predicate `c` by its interpretation `c.interp`). The
net/http axioms named neither: their sealed predicates (`respWriterOpq`, `respReader`, ..., `httpCliP`, `httpSrvP`,
`urlOf`) only through definitions (`respWriter`, `handlerOk`, `roundTripperOk`, ...), and seven of them a method body
only through `net.http.Assumptions`' `MethodUnfold` (`response.Write.impl`, `body.Read.impl`, ...), as
`NewTimeoutTransport`'s post did `Transport.RoundTrip.impl` (SCOPE P1 and P3, `/shared/tmp/ps2/pinA/http/SCOPE.md`).

## What

- `Proof/net/http/Preds.lean` (defs tier): `HttpPreds GF`, one field per sealed predicate of the unit (20), the
  scoped notation `httpPredsLit` for the record of the real opaques, a copy over the record (`...P Q`) of every
  definition the axioms reach them through, each with `X_lit : XP httpPredsLit … = X …` by `rfl`; `transportRtOkP`
  (RoundTrip's triple of a body applied to `#tr`) and `roundTripperOk_of_transportRtOk` (under net/http's
  `Assumptions`). The original definitions and every caller are unchanged.
- The axioms, stated at `httpPredsLit` (so each names every opaque of the record):
  - names kept (old statement = the theorem `X_lit`): `Serve`, `Error`, `NewRequest`,
    `NewServeMux`, `WithContext`, `ClientGet`, `Handle`, `HandleFunc`, `CloseIdleConnections` `_implOk`,
    `ReqContext_implOk`, `leasehttp.ClientDo.implOk`, `probing.NewHandler.implOk`,
    `transport.NewTimeoutTransport.implOk` (also P3: its post is `transportRtOkP … Transport.RoundTrip.impl tr`);
  - P3 over the pinned bodies, renamed `_typedOk` -> `_implOk` (`X_typedOk` now a theorem by `MethodUnfold`):
    `respWrite`, `respWriteHeader`, `RespHeader`, `Flush` (`response.*.impl`), `bodyRead`, `bodyStreamRead`
    (`body`/`noBody`/`expectContinueReader` `.Read.impl`, one conjunct per disjunct of `srvBodyTyOk`),
    `ReqBodyClose` (the three `.Close`; `noBody.Close` is translated); and, on top of pinB r3's client-body typing,
    `respRead`, `RespClose`, `RespCloseAny` (over the five `cliBodyTyOk` types' `.Read.impl`/`.Close.impl`);
  - P1 only, renamed `X` -> `XP` (old name a theorem): `respReadAny_of_ok`, `ReadAll_any_ok`,
    `URLString_ok`, `reqURL_ok`, `mux_handlerOk_ok`,
    `leasehttp.transportErr_notLeaseNotFound`, `rafthttp.netErrNotRemoved_ok`.
- `MaxBytesReader_implOk`: restated here first, then dropped in the merge with pinB's R4 (landed first, as agreed
  with the pinB lead and coordinator-E), which proves it over the translated body; R4's new
  `requestTooLarge_typedOk` is left as R4 states it (P1 for it goes with the model).
- Left: `ReadAll_resp_ok` (untouched), `ReadFull_resp_ok` (proved by pinB); `mux_handlerOk_ok` and `probing.NewHandler.implOk`
  still claim through method entries their statements do not name (`ServeMux.ServeHTTP.impl`,
  `httpHealth.ServeHTTP.impl`): P3 for them goes with the model.

## Evidence

Each restated axiom's old statement is a theorem proved from it (`X_lit`, the `X_ok`/`X_typedOk`/`wp_proof` theorems
unchanged in name and statement), so the trust base claims exactly what it did. Proof fingerprint lean vs branch: see
the review post (only the added definitions and the restated axioms differ).

`TrustedCode/net/http.lean`: the bodies' docstrings now name the `_implOk` axioms (docstrings only). `etc/axiom-tok-allow.txt`: the
entries of the two renamed axioms with entries (`respRead_implOk`, `leasehttp.transportErr_notLeaseNotFoundP`) renamed,
reasons kept. `etc/bounds-allow.txt`: `Serve_specOfP`, the copy of `Serve_specOf`'s reader-slot stock.
