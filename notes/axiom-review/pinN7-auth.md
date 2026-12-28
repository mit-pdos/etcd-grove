# #94 N7: auth's names-only functions and methods over `opaque` bodies (2026-12-15, zeldovich-proving-2)

Same design as N1/N2/N3 (coordinator-E 7742304004, 7742502006; option (a) 7742572960). The three
names-only entries of `go.etcd.io/etcd/server/v3/auth` whose trust-boundary axioms named the table entry
(the pin gate's `unpinned` rows) are goose `trusted` (`Code/go_etcd_io/etcd/server/v3/auth.toml`):
`auth.Assumptions` pin each entry to an `opaque X.impl` (`TrustedCode/go_etcd_io/etcd/server/v3/auth.lean`;
`FuncUnfold` for `redactToken` and `newTokenProviderJWT`, `MethodUnfold (ptr authStore)` for
`AuthInfoFromTLS`). Each axiom is restated as `X.implOk : X.implSpec X.impl`
(`Proof/go_etcd_io/etcd/server/v3/auth/ImplOk.lean`), with `X.implSpec impl` the old `X.spec` with `impl`
in place of the entry, and the same section variables (instance arguments) as the old axiom.
`X.wp_proof : X.spec` is now a theorem from it (`redactToken.wp_proof` now takes `[auth.Assumptions]`,
which the server's `Link` has in scope). No statement a caller uses changed: no spec change, no ledger
entry. Each axiom has a witness (`ImplOkWitness.lean`): the statement with the opaque replaced by a closed
model lambda, no hypotheses beyond the section's classes.

| axiom (new) | was | Go (etcd fork `8b012706e4ed`, `server/auth`) | witness |
|---|---|---|---|
| `auth.redactToken.implOk` | `.wp_proof` | `store.go:1256-1259`: `hex.EncodeToString(sha256.Sum256([]byte(token)))[:12]` | `implOk_witness`: returns `""` (the post: some string) |
| `auth.newTokenProviderJWT.implOk` | `.wp_proof` | `jwt.go:127-177`: options parsed, key loaded (`golang-jwt`), a `*tokenJWT` or an error | `implOk_witness`: returns `(nil, nil)` (the post states nothing of the pair) |
| `auth.authStore.AuthInfoFromTLS.implOk` | `.wp_proof` | `store.go:1031-1076`: `peer.FromContext`; non-TLS peer gives `nil`; else the first verified chain's common name | `implOk_witness`: returns `nil` (`authInfoRO`'s left disjunct); the real method's result under `peer.peerCtxOk`, which makes every peer's `AuthInfo` nil or insecure's `info` |

## Why not proved over the bodies (step 1 of the brief)

- `redactToken`: `crypto/sha256.Sum256` is Perennial's (a trusted primitive with a spec), but
  `encoding/hex` is not translated in Perennial. With `hex.EncodeToString` translated and specified (a
  string of length `2 * len src`), the `[:12]` slice of a 64-character string is in bounds and the
  proof is a few lines: a Perennial item (a standard-library translation), not done here.
- `newTokenProviderJWT`: `jwtOptions.ParseWithDefaults`/`Key` (`crypto/{ecdsa,ed25519,rsa}`, `golang-jwt`,
  `os.ReadFile`): far outside the translated code.
- `AuthInfoFromTLS`: under `peer.peerCtxOk` the method returns `nil` before touching any TLS state (the
  checked assertion to `credentials.TLSInfo` fails), so a proof over the body would be short; but goose
  cannot translate the body while `credentials.TLSInfo` (its `tls.ConnectionState`, the x509 chains) is an
  axiomatized type, and `peer.FromContext` is names-only. Provable once those types translate.

## `dyn` rows (out of scope: the dyn agent, p2-pindyn)

The old axioms' `dyn` rows (`.Error` of `redactToken`/`newTokenProviderJWT`; `.Done`/`.Error`/`.Value` of
`AuthInfoFromTLS`) were classified Dp/Dc (no G1/G2: no returned value's methods are claimed) in
`/shared/tmp/ps2/dyn/PROPOSAL.md`; they follow the axioms to their new names (`X.wp_proof` -> `X.implOk`),
renamed by hand in `etc/pin-baseline.txt`. No type was pinned. Under the proposed gate change 3 the
witnesses above would clear them.

## Merge note

codex-1's unlanded `518b5a3b9c8` (branches `codex1-*`) also creates
`TrustedCode/go_etcd_io/etcd/server/v3/auth.lean` and `ManualProof/go_etcd_io/etcd/server/v3/auth.lean` and
adds `trusted = ["tokenSimple.genTokenPrefix"]` to the toml: whichever lands second takes the union (one
`trusted` list, both opaques in the TrustedCode file; the ManualProof files are identical).

## 2026-12-28: `redactToken` proved over its body; what stops `AuthInfoFromTLS`

`redactToken` is translated with its body and proved over Perennial's `sha256.Sum256` and this repository's
`hex.EncodeToString`: its axiom and opaque body are gone, and nothing is assumed in their place. SHA-256 is the extension
`sha256Ext sha256NoFilter`, already in the etcd deployments' bundle (`sha256-deployment.md`), so the linked results that
reach it take `[HasExt (sha256Ext sha256NoFilter)]` (`etc/link_exts.py`'s `PROPAGATED`); no top-level statement changes.

`AuthInfoFromTLS` stays an axiom. Its body was proved (over grpc's `peer.FromContext`, proved too), but the proof is not
worth its trust base. The body allocates a `credentials.TLSInfo` on every path that has a peer's `AuthInfo`, so the type
must be a translated struct (`crypto/tls` and `net/url` imported by `credentials.toml`), and its field of type
`tls.ConnectionState` is an axiomatized type: the proof then reaches that type's two generated `sorry`s
(`ConnectionState_typed_pointsto`, `ConnectionState_into_val_typed`), which only the trust-base gate shows. Importing
`crypto/x509` in `crypto/tls.toml` makes `ConnectionState` a struct and removes both, but puts `crypto/x509`'s initializer in
every etcd program: 88 package variables, untranslated, to skip or translate, and two `init` functions to prove
(`constraints.go`'s table loop, `root_linux.go`'s branch for Android). That is the way to retire the axiom.

## 2026-12-28: `newTokenProviderJWT` out of scope

`auth.newTokenProviderJWT.implOk` and its opaque body are deleted, not proved. `NewTokenProvider`'s spec has the premise
that the token type is not `"jwt"`, which every linked use meets (`NewServer`'s `cfg.AuthToken = "simple"`). Covering JWT
tokens needs the constructor's body: `golang-jwt`'s PEM parsers and signing methods, `crypto/rsa`, `crypto/ecdsa`,
`crypto/ed25519`, `os.ReadFile` of the key files.
