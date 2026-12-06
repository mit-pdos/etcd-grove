# `auth.authStore.AuthInfoFromTLS.wp_proof` at the off modes `.offN γo` (#89 1d.2)

Fresh non-author review, 2026-12-05, branch `i89-1d2` (`0d05d66818`, on `8a6927b7ef`). By reading
only: no Lean run (VM busy, local Lean forbidden), no Go test (none needed: see "Evidence").

## Axiom

- `auth.authStore.AuthInfoFromTLS.wp_proof` (`Proof/go_etcd_io/etcd/server/v3/auth/authStore__AuthInfoFromTLS.lean`),
  statement `auth.authStore.AuthInfoFromTLS.spec` (`Spec/go_etcd_io/etcd/server/v3/auth/authStore__AuthInfoFromTLS.lean`):

  ```
  ∀ st R M ctx,
  {{ isPkgInit auth ∗ authInv st R M ∗ peer.peerCtxOk ctx ∗ metadata.incomingCtxOk ctx }}
    st.AuthInfoFromTLS(ctx)
  {{ (a : Loc), RET #a; authInfoRO a }}
  ```

  `authInfoRO a`: `a = nil`, or `a ≠ nil` with `Username`/`Revision` read-only. The post mentions
  neither `st` nor `M`.
- What changed on the branch: `AuthMode.off` became `AuthMode.offN (γo : OffNames)`
  (`Model.lean`, `abbrev AuthMode.off := .offN default`), and `authInv`'s components got off-mode
  arms (`revCur M r := offTie γo ½ (uint.nat r)` at `.offN γo`; `beP`, `beOkM`, `enabledP`,
  `cacheP`, `guardQ`, `tokenProviderOk`). The axiom's text did not change; it now quantifies over
  every `γo`.

Users: `isReqAuth_of_authInv` (`etcdserver/AuthReqDerive.lean:169`, at an arbitrary `M`, so
at `.off` through the off-mode server kit), `AuthApplyOn.lean:78` (`.on γa`), `AuthSrv.lean`,
`AuthSrvLinked.lean` (on), `Link.lean:3864` (`wp_AuthInfoFromTLS`).

## The code

Fork pin `.lake/go-src/etcd` (`d60ae05`), `server/auth/store.go:1031-1075`:

```go
func (as *authStore) AuthInfoFromTLS(ctx context.Context) (ai *AuthInfo) {
	peer, ok := peer.FromContext(ctx)
	if !ok || peer == nil || peer.AuthInfo == nil { return nil }
	tlsInfo, ok := peer.AuthInfo.(credentials.TLSInfo)
	if !ok { return nil }
	for _, chains := range tlsInfo.State.VerifiedChains {
		... ai = &AuthInfo{Username: chains[0].Subject.CommonName, Revision: as.Revision()}
		md, ok := metadata.FromIncomingContext(ctx) ...
		as.lg.Warn(...) / as.lg.Debug(...) ...
	}
	return ai
}
```

grpc v1.84.0 (and `models/grpc/peer/peer.go:80`): `FromContext` is
`p, ok = ctx.Value(peerKey{}).(*Peer)`. The function is names-only in the translation
(`Code/go_etcd_io/etcd/server/v3/auth.toml`), so the axiom is the whole meaning of the call.

**Key observation.** The store `as` is read only after a successful `credentials.TLSInfo`
assertion (`as.Revision()`, `as.lg`). Before that the method touches only `ctx.Value(peerKey{})`
and the returned `*Peer`'s `AuthInfo`.

## Attacks tried

1. **Off-mode precondition too weak for what the body needs.** The weaker `authInv … (.offN γo)`
   would matter only if the body used a component that weakened. `peer.peerCtxOk ctx` gives
   `ctx.Value(peerKey{})` returning one `v` with `peer.peerHeld v` (`Proof/context/LibKeys.lean:241`):
   either `v` is not a `*peer.Peer` (assertion fails, `return nil`), or a non-nil `*Peer` frozen
   (`l ↦□ pv`) whose `AuthInfo` is `nil` (`return nil`) or insecure's `info` (the `TLSInfo`
   assertion fails, `return nil`). So in every case allowed by the pre, the method returns `nil`
   without reading `as` at all: `authInv` (at any mode, even `.any`) is not used. **Fails.**
2. **Robustness if the TLS path were reachable** (if `peerHeld` were ever widened). It reads
   `as.revision` atomically and `as.lg` read-only. `revInv st M := ∃ r, aF revision st ↦ r ∗ …`
   holds the cell at every mode, including `.offN γo` (only the ghost side, `revCur`, changed:
   `offTie γo ½ r`), inside `inv authRev`, so an atomic load opens it and closes it unchanged;
   `lg ↦□ lg ∗ zapLoggerOk lg` is mode-independent; `st ≠ null` is in `authInv`. The post gives no
   fact relating the returned `Revision` to `M` or to `offTie` (it is `↦□ rev` for some `rev`), so
   a frozen-at-1 off revision is not contradicted. **Fails** (the off arms would suffice even there).
   (The real risk on that path, a nil `*x509.Certificate` in `chains[0]`, is excluded by `peerHeld`
   having no `TLSInfo`; it was the gap of the old opaque `transportPeer`, already noted in
   `notes/audit.md`.)
3. **Nil or typed-nil receiver / peer.** `authInv` gives `st ≠ null`; anyway the reachable paths
   never dereference `as`. A typed-nil `*Peer` is impossible under `peerHeld` (`l ↦□ pv` forces
   `l ≠ null`) and is caught by `peer == nil` regardless. Comparing an interface with `nil` and a
   comma-ok assertion never panic. **Fails.**
4. **Context `Value` panicking or varying.** Excluded by `peerCtxOk`'s `context.valueAt … (· = v)`
   (the premise-fixes-8 S2 fix, `examples/premisefix/ctxvalue`); `metadata.incomingCtxOk` is read
   only on the TLS path. **Fails.**
5. **Postcondition over-claims.** The post at a `nil` result is `⌜a = null⌝`, true. No ownership or
   ghost resource is returned, nothing tied to `γo`; the pre's resources are all persistent
   (`authInv_persistent`), so nothing is duplicated. **Fails.**
6. **Cross-world check** (SKILL step 3): the post has no pure equation over an opaque function of a
   pointer; the pre's pure facts are about `v`'s shape only. Not applicable.
7. **Concurrency.** The reachable body reads only frozen cells (`↦□`) and calls `Value`
   (persistent spec); no lock, no write. A concurrent auth enable/disable or off-mode revision
   tie step cannot affect it. **Fails.**
8. **Interacting axioms.** No other axiom constrains the same method; `isReqAuth`'s TLS clause is
   derived from this one by `isReqAuth_of_authInv` (proved). The new `OffNames` only add names the
   axiom ignores.

## Verdict

**Survives at every mode, including every `.offN γo`.** The triple is true of the fork's code
independently of `authInv`: under `peerCtxOk` the method always returns `nil` before the store is
read, and even on the (unreachable) TLS path the off-mode `authInv` still provides the atomic
`revision` cell and the logger. The weakening of `authInv`'s off arms adds no claim the Go code
fails.

Hygiene (not a soundness issue): since `peerHeld` excludes `TLSInfo`, the axiom's `authInv` and
`incomingCtxOk` premises are unused, and the post could be `a = null`; the method's body could be
translated and proved outright over `peerHeld` once `credentials.TLSInfo`'s type is translated
(today the axiomatized type is what keeps it names-only).

## Evidence

Reading of `store.go:1031-1075` at the pin, grpc v1.84.0 `peer/peer.go:80` and the model's copy,
`LibKeys.lean` (`peer.peerHeld`, `peer.peerCtxOk`), `InvAuth.lean` (`authInfoRO`, `revCur`,
`revInv`, `authInv`), `Model.lean`'s diff against `origin/lean`, and the users above. No Go test:
every path the pre admits is a `return nil` at the first two `if`s, which a test would only restate.
