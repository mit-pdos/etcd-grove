# grpc-d3's connection definitions, stage A and stage 1 (2026-12-03, review r12)

**Axioms.** `grpc.NewClient.wp_proof`, `grpc.ClientConn.{Invoke,NewStream,Close,exitIdleMode}.wp_proof`
over the definitions that replaced the axiom `grpcConn` and the opaques `credsYieldRaw`,
`grpcConnClosedRaw`, `grpcConnOptsRaw`, `grpcConnFresh` (`Proof/google_golang_org/grpc/InvDial.lean`,
branch `grpc-d3/2026-12-03` at `b7d64ba4cd`; #81 group D).

**Verdict.** **Unsound (stage 1), fixed**; stage A sound. U1: `streamChainIs f (some si)` did not mention
`f`, so another connection's chain cells forged `grpcConnOpts conn1 {d1 with streamIc := some evil}`
and `NewStream`'s axiom claimed `conn1.NewStream` runs `evil` (Go: `r12/streamforge/forge.go` panics
under grpc-go v1.84.0 and the model). Fixed by helper d5 (same branch): the `some` arm states
`f = chainStreamClientClosure il` (the translation's own function literal over its captured cell `il`);
the forgery's re-run fails at exactly that equality (`o2.streamInt' = chainStreamClientClosure p` given,
`o1.streamInt' = chainStreamClientClosure p` needed). Caveats 1, 3, 4 below were also fixed (`connMuW`
holds `ccrOk` of a non-nil wrapper; `grpcConnCore` holds `connCtxOk` and `connDialFactsOk`); 2 and 5
are documented in `grpcConnCore`'s docstring as known limits for group C. The review follows as
written (paths under `/shared/tmp/zeldovich-proving-3/grpc/` are the reviewer's scratch).

---


Reviewer r12 (helper of the grpc track lead, session zeldovich-proving-3), axiom skill, read-only.
Worktree `/shared/etcd-grove-wt/r12-ro` (detached at b7d64ba4cd, removed at the end). Inputs:
`d4/REVIEW-INPUT-1.md`, `git diff origin/lean...b7d64ba4cd`, `models/grpc/` at the head.

## Verdict: UNSOUND (stage 1), with one counterexample; stage A is sound

The counterexample: `grpc.ClientConn.NewStream.wp_proof` is false over the new definition of
`grpcConnOptsRaw`. A Go program that panics under real grpc-go v1.84.0 and under the model gets a
no-panic proof from the axioms. Stage A (the update release, `grpcTargetHostOk`) holds.

## U1 (UNSOUND): `streamChainIs f (some si)` does not mention `f`

`InvDial.lean`:

```lean
def streamChainIs (f : GoFunc) : Option GoFunc → IProp GF
  | none => iprop(⌜f = (functions google_golang_org.grpc.defaultStreamInterceptor [] : GoFunc)⌝)
  | some si => iprop(∃ (p : Loc) (sl : GoSlice), p ↦□ sl ∗
      sl ↦*□ [si, (functions google_golang_org.grpc.defaultStreamInterceptor [] : GoFunc)])
```

The `some si` arm says only that *some* read-only cell holds the slice `[si, default]`. Nothing ties
that cell to `conn.dopts.streamInt`. So `grpcConnOpts`, which is no longer opaque, can be forged.
Dial a second connection `conn2` with `WithStreamInterceptor(evil)`. Its `grpcConnOpts conn2` unfolds
to cells `p ↦□ sl ∗ sl ↦*□ [evil, default]`. Those cells, together with `conn1`'s own `dopts ↦□`,
unary and credentials facts, give `grpcConnOpts conn1 {d1 with streamIc := some evil}`, whatever
`conn1` was dialed with. `NewStream`'s axiom then says that `conn1.NewStream` runs `evil`, but Go
runs `conn1`'s real chain (`defaultStreamInterceptor` → `newClientStream`). Before this branch,
`grpcConnOptsRaw` was an opaque that only `NewClient` made, so the hole is new.

- **The program** is `/shared/tmp/zeldovich-proving-3/grpc/r12/streamforge/forge.go`. `evil` returns
  `(nil, errX)`. `conn2` is dialed with `evil`, `conn1` with insecure credentials only, both to
  `passthrough:///127.0.0.1:1`. The program calls `conn1.NewStream(context.Background(), …)` and then
  runs `if err != errX { panic("claim…") }`.
- **It panics** under real grpc-go v1.84.0, go1.27.3 (`real-out.txt`), and under the model
  (`models/grpc/gomodel.py … test -v`). Both print `recovered: claim: conn1.NewStream ran evil`.
- **The Lean core** is in `/shared/tmp/zeldovich-proving-3/grpc/r12/lean/StreamForge.lean`. I did not
  run Lean. To check it, copy it to `Scratch/` in a b7d64ba4cd worktree and run `etc/lean-check.py`
  or `lake env lean` on it. It has two theorems:
  - `r12_forge_connOpts`: `grpcConnOpts conn1 d1 ∗ grpcConnOpts conn2 d2 ⊢ grpcConnOpts conn1
    {d1 with streamIc := some evil}` when `d2.streamIc = some evil`.
  - `r12_newStream_runs_evil`: from `NewStream.spec`, `conn1.NewStream` gets the WP of `streamIcCall
    evil …`.

  The full `Main` triple would add these steps: the `NewClient` axiom twice, the
  `WithTransportCredentials`/`insecure.NewCredentials`/`WithStreamInterceptor` specs, and evil's
  body. I did not write it.
- **Fix.** State the closure's identity in the `some` arm. For example, make `f` the model's
  `chainedInt` closure over `p`, `⌜f = <closure value capturing p>⌝`, so that the cells are `f`'s
  own. Alternatively, keep `grpcConnOptsRaw` sealed (`@[no_expose]` / opaque) until group St states
  it. "The closure's identity is not stated (group St)" is not safe to defer: once the definition is
  public, the weaker fact is forgeable. The unary arm (`dopt.unaryInt = unaryIntOf ics`) and the
  credentials (`↦*□ d.creds` through `dopts ↦□`) are pinned, and `none` is pinned. Only `some` is
  open.

## Stage A

**(i) The update release.** `grpcConnFresh` holds `dghostVar γ.fresh (own 1)`, and `grpcConn` holds
the discarded copy. `own 1 · discard` is invalid, so a client can get `grpcConn` only by giving up
`Fresh`, and cannot keep both. A second `Fresh` at another `γ'` would need a `grpcConnPin conn γ'`,
which needs ¾ of `target`, already in the first pin, plus the ¼ that is `↦□`. So `Fresh` is
unique. Close's closed arm holds the discarded token, which excludes `own 1`. This is sound.

**(ii) `grpcTargetHostOk`.** The test is
`/shared/tmp/zeldovich-proving-3/grpc/r12/hostok/hostok_test.go`. It has d4's three targets plus 30
more: `h` over `[A-Za-z0-9._-]`, including `.`, `-` and `_`, and `p` containing CTL bytes, `\x00`,
`\x7f`, bad `%`, `%`/`%4`, `#%zz`, `?%zz`, `?b#%zz`, `#`, `?`, `//`, `:x`, `@`, `[::1]`, `\xff`,
space and `\`. It also has etcd's form with `authority(ep)` paths `127.0.0.1:2379`, `localhost:2379`,
`unix:///tmp/x.sock` and `[::1]:2379`. Each target is dialed through both `grpc.NewClient` and
`grpc.Dial`, whose default scheme is passthrough.
- **Real grpc-go v1.84.0** (`real-out.txt`) and **the model** (`model-out.txt`) give identical
  output.
- **0 premise-meeting fallbacks.** Every target that meets the premise either keeps scheme
  `etcd-endpoints` or fails. When it fails, the fallback (`dns:///…` / `passthrough:///…`) fails on
  the same byte of `p`: a CTL byte or a bad escape in the path or fragment. A bad escape after `?`
  is not validated, and the scheme is kept.
- **d4's three targets.** `ho st` and `h:port` violate the premise and fall back to `dns`.
  `0xc000/a` meets it and keeps its scheme.
- **The scheme side** is closed by `grpcSchemeOk` in `grpcResolverAt`: lower case, starting with a
  letter.
- **The global registry and default scheme** cannot be changed in a proof, because
  `resolver.Register` and `SetDefaultScheme` have no specs. (Otherwise `SetDefaultScheme("x?")` plus a
  resolver registered for scheme `""` could pick up a failing target.)
- **etcd's target**, `"%s://0x%x/%s"` with `clientTargetSeq.Add(1)` (fork `client.go:331`), meets the
  premise. This is machine-checked by `etcdTarget_hostOk` and `hexNat_hostByteOk`.

## Stage 1: the other attacks, which found no counterexample

- **Fields written once.** `target`, `parsedTarget`, `authority`, `dopts`, `resolverBuilder`, `ctx`,
  `cancel`, `csMgr` and `keepaliveParams` are written only inside `NewClient` and its callees:
  `initParsedTargetAndResolverBuilder`, the chain functions and `initAuthority`
  (`clientconn.go:130–187,344,376,706,732,840–848`). Nothing takes `&cc.dopts` after it, and the only
  `&cc.X` taken later is `&cc.picks`, which is trusted and has a no-op Lean body. Nothing writes
  `target` after the literal. The ¾ pin plus ¼ `↦□` is sound.
- **Close** (`clientconn.go:633–658`). Under `idleMu` and `mu` it sets `streams = nil` (persisted:
  `grpcConnClosedRaw`) and `resolverWrapper = nil`, updating both `γ.wrap` halves. It discards the
  token, which `grpcConn` gives. After `mu.Unlock`, `ccr.close()` returns `S` to `idleMu` (or the
  wrapper is `nil` while idle). Nothing reopens `streams`: `addStream` and `removeStream` check for
  `nil`. Its post is true. A second `Close` reads the closed arm.
- **`credsYieldRaw` against `createHeaderFields`** (`model_transport.go:297–345`).
  - With one credential, `authData` lowercases the keys, but `credsMapIs` already requires lowercase
    keys, so `authData` equals the returned map. `c = some m` gives `credsMdOf c = cm` and
    `□ (Q∘credsMdOf) c` from `perRPCCredsOk`. With a `nil` returned map, the model sends an empty
    non-nil map, so `c = none` must be the choice. This is consistent as long as the Invoke and
    NewStream posts treat `some ∅` and `none` alike.
  - With none, `pcs = []` follows from `dopts ↦□` agreement and the slice length alone, so
    `cm = none` needs no invariant and no later.
  - Forging `credsYield` needs `□ Q c` for the saved `Q`, which the forger then already has, or a
    second pin, which is impossible.
- **Forging `grpcConn` from Go.**
  - A zero literal (`&grpc.ClientConn{}`, legal outside the package) has `resolverBuilder = nil`, so
    `connBuilderOk` fails (`rb = ok ii`).
  - A struct copy `x := *cc` needs every field's points-to, including those of `mu`, `idleMu` and
    `picks`, which nobody has.
  - Unexported fields cannot be written.
  - No other constructor exists.
- **The new axiom-tok binders** (`7:S:IPropGF`, `7:Q:GrpcMd→IPropGF`, `7:Q:Option(GMap…)→IPropGF`)
  are each bound with the handles that use them, as described. I found nothing hidden. U1's slice
  is the exception: there `streamChainIs`'s `∃ p sl` is bound with nothing that names `f`.

## Caveats: the definitions are too weak for the pending proofs

None of these gives a Go counterexample. Together they mean the remaining axioms are true only of
`ClientConn`s that `NewClient` built, not of every heap satisfying the definitions. A hand-written
GooseLang heap fed to `goose_adequacy` would falsify them, which is out of the skill's scope. Each
is also an obstacle for the future proofs, groups In/St/C.
1. **The wrapper read without `idleMu`.** `getTransportConn` reads `cc.resolverWrapper` under `cc.mu`
   only, then locks `ccr.mu` (`model_clientconn.go:303–312`). `ccrOk rw` lives only in
   `connIdleInv`, the `idleMu` invariant, not in `connMuW`. Fix: add `⌜rw = null⌝ ∨ ccrOk rw conn
   addrs` to `connMuW`.
2. **A stale wrapper's `resolver` field after `Close`.** `getTransportConn` → `ccr.resolveNow()`
   reads `ccr.resolver` (`:155`) after `Close` dropped the wrapper from both invariants.
3. **Facts missing from `grpcConnCore`.** It has no contract for `ctx`/`cancel`. `Close`'s
   `defer cc.cancel()`, `cc.ctx.Done()` in `getTransportConn` and
   `context.WithTimeout(cc.ctx, …)` in `dialAddr` all need one.
4. **Dial facts missing from `grpcConnCore`.** It does not state that `copts.TransportCredentials`
   is insecure's, `CredsBundle = nil`, `Dialer = nil`, or no stats handlers or compressor.
   `dialAddr` hits `stuck()` on other credentials, and with a custom `Dialer` the peer is not a
   `*net.TCPAddr`, as `grpcWrotePeer` claims.
5. **The reader-token stock can be drained.** It sits in a persistent `inv` visible to every
   `grpcConn` holder, so a proof can take it. Only `GetMethodConfig` (`clientconn.go:605`) reads
   `cc.mu`, so this is group C's concern.

I suggest adding items 1, 3 and 4 to `grpcConnCore`/`connMuW` now, together with U1's fix.

## Not done

- The full `Main` triple and the closed theorem for U1.
- Running any Lean.
- The exitIdleMode `Address.Equal` blocker that d4 reported. I did not re-examine it.
