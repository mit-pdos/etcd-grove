<!-- Re-review (helper r13, 2026-12-03) of the grpcConn family after the U1 fix (86b7c11b1a). Experiments in /shared/tmp/zeldovich-proving-3/grpc/r13/. N1 (WithStreamInterceptor(nil)) is open, recorded for group St. -->
# r13 review: grpc-d3 @ 86b7c11b1a (stage 1 after r12's fix)

Reviewer r13 (helper of the grpc track lead, session zeldovich-proving-3). I used the axiom skill
and stayed read-only. The worktree was `/shared/etcd-grove-wt/r13-ro`, detached at 86b7c11b1a, and
removed at the end. I ran no Lean.

Inputs: `r12/review.md` and its experiments, `d5/REVIEW-INPUT.md`, `d5/defs.diff`, and the forge
re-run. I also read `InvDial.lean` and `InvGrpc.lean` (pin, credsYieldRaw, connCredsOk) at the head,
the specs of NewClient, NewStream, Invoke and Close, the generated `chainStreamClientInterceptors.impl`
(`Code/google_golang_org/grpc/chunk0.lean:2713`), Perennial's `GoFunc`/`func.nil` and context specs,
and `models/grpc/{clientconn,dialoptions,model_clientconn,stream,call}.go`.

## Verdict: SOUND WITH CAVEATS

U1 is closed. I found no counterexample in the other components. There is one new caveat (N1): the
definition is false of the heap for `WithStreamInterceptor(nil)`. Nothing can exploit it today, but it
should be fixed before group St proves NewClient or NewStream.

## (1) Is U1 closed?

Yes. The forger needs conn1's own value. `grpcConnOptsRaw conn1 d` holds
`structFieldRef ClientConn "dopts" conn1 ↦□ dopt`. Persistent points-to agree, so `dopt` is conn1's
real `dopts`, and `dopt.streamInt'` is conn1's real closure value. The pin plays no part here:
`grpcConnOptsRaw` names no ghost state, and points-to agreement alone pins `dopts`. The two cases:

- **conn1 has `none` (`streamInt = defaultStreamInterceptor`).** The forger needs
  `functions defaultStreamInterceptor [] = chainStreamClientClosure p`. Under `FuncUnfold`, the left
  side's value is `defaultStreamInterceptor.impl`. The right side's value is `RecV BAnon "ctx"
  (subst "interceptors" #p lam)`, a different term: its body calls `getChainStreamer` and loads
  `interceptors[0]`. So the equation cannot be proved. It is also not `func.nil`, since
  `chainStreamClientLam_isLam` holds by `rfl`.
- **conn1 has `some s1` (`streamInt = chainStreamClientClosure p1`).**
  - The forger needs `chainStreamClientClosure p = chainStreamClientClosure p1`. I checked in the
    generated term that `Var "interceptors"` occurs free in the `Lam "ctx" …`: once as
    `getChainStreamer`'s first argument and once in `interceptors[0]`, with no rebinding in between.
    The outer `"cc"` is shadowed by the lambda's own `Lam "cc"`. The outer `"$r0"` has no free
    occurrence before the inner `Let "$r0"`, as d5's script also found. So the substitution is
    injective in `p`, and `p = p1`.
  - Then `p1 ↦□ sl` agrees with conn1's `p1 ↦□ sl1`, so `sl = sl1`.
  - Then `sl1 ↦*□ [si, default]` agrees with `[s1, default]`, so `si = s1`.

  The forger gets back exactly conn1's options.
- **Can two connections share `p`?** No. `p` is the `GoAlloc` of the local `interceptors`, one per
  call of `chainStreamClientInterceptors`, and only NewClient calls it. Sharing would be harmless
  anyway: agreement would force the same slice, and both connections would run the same chain.
- **Is the cell really read-only?** In the model (`clientconn.go:357-376`), `interceptors` is
  assigned twice before the closure is built and never after. The closure and `getChainStreamer`
  only read it. When `chainStreamInts` is empty (no descriptor sets it, `dialOptsKeep`), the backing
  array `[si, default]` is a fresh array of capacity 2 that nothing else aliases. So `p ↦□` and
  `sl ↦*□` hold after NewClient.
- **Can a program build a ClientConn-like heap with a closure equal to `chainStreamClientClosure p`
  for a `p` it controls?** No such heap can be passed off as conn1. The fact is about conn1's `dopts`
  cell, which already holds conn1's value.
  - A program's own `&grpc.ClientConn{}` cannot store into the unexported `dopts`. Its zero
    `streamInt` (`func.nil`) satisfies neither arm. It also fails `grpcConn` (`connBuilderOk` needs a
    non-nil `rb`).
  - A struct copy `*cc` needs points-to for every field (r12), and would only yield true facts about
    the copy.
- **d5's forge re-run** fails at exactly the obligation `o1.streamInt' = chainStreamClientClosure p`,
  which matches the argument above.

## (2) The same pattern elsewhere

I looked for components that name cells or ghost names not tied to `conn`. Each one is tied as
follows:

- **Unary chain.** It is the value `dopt.unaryInt'` of the pinned `dopts`, so it is tied. One
  ambiguity remains: `unaryIntOf [] = unaryIntOf [nil] = nil`. A client can therefore restate a
  connection that has no interceptor with `ics = [nil]`, or `unaryIcs = [nil]`. That only makes
  Invoke ask for `interceptorCall nil …`. `#func.nil = RecV BAnon BAnon (Val Poison)`, so the next
  application of `Poison` is stuck and the WP cannot be proved. This errs on the safe side and is not
  exploitable.
- **Credentials slice.** `d.copts'.PerRPCCredentials' ↦*□` sits under the pinned `dopts`, so the
  elements agree.
  - `credsYieldRaw`'s one-credential arm uses `∃ γ, grpcConnPin conn γ ∗ savedPredOwn γ.creds`. The
    pin namespace depends on `(γ.fresh, γ.creds)`. Any other pair has a disjoint namespace, and
    opening both pins gives ¾+¾ of `target`. A new pin cannot be allocated without the ¾ that sits in
    conn1's pin (taking it would leave that invariant unclosable).
  - A γ' that differs only in `wrap` gives literally the same pin proposition. `credsYieldRaw` and
    `connCredsOk` do not mention `wrap`, and `grpcConnCore conn γ'` is out of reach: it needs a second
    `cc.mu` invariant or a second `isMutex idleMu` holding the physical fields.
- **Resolver wrapper `rw`.** In `connMuW` and `connIdleInv`, `rw` is the value of conn's own
  `resolverWrapper` field. That field is owned inside the invariant, and it is bound to the ghost half
  by the same `∃ rw`. `ccrOk rw conn addrs` also states `rw.cc ↦□ conn`. So the wrapper of another
  connection cannot be substituted, and neither can a program-made one.
- **ctx and cancel.** Both are values of conn's `↦□` fields. `connCtxOk` makes only behavioural
  claims about those values: `isContext c` is the WP specs of `c`'s own methods, and `cancelSpec` is
  the WP of calling `cancel`. Another connection's context cannot be substituted, because `ctx` is
  the pinned value. Choosing a different `γc` would require proving these WPs of the real `c` and
  `cancel`, which yields only true facts.
- **`addrs` and `Ok`.**
  - Changing `addrs` would need new `isMutex`/`inv` facts over the physical fields, which is
    impossible.
  - `Ok` can be weakened only contravariantly (`perRPCCredsOk` takes `⌜Ok R⌝`), which is sound.
- **Call options** (`d.callOptions' ↦*□ dopts`) are pinned through `dopts`.
- **Reader tokens.** A client may allocate an extra `inv (grpcConnRdN γ)` with `n = 0`. That is
  harmless. Draining the real invariant is caveat 5.

## (3) Are the new caveat fixes true and sufficient?

**The connection's mutex (`connMuW`).** The new conjunct is `rw = null ∨ ccrOk rw conn addrs`.

- It is true. Every write of `cc.resolverWrapper` happens under `cc.mu`:
  - `exitIdleMode` writes `newCCResolverWrapper(cc)`, whose `cc` field is `cc` and whose mutex is
    new (`model_clientconn.go:166-170`);
  - `enterIdleMode` and `Close` write `nil`.

  `ccrOk` is persistent, so it survives the wrapper's close.
- It suffices for `getTransportConn` (`:303-312`), which reads `rw` under `cc.mu` alone and then
  locks `ccr.mu`. The `exitIdleMode` axiom's post now has to re-establish this. That holds of the
  model.

**The context (`connCtxOk`).**

- It is true. NewClient runs `cc.ctx, cc.cancel = context.WithCancel(context.Background())` (`:130`),
  and nothing writes these fields again. `wp_WithCancel_Background` with `PDone' := True` gives
  exactly `cancelSpec cancel γ' True ∗ isContext ctx' {∅, none, γ', True}`.
- It suffices for every use:
  - `Close`'s `defer cc.cancel()` uses `cancelSpec`;
  - `cc.ctx.Done()` in `getTransportConn`, and `newAttemptLocked`'s `cs.cc.ctx.Err()`
    (`stream.go:454`), use `HDone`/`HErr`;
  - `context.WithTimeout(cc.ctx, …)` in `dialAddr` uses Perennial's `context.WithTimeout.spec`, which
    takes any `isContext parent desc`, not only Background.

**The dial facts (`connDialFactsOk`).**

- It is true of every connection NewClient returns:
  - `dialCredsInsecure`, together with `validateTransportCredentials` (`:302-305`, which fails when
    both the credentials and the bundle are nil), gives `insecureCredsIs`. `WithInsecure` sets
    `insecure.NewCredentials()`, which is `insecureTC{}`.
  - `CredsBundle`, `Dialer`, `StatsHandlers`, `compressorV0` and `dc` keep `defaultDialOptions`'
    zero values (`dialoptions.go:727-741`), because every descriptor is `dialOptsKeep`.
  - The global and per-target dial options are empty, as before. They can be set only through
    `grpc/internal`.
- It suffices for:
  - `dialAddr`'s branches on `Dialer` (`:395`), on credentials other than insecure (`:409-414`,
    which is stuck), and for `grpcWrotePeer`'s `*net.TCPAddr`;
  - `newClientStream`'s compressor branch (`stream.go:386`) and `dc` (`:462`).

**What remains for group C's proofs:** caveats 2 and 5 (part 4), and the stream chain's behaviour in
group St. Invoke, NewStream and Close have no other missing fact that I could find.

## (4) Caveats 2 and 5 do not make any current axiom false

- **Caveat 2** is about `resolveNow` and a retired wrapper's `resolver` field. The Go code is safe:
  - `resolveNow` (`model_clientconn.go:144-153`) reads `ccr.resolver` under `cc.idleMu`.
  - `ccr.close()` (`:219-231`) sets it to `nil` under the same `idleMu`, and `exitIdleMode` writes it
    under the same lock.
  - `resolveNow` calls `ResolveNow` only if `r != nil && !closed`.

  So there is no race and no nil call. What is missing is only a resource for a future proof. No
  axiom's claim depends on it.
- **Caveat 5** is the drainable stock of reader tokens. Only `GetMethodConfig` read-locks `cc.mu`.
  `mu` is unexported, so no Go client can lock it, and no current axiom's spec takes a reader token.
  This is a bounds and proof concern for group C, not a soundness one.

## N1 (new caveat, not exploitable): `WithStreamInterceptor(nil)`

Running `go test` on `/shared/tmp/zeldovich-proving-3/grpc/r13/nilic/nilic_test.go` (real grpc-go
v1.84.0, go1.27.3) shows the following:

- The setup is `NewClient(…, WithStreamInterceptor(nil), WithUnaryInterceptor(nil))`.
- `NewStream` and `Invoke` both return a dial error and do not panic. Output: `nilic/real-out.txt`.
- The model does the same. `cc.dopts.streamInt != nil` is false, so `interceptors = [default]` and
  `streamInt = defaultStreamInterceptor` (`clientconn.go:360-369`).

The definitions disagree with that:

- `streamOf (.streamInterceptor nil) = some nil`, so `streamIcOf ds = some nil`.
- NewClient's post `grpcConnOpts conn (connOptsOf ds)` therefore claims
  `dopts.streamInt = chainStreamClientClosure p ∗ p ↦□ sl ∗ sl ↦*□ [nil, default]`.
- This is false of the heap. The same was true at b7d64ba4cd, where it claimed the nonexistent cells,
  so r12 missed it.

It is not exploitable today, for two reasons:

- The only consumer is NewStream. With `some nil`, NewStream requires
  `WP (streamIcCall func.nil …)`, which is stuck after the first application, as described for the
  unary chain in (2).
- No lemma reads `streamInt` from `grpcConnCore`, and a client cannot learn `p`.

It still matters:

- A future proof of NewClient (group St) cannot establish this post.
- Any future lemma that reads the definition, such as determinacy of `grpcConnOpts`, would sit on a
  false fact.

**Proposed fix (not applied):** make `streamIcOf` give `none` when the last stream descriptor's `ic`
is `func.nil`. In Go, a later `WithStreamInterceptor(nil)` also resets an earlier one, so the last
descriptor decides. Alternatively, give WithStreamInterceptor's spec the premise `f ≠ func.nil`. The
unary side, `unaryIcsOf [nil]`, is consistent with the heap and needs nothing.

## Not done

- No Lean was run. The injectivity of `chainStreamClientClosure` and the inequality with
  `defaultStreamInterceptor` are argued from the terms, not machine-checked. A lemma
  `chainStreamClientClosure_inj` (by `simp [chainStreamClientClosure, chainStreamClientLam, subst]`
  over the matched term) would make it so, if wanted.
- There is no closed theorem for anything, since no counterexample was found.
