# etcd_safe: axioms tried and parked (2026-12-03)

These are axioms of `etc/tcb-collections/etcd-dist.txt` that a worker tried to retire and parked, with why, so
the next attempt starts from here. (`rand.Int31.wp_proof` was retired in the same round: its proof is now
Perennial's `math.rand.wp_Int31`.)

## `context.WithValue.wp_proof` (etcd's spec, `Spec/context/WithValue.lean`)
Parked with coordinator-E's agreement (#50 7389184251).
- **What retiring it needs:** Perennial's `isContext_valueCtx_of` gives `isContext` of a `valueCtx` only given
  `innerCancelCtx parent s` (the parent's innermost `*cancelCtx` carries its Done names). `context.value` switches
  on the parent's dynamic type, which `isContext` doesn't describe.
- **What isn't the problem:** `isContext` never holds of a `Background`/`TODO` chain, since `#HDone` needs a
  non-nil channel. So `applierV3backend.Authenticate` and `EnsureTrace`'s `TODO()` path never use the transfer law.
- **The blocking callers** hold only `isContext`:
  - `EtcdServer.Put`/`Txn`, over gRPC's run context through `Tracer.Start` (`srvCall`, `grpcRunCtx`);
  - `lessor.KeepAlive`, over its caller's `ctx`.
- **Ruled out:**
  - the premise `innerCancelCtx parent` in the spec's precondition, since the Background callers can't supply it;
  - weakening Perennial's lemma to `innerCancelCtx ∨ noInner`, since `#HParentCC` forbids the `(nil, false)` that
    a `noInner` parent with a non-nil Done gives, and nothing derives a contradiction from it.
- **The two routes left:**
  - **(a)** Perennial's `isContextDef` gains an `innerCancelCtx c s` clause. It's true of every context Perennial
    builds. Then `isContext_valueCtx_of` needs no premise and etcd's spec is unchanged. Cost: about 10 Perennial
    files and about 30 etcd-grove proofs unfold `isContextDef`, and the custom gRPC contexts (`cancellableContext`,
    `SrvCtxWeak`, `WrapperMd`) must each prove it. Not ours to decide: it's zeldovich-proving-3's design (#81).
  - **(b)** `innerCancelCtx parent cd` becomes an antecedent of etcd's `isContext` transfer law. Then
    `Tracer.Start`'s post, `Put`/`Txn`/`KeepAlive`'s pre and `grpcRunCtx`/`srvCall` must carry it: about five
    statements.
- **The decision:** neither is worth one axiom today. `WithValue` comes back for free if #81 takes (a) for its own
  reasons.

## `os.Getpagesize.wp_proof`
In go1.27.3, `syscall.Getpagesize` has no Go body: `syscall/syscall.go` declares it "provided by the runtime",
which returns the kernel's `physPageSize`. The `return 4096` in `syscall_linux_amd64.go` is older Go's.
Retiring it would mean a trusted model returning 4096, which moves the trust rather than removing it.
`Spec/os/Getpagesize.lean`'s header now says so.

## `httputil.GracefulClose.wp_proof`
- **`io.Copy(io.Discard, body)` is covered:** `Proof/io/Copy.lean`'s `io.Copy_Discard.spec`.
- **The HTTP boundary (`Proof/net/http/Boundary.lean`) lacks three things:**
  - a per-call `Read` law for a `respReadAny` body, plus an "any reader" variant of `Copy_Discard`, because
    `ReadAll_any_spec`'s reads don't fit `io.streamReader`;
  - the body not being an `io.WriterTo`;
  - `respCloser rd` for `Close`.
- **The cost:** two new boundary laws (axioms) and `respCloser rd` added to the spec's pre (callers
  `streamReader.dial`, `snapshotSender.post`). Not done: it would add axioms to remove one. Revisit with #24's
  HTTP work.
