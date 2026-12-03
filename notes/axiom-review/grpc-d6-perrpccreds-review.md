<!-- Fresh review (helper r17, 2026-12-03) of grpc-d6 @ 7a888f937c (perRPCCredsOk over the resolved method). -->
# Review r17: perRPCCredsOk over the resolved method (grpc-d6, 3981e69fc3..7a888f937c)

Verdict: **SOUND** (one non-blocking caveat on style, below). Lean was not run: whether the producer and
`perRPCCredsOk_pcRtsOk` compile is the build's job, and it is not a soundness question.

## 1. Where perRPCCredsOk appears, and in which position

Uses in code (everything else that matches is a comment): `Spec/google_golang_org/grpc/NewClient.lean:58`,
`Spec/.../credentials/perRPCCredentialBundle__PerRPCCredentials.lean:38`, `Proof/.../InvDial.lean:349`
(new lemma), `Proof/.../InvDial.lean:916` (inside `grpcConnCore`), `Proof/go_etcd_io/etcd/client/v3/Client__dial.lean:113`,
and the producer proof at line 37. No other part (quepaxa, RaftNoAx, the drivers) mentions it.

The grpc axioms in `etc/tcb-baseline.txt` are at lines 139-144: `ClientConn.Close`, `Invoke`, `NewStream`, `NewClient`,
`Server.Serve` and `WithKeepaliveParams`.

| Statement | Kind | Position | Effect of the change |
|---|---|---|---|
| `grpc.NewClient.spec` pre: `[∗list] pc ∈ credsOfDial ds, perRPCCredsOk pc Ok Q` (NewClient.lean:58) | axiom | negative (required of the user) | The axiom assumes more, so it is weaker. Fine. |
| `grpc.NewClient.spec` post: `grpcConn` / `grpcConnFresh`, which hold `grpcConnCore` (InvDial.lean:961-988), which holds `perRPCCredsOk pc Ok Q` in its `pcs = [pc]` arm (InvDial.lean:914-917) | axiom | **positive** (promised) | It promises more, but only by passing on the premise. The `pc` stored in `copts.PerRPCCredentials` is the value the option appended (`models/grpc/dialoptions.go:457`, `append(..., creds)`, unwrapped). That value is in `credsOfDial ds`, for which the pre gives the same predicate, and the definition changed in both places at once. The promise is as justified as it was before. The allowlist entry `etc/axiom-tok-allow.txt:40` already records this "Q produced only from the consumed perRPCCredsOk" reasoning, and it still holds. |
| `grpc.ClientConn.{Invoke,NewStream,Close}` pre: `grpcConn ...` | axiom | negative | They assume more, so they are weaker. Fine. |
| `credentials.perRPCCredentialBundle.PerRPCCredentials.spec` post (spec :38) | theorem (proved), not an axiom | positive | It now has to show more. The proof does this (explicit `i`, then the method specs applied directly), so the risk is to the build, not to soundness. |
| `Client.dial`'s hypothesis (Client__dial.lean:113) | proof-internal | passes producer to consumer | Neutral. |
| `ClientConn.validateTransportCredentials.spec` pre `pcRtsOk` | theorem | negative | Unchanged. The new lemma `perRPCCredsOk_pcRtsOk` (InvDial.lean:349) feeds it, for NewClient's future proof. |

No axiom's promise grows other than NewClient's pass-through.

## 2. Old form vs new form

Semantics (Perennial `Golang/Defn/Interface.lean:146-150`, `method_interface_ok`):
`MethodResolve t m (#i)` steps to `Panic "nil interface"` when `i = nil`, and to `#(methods i.ty m i.v)` when `i = ok i`.
A `Panic` is stuck (`TrustedCode/sync/atomic.lean:38`, `wp_PanicOp`).

- **Non-nil `pc`.** The new form implies the old one: the old expression takes one deterministic pure step to the new one, and `wp_pure` adds only a `▷`. The converse does not hold in general, because you cannot remove the `▷` from a `wp` after a pure step. So the new form is at least as strong, possibly strictly stronger by one later; in content they are the same contract. The posts are unchanged (diff of InvGrpc.lean:919-929).
- **Nil `pc`.**
  - New form: `⌜nil = ok i⌝` is false, so the predicate is False.
  - Old form: the `RequireTransportSecurity` triple has no `Ok R` guard. Proving it needs a `wp` of a program that reaches `Panic`, which no closed proof can give (only something like `▷▷False`). So the old form was unprovable for nil too, and the new form just says so.
  - Go: `WithPerRPCCredentials(nil)` appends a nil interface (dialoptions.go:457). Under `dialCredsInsecure` (NewClient.lean:56), `validateTransportCredentials` calls `cd.RequireTransportSecurity()` on every entry (`models/grpc/clientconn.go:316-318`), so NewClient panics with a nil-interface method call. Both forms correctly refuse it.
- **Real callers.**
  - etcd's `client/v3`: the only producer, `perRPCCredentialBundle.PerRPCCredentials`. It returns `*perRPCCredential` `rc` as an interface, and the proof instantiates `i = ⟨perRPCCredential.ty.PointerType, #rc⟩` with `pc = ok i` by `rfl`.
  - quepaxa and the grpc driver: they produce no per-RPC credentials. `credsOfDial ds = []` and the `[∗list]` is `True`, and `dialNoErr` requires none.
  - No caller produced the old form and fails to produce the new one.
- **Consumer side.** The new form has the same shape as `hdrCredsOk` (`InvHeader.lean:299-305`, also `∃ pci, pc = ok pci`, over `methods pci.ty ...`), which `createHeaderFields`'s proof consumes. It also matches `pcRtsOk` (InvDial.lean:339-342). With the old form, no consumer could use it after `wp_auto` resolved the call. The new form is what the call sites in `model_transport.go:299-326` and `clientconn.go:317` need.

## 3. Counterexample attempts (none found)

1. **`grpc.WithPerRPCCredentials(nil)` with insecure credentials.** Go panics in `validateTransportCredentials`. The NewClient pre needs `perRPCCredsOk nil`, which is False, so no claim is made.
2. **A typed-nil pointer** (`var c *perRPCCredential; WithPerRPCCredentials(c)`). The interface is non-nil, so the new form's `pc = ok i` holds with `i.v = #null`. The method body would panic on `rc.mu`. But the triple for `methods i.ty m #null` cannot be proved without the receiver's `credTokInv`/points-to, and the only producer gets `rc` from `b.rc ↦□ rc ∗ credTokInv rc P`. The diff does not touch this; it is the same as before. (Perennial's `structFieldRef_step` FIXME on nil bases is independent of this change.)
3. **A credential whose dynamic type lacks the method, or a value/pointer receiver mismatch.** Go's type checker rules both out. `methods i.ty m i.v` is the same resolution grpc's call performs, so nothing new.
4. **Several per-RPC credentials (`2 ≤ pcs.length`).** That arm of `grpcConnCore` gives nothing, as before.
5. **A credentials bundle adding per-RPC credentials outside `copts.PerRPCCredentials`.** `dialCredsInsecure` excludes a bundle, and the change is orthogonal.
6. **Using the extra `▷` of strength.** The new form is the stronger premise, so an axiom taking it can only claim less.

## Caveat (non-blocking, faithfulness/style)

- PRINCIPLES.md:207-216 ("an interface value gets a bundle ... method triples at (ty, v)", as with `sync.isLocker`). The new form follows it.
- PRINCIPLES.md:217 ("A client does not unfold the spec's definitions"). The producer in etcd's credentials package does `unfold perRPCCredsOk` on grpc's definition, and now also supplies its witness by hand. This unfold predates the change.
- Concrete fix: add an introduction law next to the definition in InvGrpc.lean, for example `perRPCCredsOk_intro (i) (h : pc = ok i) : □(GRM triple at i) ∗ □(RTS triple at i) ⊢ perRPCCredsOk pc Ok Q`, and have the producer apply it.
- The docstring (InvGrpc.lean:909-913) says `pc` is `ok i` but not why a nil `pc` is excluded. Suggest adding a clause: "grpc calls `RequireTransportSecurity` on each at the dial (`clientconn.go:317`), which panics on a nil interface."

## Ranking by need of revision

1. `perRPCCredsOk` (InvGrpc.lean:919): sound and faithful. Optional: the intro law and the nil sentence in the docstring.
2. The producer proof (perRPCCredentialBundle__PerRPCCredentials.lean:37-40): fine. It would use the intro law once one exists.
3. `perRPCCredsOk_pcRtsOk` (InvDial.lean:349): fine as stated (a pure weakening). It is not used yet; NewClient's future proof is meant to use it.

No Go bug found; nothing for `issues/`.
