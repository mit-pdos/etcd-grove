<!-- Fresh axiom review (helper r11, 2026-12-03) of grpc-d2: (A+), NewClient post via connCredsOk/connTokOk/attemptTokOk, the no-credential arm kept plain. -->
# r11 review: grpc-d2 (A+) — connCredsOk / connTokOk / attemptTokOk at grpcConnN

Commit reviewed: b37155cd70 (diff from 0a293ab82b), read-only worktree. Method: the `axiom` skill's
step 1-3 (read the claim, read the model at the pin, try each attack). No Lean or Go run (none needed:
no candidate gap survived reading).

## Verdict: SOUND (with two pre-existing caveats, not introduced by this change)

## (1) Is the new post a weakening?

Yes. The trusted text that changed is only the definition `connCredsOk` (InvGrpc.lean:897-901). No file
under Spec/, SpecPlan/, etc/ (tcb-baseline), TrustedCode/, Code/, GeneratedProof/, GooseLang/ changed
(`git diff --stat` empty for those paths); no `axiom`/`sorry`/`opaque` added (grep of `^+` lines).

- `connCredsOk` occurs in a trusted statement only in `grpc.NewClient.spec`'s post (Spec/.../NewClient.lean:62,
  positive position). Dial/DialContext (proved, not axioms) use only the `[]` arm, which is unchanged.
- One-credential arm: old `□ ∀cm, credsYield conn cm -∗ □ Q cm` entails new
  `□ ∀cm, credsYield conn cm ={↑grpcConnN}=∗ ▷ □ Q cm` (intro the update, `▷`-intro). So the axiom's post
  is weaker; the axiom is weaker; nothing derivable now was not derivable before.
- Producers of `credsYield`: only `grpcAttemptMd` (InvGrpc.lean:609), handed to the caller in Invoke's
  attempt obligation (`grpcInvokerOk`, :814) and NewStream's (`grpcStreamerOk`, InvGrpcStreamer.lean:184).
  Those axioms' texts are unchanged; `credsYield` stays opaque (`credsYieldRaw`). A producer gets nothing
  for free: the update is something the consumer *receives* from NewClient's (weakened) post, never
  something an axiom demands or grants beyond the old wand.
- Can a consumer misuse the update? It is a closed fupd `E → E` at `↑grpcConnN` supplied by the axiom;
  using it only requires the mask to contain `↑grpcConnN`. It gives no `inv` token, so nothing can open an
  invariant it does not hold. `grpcConnN` (= nroot.@"grpcConn") is named nowhere else in the repository
  (grep: only its definition); no axiom or invariant allocates at it; `grpcConn` (axiom) does not mention
  it. No combination with another axiom's invariant is possible.
- `connTokOk`/`attemptTokOk` (client/v3/InvClientAuth.lean) are defs-tier vocabulary, occurring only in
  proved specs (Client__dial, dialWithBalancer posts; authlease foreign/grantPut/noAuth premises). Not in
  any axiom, nor in a TopLevelRobustness statement; all uses are Lean-checked.
- `attemptTokOk_elim` is a theorem (strips `▷` with Timeless P inside an update — standard
  `fupd_mask_mono` + timeless elimination). Mask lemmas `grpcConnN_cellM`, `grpcConnN_akMask`,
  `grpcConnN_setupM` are theorems via `ndot_ne_disjoint` (no axioms).

## (2) Is the `[]` arm (`credsYield conn cm -∗ ⌜cm = none⌝`) true of the model?

Yes, under the axioms' existing restrictions. In the model (models/grpc/model_transport.go:297-370,
`createHeaderFields`) metadata comes from `cc.dopts.copts.PerRPCCredentials` (getTrAuthData) and from
`callHdr.Creds` (getCallAuthData), the latter set only by `PerRPCCredsCallOption` (rpc_util.go:483-499,
stream.go:391). The attack "pass `grpc.PerRPCCredentials(c)` as a CallOption" is blocked:
- Invoke: `grpcInvokerOk` requires `∀ v ∈ vs, grpcOptOk ps v` (InvGrpc.lean:816); `grpcOptOk` allows only
  `grpcScalarOptTys` (StaticMethod/FailFast/MaxSend/MaxRecv) or a `grpc.Peer` option (:311-320).
  Interceptors must call the invoker under that same precondition.
- NewStream: `grpcStreamerOk streamCallOptsOk` — `callOptOk` (scalar types or etcd's `retryOption`,
  which embeds EmptyCallOption) (InvKVConn.lean:1706, 1794).
- Default call options: `grpcConn conn … [] Ok` in NewClient's post; `GrpcDialOpt` has no
  WithDefaultCallOptions constructor and `dialOptsAt` maps every option to a constructor.
- Credentials bundle: no `GrpcDialOpt` constructor for WithCredentialsBundle; transport creds insecure
  (`dialCredsInsecure`).
- Global dial options: appended only through grpc/internal hooks, which Go's `internal` rule keeps out
  of etcd/driver code.
So with `credsOfDial ds = []` no attempt carries credential metadata; a concrete counterexample program
would need an option type the axioms reject.

## (3) Consumer changes

LeaseAttempts' five lemmas now pass `|={⊤}=> akTokSeen …` into the reply continuation `Φ` of the server
reply obligation; `noAuth`/`foreign` eliminate it afterwards in their own WP (`fupd_wp`, mask ⊤ ⊇
grpcConnN), and run.lean / SetupInv / WorkAuth at masks with a proved inclusion lemma. `Φ` is
universally quantified in the server specs (no Timeless/Persistent side condition), so instantiating it
with an update-guarded proposition uses no axiom in a new way. These are all proofs; the Lean kernel
checks them against the unchanged axioms.

## Caveats (pre-existing, outside this change)
- C1: the model's `createHeaderFields` reads only `dopts.copts.PerRPCCredentials`, not a CredsBundle's
  `PerRPCCredentials()` (real grpc's newHTTP2Client appends it). Unreachable under `dialOptsAt`'s
  constructor list; would matter if a bundle option is ever added to `GrpcDialOpt`.
- C2: the `[]` arm's truth also rests on `grpcOptOk`/`callOptOk` never admitting `PerRPCCredsCallOption`
  and on `grpcConn`'s default call options staying `[]`. Widening either later must revisit
  `grpcAttemptMd`/`connCredsOk []` (call creds would add keys to `md` from neither `cm` nor `om`).
- The docstring's argument (provable by agreement of read-only `↦□` of the creds slice) is plausible but
  only checked when `credsYieldRaw`/`grpcConn` get definitions (Not done).
