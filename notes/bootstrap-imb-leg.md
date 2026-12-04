# `bootstrap`'s network leg: `isMemberBootstrapped` (#85, 2026-12-04)

The assessment for turning `isMemberBootstrapped.spec` (`Spec/go_etcd_io/etcd/server/v3/etcdserver/
isMemberBootstrapped.lean`, a pending hypothesis `h_etcdserver_isMemberBootstrapped` of the server
`Link.lean`) into a proved theorem that `bootstrap.wp_proof_dist` can rest on. Go: etcd pin `d60ae0595`,
`server/etcdserver/cluster_util.go:41-140`; net/http: go1.27.3.

**Conclusion.** Not provable without new trusted text. Four independent trust items are needed (T1-T4
below, drafted here for the lead to take to Upamanyu); everything else on the leg is either proved already
or provable without trusted text (P1-P4). `getRemotePeerURLs` is translated and proved on this branch (P1).

## 1. The chain

```
isMemberBootstrapped(lg, cl, name, rt, tmo)                      names-only -> translate (P4)
  getRemotePeerURLs(cl, name)                                    PROVED on this branch (P1)
    cl.Members()                (owned cluster)                  proved: Members.specOwned; values: P1's specOwnedVals
    sort.Strings                                                 Perennial, proved (sort.wp_Strings)
  getClusterFromRemotePeers(lg, urls, tmo, false, rt)            names-only; translation blocked (T0)
    &http.Client{Transport, Timeout, CheckRedirect: func(...) { return http.ErrUseLastResponse }}
    cc.Get(u + "/members")                                       net/http names-only, NO spec   -> T1
    io.ReadAll(resp.Body)                                        respReader / ReadAll_resp_ok (axiom, exists)
    resp.Body.Close()                                            RespClose_ok (axiom, exists)
    json.Unmarshal(b, &membs []*membership.Member)               model: stuck (no codec; escapes) -> T2, T3
    resp.Header.Get("X-Etcd-Cluster-ID")                         HeaderGetPtr (proved, Proved.lean) over hdrAt
    types.IDFromString(s)        = strconv.ParseUint(s, 16, 64)  names-only; Perennial's ParseUint proved (P3)
    membership.NewClusterFromMembers(lg, id, membs)              names-only -> translate (P2)
      NewCluster(lg)            (no option)                      proved only with one option -> P2 needs a 0-option spec
    fmt.Errorf (constant format)                                 proved (fmt.wp_Errorf)
    lg.Warn / zap.String / zap.Error  (only when logerr: false here, never run)
  cl.MemberByName(name).ID      (owned cluster)                  proved (MemberByName, owned variant used by bootstrapNewClusterNoWAL)
  rcl.Member(id)                (fresh remote cluster)           proved only over isRaftCluster: needs an owned variant (P2)
  len(m.ClientURLs)
```

## 2. What must be new

### T0 (translation, not trusted) `http.ErrUseLastResponse` is a `[[skip]]` variable

`Code/net/http.toml` skips `ErrUseLastResponse` (its initializer `errors.New(...)`), and goose refuses a
reference to a skipped variable, so `getClusterFromRemotePeers` (whose `CheckRedirect` closure returns it)
cannot be translated until it moves to `translate` (its initializer then proved by `etc/gen-init.py`, as
the error variables of other packages). No trusted text, but it changes net/http's `Init`.

### T1 (trusted) a client-side `Client.Get` spec

There is no spec of `http.Client.Get`/`Do` (net/http is names-only; only `roundTripperOk`'s `RoundTrip`).
Translating the client (`client.go`: `Client.do`, `send`, `setRequestCancel`, `cancelTimerBody`,
redirects) is the preferred route by the trust rule but does not remove the trusted text:

* `setRequestCancel` with a `Timeout` and a `*http.Transport` (`knownRoundTripperImpl`, which reads the
  Transport's internals, opaque here) replaces the request's context by `context.WithDeadline(Background(),
  d)` (go1.27.3 `client.go:358-375`), a `*timerCtx`. `roundTripperOk`'s `RoundTrip` asks `reqCtxBg` (a
  `*cancelCtx` child of `Background()`), so even a translated client needs a new (trusted) `RoundTrip`
  clause for a deadline child of `Background()` (its cause `DeadlineExceeded`, which the k8s 7f-4 review,
  `notes/roundtripper-ctx-refuted.md`, would have to re-check);
* `knownRoundTripperImpl` reads `*Transport`'s fields, whose representation is opaque;
* the response body is wrapped (`cancelTimerBody`, `client.go:302`), whose reads are not `respReader`'s
  until stated so.

So the smaller trusted text is a whole-function triple, as `leasehttp.RenewHTTP`'s. Draft (for
`Proof/net/http/Boundary.lean`, beside `NewRequest_spec`; `clientAt` a new definition over the
`http.Client` struct's fields, which a program builds as a literal):

```lean
/-- `c.Get(url)` of a client built as `&http.Client{Transport: rt, Timeout: tmo, CheckRedirect: cr}` (no
`Jar`), `rt` a round tripper of `H` whose dynamic type is `*http.Transport`, `cr` returning
`ErrUseLastResponse` (so a redirect is answered with its own response), at `url = "http://" ++ a ++ path`
(`a` a host `url.Parse` keeps, `path` starting with `/`, neither with `?`, `#`, `%` or `@`): a `GET` of
`a` and `path` with no header and no body, sent under its protocol's request knowledge (a names-only `GET`,
which every protocol admits: `Proto.namesOnlyOk`). Either an error of net/http's, or a response of status
`st` whose headers and body are the address's protocol's, its body reader at `[]` (Go's `cancelTimerBody`
wraps the transport's: its reads are still a prefix of the handler's bytes) with the right to close it. -/
def ClientGet_spec (H : HttpNet GF) : Prop :=
  ∀ (c : Loc) (rt : GoInterface) (ti : GoInterfaceOk) (tmo : w64) (cr : GoFunc) (a path : GoString),
    rt = GoInterface.ok ti → ti.ty = go.GoType.PointerType _root_.Perennial.net.http.Transport.ty →
    urlHostOk a → path.head? = some (W8 47) → urlPathPlain path →
    ⊢ {{ isPkgInit (PROP := IProp GF) pkg_id.net.http ∗ clientAt c rt tmo cr ∗ redirLastOk cr ∗
          roundTripperOk H rt ∗ httpProtoAt a (H.proto a) }}
        (App (Val (c @!! go.GoType.PointerType _root_.Perennial.net.http.Client.ty @!! go!"Get"))
          (Val #(go!"http://" ++ a ++ path)))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); clientAt c rt tmo cr ∗
          (⌜err ≠ GoInterface.nil⌝ ∗ errStrOk err ∨
           ⌜err = GoInterface.nil⌝ ∗ ∃ (γk : GName) (st : w64) (rd : GoInterface),
             let R : HReq := ⟨go!"GET", a, path, [], []⟩
             respAt resp st rd (fun hc => ∃ hs, (H.proto a).rhdr R hs ∧ srvView hs hc) ∗
             (□ ∃ w, (H.proto a).resp R γk st w) ∗ respReader H rd R γk st [] ∗ respCloser rd) }}
```

(`γk` is existential: a names-only `GET` needs no ticket from the caller; `RoundTrip` may retry it.)
Its Go evidence (`examples/premisefix/...`, to write with the review): the CheckRedirect path returns the
3xx with `err = nil`; a timeout is an error; the body wrapper's reads.

### T2 (trusted, or program change + translation) no JSON codec in the etcd member's process

`json.Unmarshal(b, &membs)` has `v : *[]*membership.Member`, an unnamed type: the encoding/json model
(`models/encoding/json/v2_decode.go:110`) dispatches it to the registered `Codec` (`getCodec()`), not to a
type's `JSONModelUnmarshal`, and **no codec is registered** in the etcd member's process (nothing under
`examples/etcd` or `examples/lib/etcdstart` calls `RegisterJSON`), so the model is stuck (`getCodec`'s
`stuck()`): unprovable. The codec exists: `examples/models/jsonetcd` (jsongen roots include
`[]*membership.Member`). Needed: the member's program calls `jsonetcd.RegisterJSON()` before `bootstrap`
(a program change, a no-op in the real build: `json_real_gen.go`), `jsonetcd` translated (a project part),
and its codec proved (`codecOkWith`, `Proof/encoding/json/Registry.lean`), with a `Codec.Unmarshal` spec at
`*[]*Member`. Not trusted text in itself (the generator is already trusted), but a change of the verified
program, so the lead's call.

### T3 (trusted: model or protocol) decoding arbitrary bodies

`getClusterFromRemotePeers` never reads the status, and the answer may be any server's bytes, so the
decode must be provable for every body. The model's decoder (`models/jsoncodec/jsoncodec.go:15-17`) is
stuck on a string with an escape sequence or a non-ASCII byte. Two ways out:

* **(T3a, recommended)** extend `jsoncodec`'s string decoder to escapes (`\" \\ \/ \b \f \n \r \t \uXXXX`,
  surrogate pairs, U+FFFD for invalid UTF-8): a model change (its claim to match Go is trusted; its code is
  verified), general, no deployment premise. Evidence: `jsoncodec_test.go`'s differential test, with
  escapes no longer `stuck`.
* (T3b) strengthen `raftProto`'s `/members` clause from `membersBodyOk w` (no `null` element) to "decodes
  within the codec's subset with no `null` element"; true of etcd's members handler only for ASCII member
  names and URLs without `<`, `>`, `&`, `"`, `\` or control bytes (the encoder escapes them), a deployment
  premise.

### T4 (trusted) the server's own answers' bodies

`raftProto`'s members clause holds only at `st ∉ http.srvStatuses`, because `Proto.srvOk` admits every
body at the server's own statuses (`Boundary.lean:174`). Since the client does not read the status, a
`400` whose body is `[null]` would be admitted, and `NewClusterFromMembers` panics on it
(`nonissues/etcd-bootstrap-members-null-panic.md`). Go's server never writes that: every body it makes
itself starts with the status's digits (go1.27.3 `server.go:2093-2119`: `"431 Request Header Fields Too
Large"`, `"%d %s: %s"`, `"400 Bad Request"`, `"%d %sUnsupported transfer encoding"` after the headers).
Draft: `Proto.srvOk P := (∀ R γk st w, st ∈ srvStatuses → srvBody st w → ⊢ P.resp R γk st w) ∧ ∀ R, P.rhdr R []`
with `srvBody st w := ∃ t, w = (decimal st) ++ t` (a Go test of each path), and `raftProto`'s members
clause without `st ∉ srvStatuses` (`raftProto_srvOk` then proved from `membersBodyOk_of_head`).
`Serve_ok`'s statement reaches `srvOk`, so this is trusted text.

## 3. Provable without trusted text

* **P1, done** `getRemotePeerURLs` (this branch): translated (`Code/.../etcdserver.toml`, with `sort`
  imported); `MembersByID.Less.specVals` and `Members.specOwnedVals` (the owned cluster's `Members()` with
  its clones' values, over `Clone.specVals`: `membership.memberOwnV`, `memVals`, `MemberVals.lean`,
  `MembersSortVals.lean`) and `getRemotePeerURLs.spec` (a sorted permutation of `remotePeerURLsOf` of an
  enumeration of the members map, `RemotePeers.lean`), proved and linked in the server `Link.lean`.
* **P2** `NewClusterFromMembers` over a list of owned, non-nil decoded members: needs `NewCluster`'s spec
  with no option (the variadic is empty: `newClusterOpts()` gives `maxLearners = 1`), then map inserts:
  post `clusterOwned c 1 ms mem id` (last member of each id wins). And an owned `RaftCluster.Member` (the
  existing `Member.specMem` is over `isRaftCluster`). Useful only with T1-T3.
* **P3** `types.IDFromString`: `strconv.ParseUint(s, 16, 64)` (Perennial's, translated with its spec
  `Spec/strconv/ParseUint.lean`): translate `IDFromString` (`client/pkg/v3/types`) and prove it for any
  string: an error or a value.
* **P4** `isMemberBootstrapped` itself: translate and prove over `getClusterFromRemotePeers`'s spec.

## 4. The restated statements (statement changes: the lead's)

`bootRTOk` (`dist/S5Interim.lean:190`) gives, per peer, `∃ γn, httpProtoAtG a (raftProto (netRh γn))`
inside `□ ∀`, so no fixed `HttpNet` can be chosen from it. Every peer's `γn` is the same (`peerAddrG` at
`memberNet gr dir γ`), so restate it with the names outside:
`bootRTOk γ id dir := ∃ γn, (□ ∀ pid a, ⌜pid ∈ γ.vs ∧ pid ≠ id ∧ "http://" ++ a ∈ dir pid⌝ -∗
httpProtoAtG a (raftProto (netRh γn))) ∗ noProxyEnv`, and `bootstrap.wp_proof` passes
`H := raftHttpNet (netRh γn)` (`rafthttp/Stream.lean`) to `NewRoundTripper` instead of `bootstrap.anyNet`.

Draft of the restated `isMemberBootstrapped.spec` (`membersOk` a new pure law on a protocol; with T4 and
T3, `raftProto` has it from `membersBodyOk`):

```lean
/-- A protocol whose answers to a `GET /members` decode as a members list `bootstrap` accepts. -/
def http.Proto.membersOk (P : http.Proto GF) : Prop :=
  ∀ R γk st w, R.meth = go!"GET" → R.path = rafthttp.membersPath →
    (P.resp R γk st w ⊢ ⌜rafthttp.membersBodyOk w⌝)

abbrev isMemberBootstrapped.spec : Prop :=
  ∀ (lg cl : Loc) (name : GoString) (H : http.HttpNet GF) (prt : GoInterface) (ti : GoInterfaceOk)
    (tmo : w64) (q : Qp) (ms : GMap w64 Loc) (mem : GMap w64 apply.MemberM),
  membership.memNamesUniq mem → (∃ k mm, mem !! k = some mm ∧ mm.name = name) →
  prt = GoInterface.ok ti → ti.ty = go.GoType.PointerType _root_.Perennial.net.http.Transport.ty →
  -- every other member's peer URL is `http://a`, `a` a plain host; at most 2^62 in all
  (∀ k mm u, mem !! k = some mm → mm.name ≠ name → u ∈ mm.peerURLs →
    ∃ a, u = go!"http://" ++ a ∧ http.urlHostOk a ∧ http.hostPlain a) →
  remotePeerURLsLen mem name ≤ 2 ^ 62 →
  (∀ a, (H.proto a).membersOk) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk lg ∗
      http.roundTripperOk H prt ∗
      (□ ∀ k mm a, ⌜mem !! k = some mm ∧ mm.name ≠ name ∧ go!"http://" ++ a ∈ mm.peerURLs⌝ -∗
        http.httpProtoAt a (H.proto a)) ∗
      encoding.json.codecRegistered jsonetcdCodec ∗      -- T2
      membership.rcMutexAddr cl ↦ (zero_val _root_.Perennial.sync.Mutex) ∗ membership.memAt cl q ms mem }}
    (App (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.isMemberBootstrapped))
      (Val #lg)) (Val #cl)) (Val #name)) (Val #prt)) (Val #tmo))
  {{ (b : Bool), RET #b; membership.rcMutexAddr cl ↦ (zero_val _root_.Perennial.sync.Mutex) ∗
      membership.memAt cl q ms mem }}
```

Then `bootstrapNewClusterNoWAL.spec` and `bootstrapCluster.spec` carry the same three network premises in
place of their bare `http.roundTripperOk H prt` (the cluster's `mem` is `NewClusterFromURLsMap`'s, whose peer
URLs are `bootGo.dir`'s entries: `bootGo.initMapOk`; the `*Transport` fact from `NewRoundTripper.spec`), and
`bootstrap.specDist`'s `bootRTOk` discharges them. `bootstrap.spec` (single process, `anyNet`) keeps its
shape only for `bootstrapOne`/`bootstrapUnserved` (no other member: `getRemotePeerURLs` is `[]`, no GET).

## 5. Findings

* No new Go bug. The known one (`[null]` body: `nonissues/etcd-bootstrap-members-null-panic.md`) is what
  T4 is about: today's `raftProto` does not exclude it at the server's own statuses.
* `isMemberBootstrapped.spec` as stated is false with two or more members (the GETs use a round tripper of an
  arbitrary `H`, with no protocol right for the peers' addresses; a `[null]` answer panics), as recorded.

## 6. P2-P4 done (h17, 2026-12-04): what is proved, what is pending

* **Translated** (`Code/.../etcdserver.toml`): `getClusterFromRemotePeers`, `isMemberBootstrapped` (gen-init: no change).
* **Proved and linked** (server `Link.lean`): `membership.RaftCluster.Member.specOwned` (P2: `c.Member(id)` of an owned
  cluster: `nil` iff no member `id`, else an owned clone with its id).
* **Proved, NOT linked** (each over the two pending specs below):
  - `getClusterFromRemotePeers.wp_proof` (`Proof/.../getClusterFromRemotePeers.lean`) of the spec drafted in §4/P4
    (`logerr = false`; an error, or an owned fresh cluster `clusterOwned rcl 0 ms mem cid`), over `ClientGet_spec` (T1),
    `RespClose_spec`, `HeaderGetPtr_spec`, `types.IDFromString.spec`, `NewClusterFromMembers.spec`, `fmt.Errorf.spec`. The
    client literal gives `clientAt` and its `CheckRedirect` closure `redirLastOk` (over `httpInit`'s `ErrUseLastResponse`).
  - `isMemberBootstrapped.wp_proofNet` of a NEW `isMemberBootstrapped.specNet` (`Spec/.../isMemberBootstrappedNet.lean`;
    `isMemberBootstrapped.spec` untouched): §4's draft without the codec premise (T2 is now the model's element dispatch,
    a callee), over any network `H` with `∀ a, (H.proto a).membersOk` for the remote peers' hosts; `raftHttpNet_membersOk`
    discharges it at `raftHttpNet (netRh γn)`. The `bootRTOk` restatement (γn outside) is still the lead's.
* **Pending callee specs** (neither proved nor assumed):
  1. (PROVED and linked by h18, with the premise `membersElemsOk`: §7) `encoding.json.UnmarshalMembers.spec` (`Spec/encoding/json/UnmarshalMembers.lean`), per the #85 lead: of ANY bytes;
     an error (`*p` some slice), or a slice each of whose elements is `nil` or an owned member, with `null ∈ ls →
     membersNullElem bs` (a nil `*Member` only from a depth-1 `null` element: needed, else `NewClusterFromMembers` may
     get a nil). Implied by the model's slice route's `sliceRet` shape (error: `slice.nil`; `[]`/`null`: an empty list)
     once the element codec's post says a nil element comes from `null`. Proof waits for Perennial `reflect-indir-ptr`.
  2. `http.ReadAll_respPfx_spec` (`RemoteCluster.lean`): `ReadAll_resp_spec` (assumed, `ReadAll_resp_ok`) plus `□ ∃ w,
     bs <+: w ∗ resp R γk st w` of the bytes read. **A gap of the trusted net/http boundary**: `ReadAll_resp_spec`'s post
     says nothing of the bytes, so no client can learn the protocol from a body it reads with `io.ReadAll`. Either its
     post is strengthened (trusted text, true of Go: `io.ReadAll` appends what each `Read` returns, and each `Read` is a
     prefix, `respRead_spec`), or `respRead_spec` is assumed with a length bound (Perennial's `io.ReadAll.spec` needs
     `r.length < 2^60`). The lead's call. With it, `membersBodyOk_prefix` (proved) carries `membersOk` to the bytes.

## 7. The `*[]*Member` decode proved (h18, 2026-12-04)

* **`encoding.json.UnmarshalMembers.spec` restated and proved, and linked** (`encoding.json.wp_UnmarshalMembers` in the
  server `Link.lean`). It has one new premise, `membersElemsOk bs`
  (`Proof/.../rafthttp/MembersElems.lean`): every non-`null` element that the model's slice loop cuts out of `bs`
  (`arrElems`) decodes into a fresh zero `Member` without jsongen's decoder getting stuck (`memNoStuck`, the total
  `JSONModelUnmarshal`'s premise). The pre also asks `isPkgInit membership`, which is persistent and which every
  caller has: the element codec's methods are in that package, and `iPkgInit` cannot derive it from `encoding/json`'s
  initialization. The post is unchanged. The proof is `Proof/encoding/json/UnmarshalMembers.lean`, over
  `Unmarshal.spec`'s slice route (`.2.2`):
  - the total contract `membership.memberJT`, with `member_elemOkT`;
  - `memberAt_of_decPostT`: a decoded `*Member` is an owned `memberAt _ 1 st.m` (a bupd: its client URLs are made
    read-only);
  - `elemRets_members`: the slots are nil (only for `null` elements) or members;
  - `memberDecs`: the deposits.
* **Pure lemmas.**
  - (L1) `membersNullElem_of_arrElems` (`.../rafthttp/MembersNull.lean`): a `null` element of `arrElems bs` gives
    `membersNullElem bs`. It goes through `jsonLex_scanL`: a whole valid value is lexer-neutral. The `hv` premise
    is not needed.
  - (L2) `encoding.json.arrElems_prefix` (`Proof/encoding/json/ScanAppend.lean`, over `JsonScan.scanL_append`: a
    scan Done before the end is Done at the same index on any extension): `bs <+: w → arrElems bs = some es →
    arrElems w = some es`. Hence `membersElemsOk_prefix`.
  - (L3) `memberAt_of_decPostT`, as above.
  - `membership.memValid_of_jsonValid` (`Proof/encoding/json/MemberValid.lean`, with `jsonValid_of_memValid`
    moved there from the proof module `UnmarshalMemberPtrPtr`).
* **Threaded.** `http.Proto.membersOk` asks `membersBodyOk w ∧ membersElemsOk w`. `getClusterFromRemotePeers.wp_proof`
  passes `membersElemsOk_prefix` to its `UnmarshalMembers.spec` callee. `isMemberBootstrapped.wp_proofNet` is
  unchanged. Neither is linked: `ReadAll_respPfx_spec` is still a hypothesis.
* **P1** (coordinator-E, #85 7421090032): `raftProto`'s `/members` clause gains `membersElemsOk w`, in its own
  commit, with a ledger entry and the review `notes/axiom-review/raftproto-members-elemsok.md` (survives). The
  discharges: `membersElemsOk_srvAnswers`, `_notFound`, `_redir`. `raftProto_membersOk` and
  `raftHttpNet_membersOk` lose the hypothesis `hE` they carried before P1.
* Also fixed: the merge `dff92bdbda` left `leasehttp/Defs.lean`'s `raftProto_leaseProtoOk` `show`ing the pre-T4
  clause, so the build failed.
* **Linked** (h18, 2026-12-04, after merging D1 `origin/i85-readall/2026-12-04`): `http.ReadAll_resp_spec`'s post now
  carries the prefix fact, so the pending `http.ReadAll_respPfx_spec` is gone (RemoteCluster.lean), and
  `getClusterFromRemotePeers.wp_proof` takes `http.ReadAll_resp_spec`. The server Link has `wp_getClusterFromRemotePeers`
  (over `http.ClientGet_ok` (T1), `ReadAll_resp_ok` (D1), `RespClose_ok`, `HeaderGetPtr_ok`, `wp_UnmarshalMembers`,
  ...) and `wp_isMemberBootstrappedNet`. `bootstrap` still takes `isMemberBootstrapped.spec` (pending: the `bootRTOk`
  restatement, §4).
