# Sentences that the landings make out of date

Line numbers and old texts are of the replay's last tree (`p2-su-landtrial2/2026-12-25`, `8b0154b8c8b`, all 21 steps on `lean` 41231e0787b); find the text, the lines move.
"Present from" is the step whose merge brings the old text; "true after" the step after which the new text holds. Steps are numbered as in the replay:
13 v3c, 14 lisnone, 15 http1, 17 omit, 20 httpproxy, 21 preface. Every edit is in prose or a docstring: no statement changes.
Found by searching for the branch names, `HTTP1`, the prober, the preface law and "not approved". A sentence that says it otherwise could be missing.

The new texts assume that Perennial's pin has moved first, as planned: with `PIN-EDITS.md`'s step 15 `cmux/HTTP1Linked.lean` takes no hypothesis. Without the pin, add "over `bytes.IndexByte`'s spec".

## The state of the proofs

| # | File, line | Present from | True after | Old | New |
|---|---|---|---|---|---|
| 1 | `Proof/net/http/AxiomsCore.lean:622` | 5 (`docstring-coverage.patch`) | 15 | `cmux.HTTP1.spec` has no proof and says nothing of a client that speaks HTTP/1 | `cmux.HTTP1.spec` (proved: `cmux/HTTP1Linked.lean`) says nothing of a client that speaks HTTP/1 |
| 2 | `Proof/net/http/ServeNoConnProposal.lean:57` | 14 | 21 | Neither is proved today: that premise needs a law of the opaque `grpcCliPI`, and `cmux.HTTP1.spec` has no proof. | That premise follows from the axiom `grpcCliPI_first`, and `cmux.HTTP1.spec` is proved (`cmux/HTTP1Linked.lean`). |
| 3 | `notes/STATUS.md:19` (preface's entry) | 21 | 21 | It gives `Match(HTTP1())` on a gRPC port no connection, but `cmux.HTTP1.spec` is still unproved. | With `cmux.HTTP1.spec` (proved, `p2-su-http1`) it gives `Match(HTTP1())` on a gRPC port no connection. |
| 4 | `notes/real-startup-plan.md:142` (T2c) | on `lean` | 21 | Only the converse law (the preface may be sent) exists today | The law is the axiom `grpcCliPI_first`; `grpcCliPI_preface` is the converse (the preface may be sent) |
| 5 | `notes/real-startup-plan.md:432` (B9) | 17 | 17 | `cmux.HTTP1`'s spec has no proof and covers clients that send the HTTP/2 preface only | `cmux.HTTP1`'s spec covers clients that send the HTTP/2 preface only |
| 6 | `notes/real-startup-plan.md:436` (B12) | 17 | 21 | the client's HTTP/2 preface (section 4, T2c), `GOMAXPROCS` and `NumCPU` (T8) | `GOMAXPROCS` and `NumCPU` (T8) |
| 7 | `notes/real-startup-plan.md:463` | 10 | 21 | **Missing law**: a gRPC client's first bytes are the HTTP/2 preface, `∀ cn W, …`. With it | **The law**: a gRPC client's first bytes are the HTTP/2 preface, `∀ cn W, …`. It is the axiom `grpcCliPI_first`. With it |
| 8 | `notes/real-startup-plan.md:464` | 15 | 15, once its configuration is approved | is proved (2026-12-25, `p2-su-http1`), over `bytes.IndexByte`'s and pending a configuration approval. | is proved (2026-12-25, `p2-su-http1`). |
| 9 | `notes/real-startup-plan.md:552-553` | 13 | 13 (step 4 is in) | `http.Server` is an opaque type here, because `Code/net/http.toml` does not import `log` (its field `ErrorLog`). Branch `p2-su-serve-fix` has the line, not approved. | `http.Server` is translated since `Code/net/http.toml` imports `log` (its field `ErrorLog`). What is missing is the proof of these two. |
| 10 | `notes/decisions.md:46069` | on `lean` | 4 | The two `Serve` axioms are not restated yet. | The two `Serve` axioms are restated (`notes/axiom-review/serve-repair/request.md`). |
| 11 | `notes/decisions.md:44918` | on `lean` | now | `p2-su-envis`, proposed: `Fs.EnvIs` | `p2-su-envis`: `Fs.EnvIs` |
| 12 | `notes/specs-only/ledger.md:67992` | 10 | 10 (step 4 is in) | the bullet "**Other branches**: `p2-su-serve-fix/2026-12-24` (frozen) still has the old text. …" | delete it: the merged spec has `levelTok 1` |
| 13 | `etc/omitted-inits.txt:334` | 17 | 21 | not by grpc, since every client is made with `WithNoProxy` | not by grpc, since every client dials with no proxy (`grpcDialDirect`: `WithNoProxy`, a loopback target, or no proxy in the environment) |

Not needed any more: `InvGrpcDialOk.lean`'s point 5 and "It needs two repairs", and the row of `notes/audit.md`. Preface's commit `44af970132b` rewrote them.

## "Not approved" marks

Replace the mark by "approved, #102, DATE, comment ID", which whoever lands the step fills in from the approval itself. The coordinating agent of the p2-su branches says that E approved all three (`APPROVALS.md`; preface: #102 8069835182); I have
not seen the comments.

| Approval | File, line | Old | New | Step |
|---|---|---|---|---|
| p2-su-lisnone | `Proof/net/http/ServeNoConnProposal.lean:2` | **PROPOSAL, NOT APPROVED: `(*http.Server).Serve` over a listener … | **`(*http.Server).Serve` over a listener … (approved, …) | 14 |
| p2-su-lisnone | the same file, `:43` | **PROPOSAL, NOT APPROVED. `(*http.Server).Serve(l)`** | **`(*http.Server).Serve(l)`** | 14 |
| p2-su-httpproxy | `Proof/go_etcd_io/etcd/server/v3/etcdserver/api/rafthttp/ImplOk.lean:75` | (PROPOSAL, not approved, 2026-12-25) | (2026-12-25, approved, …) | 20 |
| p2-su-httpproxy | `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/rafthttp/addPeerToProber.lean:40` | (PROPOSAL, not approved, 2026-12-25: `notes/specs-only/ledger.md`) | (2026-12-25, approved, …: `notes/specs-only/ledger.md`) | 20 |
| p2-su-httpproxy | `notes/specs-only/ledger.md:1275` | **Decision.** Not approved: a trusted statement changes (it asks for more). | **Decision.** Approved (…): a trusted statement changes (it asks for more). | 20 |
| p2-su-preface | `Proof/google_golang_org/grpc/InvGrpcDialOk.lean:49` | (trust boundary, PROPOSAL, not approved: #102, 2026-12-25; design (c)) | (trust boundary, approved: …; design (c)) | 21 |
| p2-su-preface | `notes/audit.md:832` | **proposed, not approved** | approved, … | 21 |
| p2-su-preface | `notes/specs-only/ledger.md:43` (`CheckClient`), its STATUS.md entry, and any other entry of the branch | Proposed, not approved | Approved (…) | 21 |

`ServeNoConnProposal.lean` also says "No module imports this file, no result rests on it, and it is in no baseline". It stays true until something imports it; the file's name says "Proposal" too.

## p2-su-timeoutconn (approved by E, #102 8071466108; the first two are in the branch at cd9c332f86a; the third at step 5b, `5b-peer-port.py`)

- Proof/net/ListenerOk.lean:68. Now: "A type that sets a new read deadline of its own before each `Read` does not meet this: etcd's `timeoutConn` with a read timeout."
  New: "A type that sets a new read deadline of its own before each `Read` does not meet this unless it keeps the error of a failed `Read`, as
  etcd's `timeoutConn` does since the fork's 886590a69."
- Proof/net/http/AxiomsCore.lean:617. Now: "etcd's `timeoutConn` with a read timeout does not meet that."
  New: "etcd's `timeoutConn` with a read timeout meets that since the fork's 886590a69, which keeps the error (`issues/etcd-peer-read-timeout-truncated-header.md`)."
  The same sentence in notes/axiom-review/serve-repair/request.md:362 quotes the axiom; change both together.
- The peer-port paragraph of docstring-coverage.patch: see below.
  Now: "**Not covered: etcd's peer port, as `embed` builds it** ... until `timeoutConn` is changed in the fork (...)."
  New: "**etcd's peer port, as `embed` builds it** (`embed/etcd.go:598-604`: cmux over transport's timeout listener with a 5 s read timeout): the timeout
  listener meets the contract since the fork's 886590a69 (`transport.NewListenerWithOpts.spec`); `servePeers` itself is not proved."
