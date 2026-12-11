/- Lean-first (no Rocq counterpart).

`Main()` (`examples/lib/authwork/authkv.go`; the auth plan's E2b, D-AU5): one etcd member started in
process with the simple token provider (on `authkv`'s ports), a client with no user name that
sets up the auth state and enables auth (`SetUp`: root with the root role, role `r` granted
`READWRITE` on `[a, b)`, users `u` with `r` and `v` with no role), clients that authenticate as
root, `u` and `v`, then the four principals' workloads at once (`Work`: `u`, `v`, the client with
no token, the same client with a token no provider issued), root's last write `z/end`, root's
watch of every key from revision `1` read up to it and the history's check (`CheckHistory`), and
`u`'s watch of `[a, b)`.

**The triple** (the closed theorem's form, as watchkv's): from the package's `isPkgInit`, the
right to listen on the client address `127.0.0.1:23916`, the main thread's token and `Main`'s
named premises (`etcd_auth.premises`, putget's at authkv's configuration), `Main()` does not panic
and returns `Ok` (`0`: every check ran and passed), `Failed` (`1`: the server's start, `Serve`,
a client's creation, a step of the set-up or root's last put failed) or
`WatchEnded` (`2`: a watch ended before it reported what it was read for). Not panicking is the
auth result (`notes/decisions.md`, "E2b of the auth plan"): every request the auth state
(`etcd_auth.setupSt`) refuses its principal returned an error (read protection is shown by these
refusals: every read of `v`, the client with no token and the bad token's is refused), every reply
holds only keys of what was asked (`u`'s ranges, transactions and watch: range semantics, not auth
evidence, since `u` reads only inside `[a, b)`), and every write of the history up to
`z/end` is one its principal was permitted (`etcd_auth.permittedK`, the model's verdict at
`setupSt`: `granted_setupSt_iff`), but the set-up's puts (`x/<who>/d` with the value `setup`,
`SetupWrite`), which the check admits at any revision.

The premises are watchkv's for the server's start, stated before the proof, which needed no other
(2026-10-31); the member's start with auth on is `startServer`'s spec, whose proof takes D22's
`authSchemaSrv` (`Results.lean`'s `authkv_startServer`; the closed theorem `etcd_auth_safe`).

**The member's peer address** (lease 7(b) Phase B (A), 2026-12-11): the member's start bundle holds its peer
address free, beside its other addresses (`memberStartRes`'s `some peer`), though the program never listens
there: a single member can forward a lease renewal to itself (`EtcdServer.LeaseRenew` posts to the leader's peer
URL, its own), so its network's facts (`peerAddrsOk`) must cover its own peer URL, and the start reserves the
address for the cluster's raft protocol. No other address or condition is added.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.auth.Base
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.StartRes
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.auth.Defs
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.authwork.ClientAuth
public import Proof.go_etcd_io.etcd.client.v3.ErrorsNewOk

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_auth

open Iris Iris.BI go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.auth.Assumptions]

/-- See the file header. -/
abbrev Main.spec : Prop :=
  ∀ [_root_.Perennial.errors.Assumptions]
    [_root_.Perennial.fmt.Assumptions] [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions]
    (N : Nat) (id : w64) (ctxs : List (List w8)) (boot : List LogEntry),
  etcd_putget.BootFacts id ctxs boot →
  threadBound GF ≤ 2 ^ 28 →
  -- (per-type stage B3) the levels of a thread token the server's gRPC runs use
  srvLevels (GF := GF) → receiptBound GF ≤ 2 ^ 48 → receiptBound GF ≤ N + 1 →
  -- (2026-11-03, the whole-`bootOk` review, A) the write budget `bootstrap`'s own write-backs leave
  N + 7 + bootWB ≤ backend.wbInit →
  apply.backendUnderQuota → grpcRepliesFit →
  storage.diskOk → v3rpc.ServerMethodSets →
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.auth ∗
      -- (2026-11-05, hub step 7) the member's start bundle: its WAL directory fresh and the right
      -- to listen on its client address (`netAddrFree`, which program start gives once: D19d)
      etcdstart.memberStartRes (GF := GF) go!"authkv" ⟨some go!"127.0.0.1:23926", some go!"127.0.0.1:23916"⟩ ∗
      threadTok ∗ premises N id ctxs boot }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.auth.Main)) (Val #()))
  {{ (r : w64), RET #r; ⌜r = W64 0 ∨ r = W64 1 ∨ r = W64 2⌝ }}

end spec

end etcd_auth
end EtcdGrove
end Perennial
