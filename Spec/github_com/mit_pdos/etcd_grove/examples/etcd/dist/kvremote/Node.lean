/- Lean-first (no Rocq counterpart).

`Node(c, addr, eps)` (`examples/etcd/dist/kvremote`): client machine `c`'s program, at `addr`: a
clientv3 client of the endpoints `eps` (`etcdstart.NewClients`), then `remote.ServeClient` whose
operation is `txnlin.Call` through that client. It is safe (it never returns in Go once its client is
made; the post claims nothing), from `kvNodePreL c addr eps`: the level token `Call` takes, the thread
bound `NewClients` takes, and the machine's share `kvNodePre c addr eps` (at the global ghost state only,
what the machine's boot is handed): for some view `Γ` of the cluster (auth off), every endpoint a member
of `Γ` (`callerMembersAt`, the start's share: the address facts), and `addr` serving the calls of the store
`kvR G (kvSys Γ.kv) kvEop` (`remoteAddr`, at its global form `kvRG`; at the input predicate `G` the share is
made at, the cluster's KV state through `gstOf`, `NodeUpd.lean`); the pure facts `NewClients` and `Call` take (plain
endpoints, `EtcdError` an `errors.As` target, a watch environment to name the client at). The level token
and the thread bound are of the machine's local ghost state, which its boot makes.

The spec is an instance of N7-kv's schema `Node.specWith NP` (`etcd-safe-n7kv`,
`dist/kvremote/NodeWith.lean`), at `NP := kvNodePreL G` for each input predicate `G`: same binders `c addr eps epsL`, same pre
`isPkgInit kvremote ∗ eps ↦* epsL ∗ NP c addr epsL`, same post. Proved in
`Proof/.../dist/kvremote/Node.lean`.

`Node.specT` (2026-12-06, kvscw-tw21, B1): the same over an extension `T` of the store's state
(`kvNodePreT`/`kvNodePreLT`, the store's state `kvSysT Γ.kv T`), which every write's server step keeps
(the law over `srvStep`, `NodeUpd.lean`): the cache workload's change list. `kvNodePre`/`kvNodePreL` are
the instances at no extension, so `Node.spec`'s text and every `TopLevel` text are unchanged.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.NodeUpd
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KVClientDist
public import Perennial.Proof.errors.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote

open Iris Iris.BI Net
open EtcdGrove EtcdGrove.etcd_txnlin EtcdGrove.etcd_dist
open github_com.mit_pdos.etcd_grove.examples.lib.remote

section share
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Assumptions]
variable [π : NetProtoGS] [ρ : RemoteGS]

/-- **A client machine's share, over an extension `T` of the store's state** (see the file header), at
its number `c` (unused), its address `addr` and its endpoints `eps`; at the global ghost state only. -/
def kvNodePreT (G : InM → Prop) (T : KVState → IProp GF) (_c : w64) (addr : GoString)
    (eps : List GoString) : IProp GF :=
  iprop(∃ (Γ : DistView),
    ⌜Γ.auth = false ∧ plainEndpoints eps ∧
      errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty ∧
      Nonempty (client.WEnv GF)⌝ ∗
    callerMembersAt (Gg := Gg) eps Γ ∗
    remoteAddr (Gg := Gg) (kvRG (GF := GF) G (kvSysT (Gg := Gg) Γ.kv T) kvEop) addr)

/-- **A client machine's share** (see the file header): `kvNodePreT` with no extension. -/
abbrev kvNodePre (G : InM → Prop) (c : w64) (addr : GoString) (eps : List GoString) : IProp GF :=
  kvNodePreT G (fun _ => iprop(True)) c addr eps

end share

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Assumptions]
variable [π : NetProtoGS] [ρ : RemoteGS]

/-- **What a client machine needs, over an extension `T`** (see the file header): the level token, the
thread bound and its share `kvNodePreT`. -/
def kvNodePreLT (G : InM → Prop) (T : KVState → IProp GF) (c : w64) (addr : GoString)
    (eps : List GoString) : IProp GF :=
  iprop(levelTok 0 ∗ ⌜threadBound GF ≤ 2 ^ 30⌝ ∗ kvNodePreT (Gg := hG.goose_globalGS) G T c addr eps)

/-- **What a client machine needs** (see the file header): `kvNodePreLT` with no extension. -/
abbrev kvNodePreL (G : InM → Prop) (c : w64) (addr : GoString) (eps : List GoString) : IProp GF :=
  kvNodePreLT G (fun _ => iprop(True)) c addr eps

/-- **`Node` over an extension `T`** of the store's state (the cache workload's change list): the same
triple at `kvNodePreLT G T`, for an extension every write's server step keeps (`srvStep`, at a state
with room for it). `Node.spec` is its instance at no extension (the law is trivial). -/
abbrev Node.specT : Prop :=
  ∀ (G : InM → Prop) (T : KVState → IProp GF),
  (∀ (x : VIn G) (σ : KVState), T σ ∗ ⌜kvRoom σ⌝ ⊢ |==> T (srvStep x.1 σ)) →
  ∀ (c : w64) (addr : GoString) (eps : GoSlice) (epsL : List GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote ∗
      eps ↦* epsL ∗ kvNodePreLT G T c addr epsL }}
    (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Node))
      (Val #c)) (Val #addr)) (Val #eps))
  {{ RET #(); True }}

/-- See the file header. -/
abbrev Node.spec : Prop :=
  ∀ (G : InM → Prop) (c : w64) (addr : GoString) (eps : GoSlice) (epsL : List GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote ∗
      eps ↦* epsL ∗ kvNodePreL G c addr epsL }}
    (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Node))
      (Val #c)) (Val #addr)) (Val #eps))
  {{ RET #(); True }}

end spec

end github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote
end Perennial
