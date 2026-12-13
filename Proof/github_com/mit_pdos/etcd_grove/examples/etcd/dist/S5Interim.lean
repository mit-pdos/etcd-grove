/- Lean-first (no Rocq counterpart).

# Interim peer transport for etcd's distributed theorems (until phase 7 S5 across machines)

`notes/etcd-dist-plan.md`, "Interim transport"; #84 S4 (2026-12-04, `notes/net-http-multimachine-axioms.md` §1.7). A
member's peer address (its one peer URL `http://a`, served by etcd's peer handler, dialed by the other members'
rafthttp and leasehttp round trippers) is set by the deployment's start to the HTTP protocol of the cluster's raft
network, `raftProto (netRh γn)` for the cluster's one network names `γn` (S3's `http.http_set_proto`, over the net
extension's `addr_set_proto`, which spends the address's `addrUnset`). Until #84 S4 the start set it to the opaque
peer protocols `httpPeerSvc γ.cl id` (`httpAddrAt`, `http_addr_set`), deleted with them.

The start runs at the global ghost state `G` only, where no machine's `HeapGS` exists, and `raftProto`/`srvNet` are
declared under `[hG : HeapGS]` though they read only `G` and the local context (S2, `GlobalProto.lean`: equal at any
two local states of one context, by `rfl`). So the start's fact names them at every local state `L` of the context
(`peerAddrG`: `∀ L`), and a member takes its own (`peerAddrG_member`, by `rfl`). The start proves it by cases on
whether a local state exists at all (`peerAddrG_set`): if one does, `http_set_proto` at it; if none does, the fact
is vacuous. No axiom, no premise.
* `peerRegInv gr`: the cluster's stream registry (`streamRegInv`'s invariant at `gr.1`), allocated once by the start
  (`peerRegInv_alloc`), the `γn.reg` of every member's `γn`, and its lease renewal registry (at `gr.2`, the `γn.rnw`; R2 text 1);
* `memberNet gr dir γ`: a member's network names, `⟨srvNet γ, gr.1, dir, gr.1, gr.2⟩` (the slots' name unused by
  `netHttpOk`);
* `noProxyEnv`: the member's process has no HTTP proxy variable set (four `Fs.fsEnv k = ""`), which the program checks
  first (`examples/etcd/dist/server`'s `proxyEnvSet`); `noProxyEnv_http`: it is net/http's `http.noProxyEnv`;
* `bootRTOk`: the round-tripper contract of the interim `bootstrap.wp_proof_dist`.
Defined here: no axiom, no opaque (the peer handler's `peerHandlerRaw`/`peerHandlerOf` deleted by #84 S4 track B).
-/
module

public import GooseLang.Ext.Net.Proto
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvRaftLog
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.GlobalProto
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Pipe
public import Proof.net.http.Boundary

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Net

/-! ## The peer addresses' protocol -/

section addr
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS .hasLC GF]

attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **The cluster's network names at the local state `L`** (of the context `lctx`): the server's payload `srvNet γ`,
the directory `dir`, and the stream registry `gr` (also the slots' name, which `netHttpOk` does not read). -/
def clusterNetAt (L : GooseLocalGS GF) (gr : GName × GName) (dir : w64 → List GoString) (γ : SrvRaft) : NetNames GF :=
  ⟨srvNet (hG := ⟨Gg, { L with goose_go_local_context := lctx }⟩) γ, gr.1, dir, gr.1, gr.2⟩

/-- **The peer addresses' HTTP protocol, at the local state `L`**: the cluster's raft protocol `raftProto (netRh γn)`
of its network names `clusterNetAt L gr dir γ`. The same at every `L` (`peerProtoAt_indep`). -/
def peerProtoAt (L : GooseLocalGS GF) (gr : GName × GName) (dir : w64 → List GoString) (γ : SrvRaft) : http.Proto GF :=
  raftProto (hG := ⟨Gg, { L with goose_go_local_context := lctx }⟩) (netRh (clusterNetAt L gr dir γ))

/-- `peerProtoAt` reads no local state (S2, `GlobalProto.lean`). -/
theorem peerProtoAt_indep (L L' : GooseLocalGS GF) (gr : GName × GName) (dir : w64 → List GoString) (γ : SrvRaft) :
    peerProtoAt (Gg := Gg) L gr dir γ = peerProtoAt L' gr dir γ := rfl

/-- **The peer address `a` serves the cluster's raft protocol** (persistent, global): `a`'s HTTP protocol is
`raftProto (netRh γn)` of the cluster's network names (`httpProtoAtG`), at every local state of the context. -/
def peerAddrG (gr : GName × GName) (dir : w64 → List GoString) (γ : SrvRaft) (a : GoString) : IProp GF :=
  iprop(∀ L : GooseLocalGS GF, http.httpProtoAtG (Gg := Gg) a (peerProtoAt L gr dir γ))

instance peerAddrG_persistent (gr : GName × GName) (dir : w64 → List GoString) (γ : SrvRaft) (a : GoString) :
    Persistent (peerAddrG (Gg := Gg) gr dir γ a) := by
  unfold peerAddrG; infer_instance

/-- **The start law**: the deployment's start sets an unset address (`addrUnset a`, spent) to the cluster's raft
protocol (`http.http_set_proto`). By cases on whether the context has a local state: if it has one, `L₀`, the
protocol at `L₀` is the protocol at every `L` (`peerProtoAt_indep`); if it has none, `peerAddrG` is vacuous. -/
theorem peerAddrG_set [go.Semantics] [HasExt netExt] [π : NetProtoGS] (E : CoPset) (gr : GName × GName) (dir : w64 → List GoString)
    (γ : SrvRaft) (a : GoString) :
    ⊢ regCtx (Gg := Gg) -∗ addrUnset (Gg := Gg) a ={E}=∗ peerAddrG (Gg := Gg) gr dir γ a := by
  iintro #Hreg Hu
  by_cases hL : Nonempty (GooseLocalGS GF)
  · obtain ⟨L₀⟩ := hL
    imod (http.http_set_proto (Gg := Gg) E a (peerProtoAt L₀ gr dir γ)
      (raftProto_srvOk (hG := ⟨Gg, { L₀ with goose_go_local_context := lctx }⟩) _)
      (raftProto_namesOnlyOk (hG := ⟨Gg, { L₀ with goose_go_local_context := lctx }⟩) _)) $$ Hreg Hu with #Hp
    imodintro
    iunfold peerAddrG
    iintro %L
    rw [peerProtoAt_indep L L₀ gr dir γ]
    iexact Hp
  · imodintro
    iunfold peerAddrG
    iintro %L
    exact absurd ⟨L⟩ hL

/-- **The cluster's stream registry** (an invariant; `streamRegInv`'s at the registry name `gr.1`) **and its lease
renewal registry** (`leasehttp.renewRegInv`'s at `gr.2`; #90 R2 text 1). -/
def peerRegInv (gr : GName × GName) : IProp GF :=
  iprop(inv streamRegN (∃ m : GMap GName StreamKey, ghostMapAuth gr.1 1 m) ∗
    inv leasehttp.renewRegN (∃ m : GMap GName (Option Nat × Option w64), ghostMapAuth gr.2 1 m))

instance peerRegInv_persistent (gr : GName × GName) : Persistent (peerRegInv (Gg := Gg) gr) := by
  unfold peerRegInv; infer_instance

/-- **The cluster's stream and renewal registries, allocated** (empty; `netNames_alloc`'s registry parts, which need no
payload). -/
theorem peerRegInv_alloc (E : CoPset) : ⊢ |={E}=> ∃ gr : GName × GName, peerRegInv (Gg := Gg) gr := by
  imod ghost_map_alloc_empty (GF := GF) (K := GName) (V := StreamKey) with ⟨%gr, Hr⟩
  imod (inv_alloc streamRegN E iprop(∃ m : GMap GName StreamKey, ghostMapAuth gr 1 m)) $$ [Hr] with #Hi
  · iexists _; iexact Hr
  imod ghost_map_alloc_empty (GF := GF) (K := GName) (V := Option Nat × Option w64) with ⟨%gw, Hw⟩
  imod (inv_alloc leasehttp.renewRegN E iprop(∃ m : GMap GName (Option Nat × Option w64), ghostMapAuth gw 1 m)) $$ [Hw]
    with #Hiw
  · iexists _; iexact Hw
  imodintro
  iexists (gr, gw)
  iunfold peerRegInv
  isplitr
  · iexact Hi
  · iexact Hiw

end addr

section member
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- **A member's network names** (of the cluster's registry `gr`, its directory `dir` and raft names `γ`): what the
member's `NewServer` takes (`netHttpOk`'s `γn`). -/
def memberNet (gr : GName × GName) (dir : w64 → List GoString) (γ : SrvRaft) : NetNames GF := ⟨srvNet γ, gr.1, dir, gr.1, gr.2⟩

theorem memberNet_N (gr : GName × GName) (dir : w64 → List GoString) (γ : SrvRaft) (r : GName) :
    (memberNet (hG := hG) gr dir γ).N = srvNet { γ with reg := r } := rfl

theorem memberNet_dir (gr : GName × GName) (dir : w64 → List GoString) (γ : SrvRaft) :
    (memberNet (hG := hG) gr dir γ).dir = dir := rfl

theorem memberNet_reg (gr : GName × GName) (dir : w64 → List GoString) (γ : SrvRaft) :
    (memberNet (hG := hG) gr dir γ).reg = gr.1 := rfl

/-- The peer protocol at the member's own local state is its network's raft protocol. -/
theorem peerProtoAt_member (gr : GName × GName) (dir : w64 → List GoString) (γ : SrvRaft) :
    peerProtoAt (Gg := hG.goose_globalGS) hG.goose_localGS gr dir γ = raftProto (netRh (memberNet gr dir γ)) := rfl

/-- **A member reads the start's peer address fact at its own network names.** -/
theorem peerAddrG_member (gr : GName × GName) (dir : w64 → List GoString) (γ : SrvRaft) (a : GoString) :
    peerAddrG (Gg := hG.goose_globalGS) gr dir γ a ⊢
      http.httpProtoAtG (Gg := hG.goose_globalGS) a (raftProto (netRh (memberNet gr dir γ))) := by
  iintro H
  iunfold peerAddrG at H
  ispecialize H $$ %hG.goose_localGS
  rw [peerProtoAt_member]
  iexact H

end member

/-! ## No HTTP proxy -/

section env
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]

/-- The variables net/http's `ProxyFromEnvironment` reads a proxy from (`golang.org/x/net/http/httpproxy`'s
`FromEnvironment`: `HTTP_PROXY` or `http_proxy` for `http` URLs, `HTTPS_PROXY` or `https_proxy` for `https` ones;
`NO_PROXY` and `REQUEST_METHOD` only turn a proxy off). -/
def proxyEnvKeys : List GoString :=
  [go!"HTTP_PROXY", go!"http_proxy", go!"HTTPS_PROXY", go!"https_proxy"]

/-- **This process uses no HTTP proxy** (persistent): each proxy variable is unset or empty in the process's
environment (`Fs.fsEnv k = ""`, the Linux extension's, under every registration of it, `Fs.EnvAll`, #80; from the
program's own check through `os.Getenv`'s spec; env80, 2026-12-02: until then four `osEnvIs k ""`, over the opaque
`osEnvRaw`). Go evidence:
`examples/etcd/dist/server`'s `TestProxyEnvSet` (with the four empty, `httpproxy.FromEnvironment` proxies no peer
URL; with each one set, it proxies the peer URL of its scheme). -/
def noProxyEnv : IProp GF :=
  iprop(⌜Fs.EnvAll (L := hG.goose_localGS) (fun e => ∀ k ∈ proxyEnvKeys, e k = go!"")⌝)

instance noProxyEnv_persistent : Persistent (noProxyEnv (hG := hG)) := by
  unfold noProxyEnv; infer_instance

end env

/-! ## `bootstrap`'s round tripper -/

section bootrt
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [π : NetProtoGS]

/-- **What `bootstrap`'s round tripper needs of the other members' peer URLs** (persistent; the round-tripper
contract of the interim `bootstrap.wp_proof_dist`): for one network names `γn` of the cluster (the deployment's
`memberNet gr dir γ`), every other peer `pid` of the cluster `γ` (not `id`) whose directory entry is `http://a` has its
address `a` set to the raft protocol of that network (`httpProtoAtG a (raftProto (netRh γn))`, the start's
`peerAddrG`), and this process uses no HTTP proxy
(`noProxyEnv`). `bootstrap` (`bootstrap.go:72`, `rafthttp.NewRoundTripper`) makes the round tripper with which
`isMemberBootstrapped` (`cluster_util.go:41`) sends `GET <url>/members` to each other member's peer URL. (#84 S4,
2026-12-04: until then `httpAddrAt γ pid a`, the opaque `httpPeerSvc γ.cl pid`, which only etcd's peer handler served;
`notes/net-http-multimachine-axioms.md` §1.8: open point O-2, `raftProto`'s `/members` clause, track A's.)
(#89 step 2, 2026-12-05, the ledger's entry of that date; coordinator-E #85 7423295951, #89 7437599709: narrowed,
one `γn` outside the `□ ∀`; until then one `∃ γn` per peer, inside, which gave `bootstrap`'s proof no single
`HttpNet` to pass to `NewRoundTripper` and `isMemberBootstrapped.specNet`.) -/
def bootRTOk (γ : SrvRaft) (id : w64) (dir : w64 → List GoString) : IProp GF :=
  iprop(∃ γn : NetNames GF, (□ ∀ (pid : w64) (a : GoString),
      ⌜pid ∈ γ.vs ∧ pid ≠ id ∧ go!"http://" ++ a ∈ dir pid⌝ -∗
      http.httpProtoAtG (Gg := hG.goose_globalGS) a (raftProto (netRh γn))) ∗
    noProxyEnv (hG := hG))

/-- `noProxyEnv` is net/http's `http.noProxyEnv` (#84 S3 made a copy of it there). -/
theorem noProxyEnv_http : noProxyEnv (hG := hG) ⊢ http.noProxyEnv (hG := hG) := by
  unfold noProxyEnv http.noProxyEnv proxyEnvKeys http.proxyEnvKeys
  exact .rfl

instance bootRTOk_persistent (γ : SrvRaft) (id : w64) (dir : w64 → List GoString) :
    Persistent (bootRTOk (hG := hG) γ id dir) := by
  unfold bootRTOk; infer_instance

end bootrt

end etcd_dist
end EtcdGrove
end Perennial

end
