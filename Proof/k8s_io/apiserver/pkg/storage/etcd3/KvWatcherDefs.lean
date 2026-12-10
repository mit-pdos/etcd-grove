/-
Lean-first (no Rocq counterpart).

# The k8s library's etcd watcher, as a contract (K8-25; design: `notes/k8s-dist-k8-scope.md`, "Handoff K8-24")

The k8s storage library (the store's watch, `watchChan.startWatching`, and the compactor's
`runWatchLoop`) calls `cl.Watch` on its etcd client. Its proofs see the client's `Watcher` field only
through `clientWatchOk cl γk`: the field holds a `*watcher` `w` meeting `kvWatcherK w γk`, the
watch's triple over the cluster's KV state `γk` (the packages' initializations captured), and every
context's `Err()` returns client errors (`ctxErrClientAllW`, what `createWatchChan` needs).

`kvWatcherK`'s post keeps three things abstract, so that both instances meet it:
- the element's extra row `R` (in-process: the auth check `□ (⌜V.nm = 1⌝ → watchCheckOk …)`; across
  machines, `Watch_dist`'s `True`): the library's proofs never read it (they drop the row and the
  `cmpOkOf` component of each element);
- the KV names of the elements, `γ'` with `γ'.st = γk.st` (in-process the watch environment's `V.kv`,
  of which the library knows only `V.kst = γk.st`; across machines `Γ.kv = γk`);
- the channel's element `E`, which gives `watchStateElemPD` (#92 G2, 2026-12-10: the read update's firing
  only on a response that carries the state, `Watch_dist`'s element; in-process `watchStateElemP`, through
  `watchStateElemP_D`): the library reads the firing only on a progress notification or a response with
  events.

In-process instance: `clientWatchOk_of_client`, from the client's `watcher.Watch.spec` (at `n = 0`,
which discharges its auth premise).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.watcher__Watch
public import Proof.go_etcd_io.etcd.client.v3.InvWatch

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.api.v3
  go_etcd_io.etcd.server.v3.etcdserver

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A watcher of the KV `γk`** (persistent; see the file header): the triple of `w.Watch` for a
range watch from `rev`, its elements read at some KV names of `γk`'s state, with an opaque extra row. -/
def kvWatcherK (w : Loc) (γk : KVNames) : IProp GF :=
  iprop(□ ∀ (ctx : GoInterfaceOk) (ctx_desc : _root_.Perennial.context.ContextDesc (IProp GF))
      (om : GrpcMd) (key : GoString) (opts_sl : GoSlice) (opts : List (OpFull → OpFull)) (rev : w64)
      (Q : KVState → IProp GF),
    {{ EtcdGrove.context.watchCtx ctx ctx_desc ∗ metadata.outMD ctx om ∗ optsAt opts_sl opts ∗
        ⌜(opWatchModel key opts).isRangeWatchP rev = true ∧ ¬ opWatchPanics key opts ∧
          1 ≤ sint.Z rev ∧ watchSizeOk (opWatchModel key opts)⌝ ∗
        □ (AU <{ ∃∃ (σ : KVState), etcdKV γk σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
          <{ etcdKV γk σ ∗ ⌜kvRoom σ⌝, COMM □ Q σ }>) }}
      (App (App (App (Val (w @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.watcher.ty @!!
          go!"Watch")) (Val #(GoInterface.ok ctx))) (Val #key)) (Val #opts_sl))
    {{ (ch : Loc) (γw : EtcdWatchNames), RET #ch;
        ∃ (γ' : KVNames) (R : IProp GF) (E : Int → go_etcd_io.etcd.client.v3.WatchResponse → IProp GF),
        ⌜γ'.st = γk.st⌝ ∗ isSpsc γw.spsc ch E (fun _ => iprop(True)) ∗
        □ (∀ (i : Int) (v : go_etcd_io.etcd.client.v3.WatchResponse),
          E i v -∗ watchStateElemPD γ' γw (opWatchModel key opts).watchNorm Q R i v) ∗
        spscConsumer γw.spsc ([] : List go_etcd_io.etcd.client.v3.WatchResponse) ∗
        monoListIdxOwn γw.cur 0 (rev - W64 1) }})

instance kvWatcherK_persistent (w : Loc) (γk : KVNames) :
    Persistent (kvWatcherK (GF := GF) w γk) := by
  unfold kvWatcherK; infer_instance

/-- **The client's watcher handle** (persistent): the client's `Watcher` field holds a `*watcher`
`w` watching the cluster's KV `γk` (`kvWatcherK`), and every context's `Err()` returns client errors
(see the file header). -/
def clientWatchOk [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions] (cl : Loc)
    (γk : KVNames) : IProp GF :=
  iprop(∃ (w : Loc),
    structFieldRef go_etcd_io.etcd.client.v3.Client go!"Watcher" cl ↦□
      GoInterface.ok (client.watcherIfaceOf w) ∗ kvWatcherK w γk ∗ client.ctxErrClientAllW)

instance clientWatchOk_persistent [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    (cl : Loc) (γk : KVNames) : Persistent (clientWatchOk (GF := GF) cl γk) := by
  unfold clientWatchOk; infer_instance

end defs

section inproc
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- A client watcher's connection facts give `ctxErrClientAllW`. -/
theorem ctxErrClientAllW_of_client (V : client.WEnv GF) (w : Loc) :
    client.isClientWatcher V w ⊢ client.ctxErrClientAllW (GF := GF) := by
  iintro #Hw
  iunfold client.isClientWatcher at Hw
  iunfold client.isClientWatcherR at Hw
  icases Hw with ⟨⟨%cs', %vs, -, -, -, -, -, -, -, Hsf, -⟩, -⟩
  iunfold client.watchSrvFacts at Hsf
  icases Hsf with ⟨-, Hcf⟩
  iunfold client.watchConnFacts at Hcf
  icases Hcf with ⟨-, -, -, -, -, -, #Hca, -, -⟩
  iexact Hca

/-- **The in-process instance**: a client watcher of a watch environment over `γk`'s state meets
`kvWatcherK` (the client's `watcher.Watch.spec` at `n = 0`, its row the auth check). -/
theorem kvWatcherK_of_client (wp_Watch : EtcdGrove.watcher.Watch.spec (GF := GF) (hG := hG))
    (V : client.WEnv GF) (w : Loc) (γk : KVNames) (hk : V.kst = γk.st) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
      isPkgInit (PROP := IProp GF) pkg_id.context ∗ client.isClientWatcher V w ⊢
    kvWatcherK w γk := by
  iintro ⟨#P1, #P2, #P3, #Hw⟩
  unfold kvWatcherK
  iintro !> %ctx %cd %om %key %sl %opts %rev %Q
  iintro !> %Φ ⟨#Hctx, #Hom, #Hopts, %Hp, #Hau⟩ HΦ
  have wp_WatchF := wp_Watch false
  simp only [Bool.false_eq_true, ↓reduceIte] at wp_WatchF
  iapply (wp_WatchF w V γk ctx cd om key sl opts rev Q 0) $$ [] [HΦ]
  · iframe #
    isplitr
    · ipureintro; exact hk
    isplitr
    · ipureintro; exact Hp
    iintro !> %h
    exact absurd h.2 (Nat.lt_irrefl 0)
  inext
  iintro %ch %γw ⟨#Hs, Hc, Hi⟩
  iapply HΦ
  iexists V.kv, _, _
  isplitr
  · ipureintro; exact hk
  isplitr
  · iexact Hs
  isplitr
  · iintro !> %i %v H
    iapply watchStateElemP_D $$ H
  iframe

/-- **`clientWatchOk` in-process**: the client's `Watcher` field holding a client watcher of a
watch environment over `γk`'s state. -/
theorem clientWatchOk_of_client (wp_Watch : EtcdGrove.watcher.Watch.spec (GF := GF) (hG := hG))
    (cl w : Loc) (V : client.WEnv GF) (γk : KVNames) (hk : V.kst = γk.st) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
      isPkgInit (PROP := IProp GF) pkg_id.context ∗
      structFieldRef go_etcd_io.etcd.client.v3.Client go!"Watcher" cl ↦□
        GoInterface.ok (client.watcherIfaceOf w) ∗ client.isClientWatcher V w ⊢
    clientWatchOk cl γk := by
  iintro ⟨#P1, #P2, #P3, #Hwf, #Hw⟩
  ihave #Hk := kvWatcherK_of_client wp_Watch V w γk hk $$ []
  · iframe #
  ihave #Hc := ctxErrClientAllW_of_client V w $$ Hw
  unfold clientWatchOk
  iexists w
  iframe #

end inproc

end k8s
end EtcdGrove
end Perennial
