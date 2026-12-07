/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__leaseFreshRead.lean` (lease timing S5
stage B, #90, 2026-12-06; the first slice, safety): `time.Now()`, a `context.WithTimeout` child of the
caller's context, and a linearizable read on it (`isReadNotify`, as `ensureLeadership`'s).

One `sorry`: at a weak caller's context (`leaseCtx true`, a gRPC stream's), the child
`v3rpc.wp_WithTimeout_weak` makes is a `v3rpc.ctxChildErr`, not a `context.isContext`, and the read
notifier's contract (`isReadNotify`) takes `mvcc.txnCtx` (nil `Done` or `isContext`): no weak-context
contract of `LinearizableReadNotify` exists yet. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__leaseFreshRead
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__ReqTimeout
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.WithTimeoutWeak

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

set_option maxHeartbeats 2000000 in
theorem EtcdServer.leaseFreshRead.wp_proof [HasExt clockExt]
    (hReqT : config.ServerConfig.ReqTimeout.spec (GF := GF) (hG := hG)) :
    EtcdServer.leaseFreshRead.spec (GF := GF) (hG := hG) := by
  intro s E γr et tm w ctx cd
  wp_start as ⟨#Hr, #Het, #Htm, Hctx, Hrrd⟩
  ihave #Hr' := Hr
  iunfold isServerReadM at Hr'
  icases Hr' with ⟨%v, #Hw⟩
  iunfold srvReadFieldsAtM at Hw
  icases Hw with ⟨#Hread, #HisRead, -⟩
  ihave #Ptime : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
  · iPkgInit
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  wp_auto
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  imod machineClockLb_min with #Hmclk
  wp_apply (_root_.Perennial.time.wp_Now _) $$ [$Hmclk] as %c -
  (try wp_auto)
  wp_apply hReqT (structFieldRef EtcdServer go!"Cfg" s) et tm as %tmo -
  · iframe #
  (try wp_auto)
  cases w with
  | true =>
    rw [leaseCtx_true]
    icases Hctx with ⟨#Hwk, #Hcause, Hetok⟩
    wp_apply v3rpc.wp_WithTimeout_weak ctx cd tmo $$ [Hetok]
      as %cctx %γc %cancel %dl ⟨Hetok, #Hcancel, #Hcctx, -, -⟩
    · iframe #; iframe Hetok
    (try wp_auto)
    -- `s.read.LinearizableReadNotify(cctx)` at a weak child: no contract (see the file header)
    sorry
  | false =>
    rw [leaseCtx_false]
    icases Hctx with #Hctx
    wp_apply context.wp_WithTimeout ctx cd tmo $$ [] as %cctx %γc %cancel %dl ⟨#Hcancel, #Hcctx, -⟩
    · iframe #
    (try wp_auto)
    -- `s.read.LinearizableReadNotify(cctx)`, with the read loop's slot, at the committed index `0`
    ihave #HisRead' := HisRead
    iunfold isReadNotify at HisRead'
    iunfold srvReadReader at Hrrd
    icases Hrrd with ⟨%rd, #Hrd0, Hrrd⟩
    icombine Hread Hrd0 gives %Hrdeq
    subst Hrdeq
    imod (monoNatLbOwn_0 (GF := GF) γr.committed) with #H0
    ihave #Hc0 : committedAtLeast γr (W64 0) $$ []
    · unfold committedAtLeast; ileft
      rw [show uint.nat (W64 0) = 0 from rfl]
      iexact H0
    imod saved_pred_alloc (fun (_ : List EntryModel) => iprop(True)) DFrac.discard trivial
      with ⟨%g, #Hg⟩
    ihave #Hdep : kvDep (GF := GF) γr.kv (fun (_ : List EntryModel) => iprop(True))
        (kvStM E.authOn γr.kv) $$ []
    · iunfold kvDep; iright; ipureintro; rfl
    wp_apply HisRead' $$ %cctx %_ %(W64 0) %g %(fun (_ : List EntryModel) => iprop(True)) [Hrrd]
      as %rerr ⟨Hrrd, #Herr, -, -⟩
    · iframe Hdep Hg Hc0; iframe Hrrd; iunfold mvcc.txnCtx; iright; iexact Hcctx
    ihave Hrrd : srvReadReader s γr $$ [Hrrd]
    · iunfold srvReadReader; iexists _; iframe Hread Hrrd
    (try wp_auto)
    wp_apply Hcancel
    (try wp_auto)
    (try imodintro)
    (try wp_auto)
    iapply HΦ
    iframe Hrrd Hctx
    iright
    iexact Herr

end proof

end EtcdGrove
end Perennial
