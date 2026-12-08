/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__leaseFreshRead.lean` (lease timing S5
stage B, #90, 2026-12-06; the first slice, safety): `time.Now()`, a `context.WithTimeout` child of the
server's context `s.ctx` (`srvLeadCheckOk`'s, a context), and a linearizable read on it (`isReadNotify`,
as `ensureLeadership`'s). Until `lease-fix4` (2026-12-07) the read ran at the caller's context, whose
weak case (a gRPC stream's) had no read contract: a `sorry`. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__leaseFreshRead
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__ReqTimeout
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeadCheck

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
theorem EtcdServer.leaseFreshRead.wp_proof [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (hReqT : config.ServerConfig.ReqTimeout.spec (GF := GF) (hG := hG)) :
    EtcdServer.leaseFreshRead.spec (GF := GF) (hG := hG) := by
  intro s E γr et tm
  wp_start as ⟨#Hr, #Het, #Htm, Hrrd⟩
  ihave #Hr' := Hr
  iunfold isServerReadM at Hr'
  icases Hr' with ⟨%v, #Hw⟩
  iunfold srvReadFieldsAtM at Hw
  ihave #Hw' := Hw
  icases Hw with ⟨#Hread, #HisRead, -⟩
  icases Hw' with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hlck, -⟩
  iunfold srvLeadCheckOk at Hlck
  icases Hlck with ⟨-, -, ⟨%ctx, %cd, #Hctxf, #Hctx, -⟩⟩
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
  iframe Hrrd
  iright
  iexact Herr

end proof

end EtcdGrove
end Perennial
