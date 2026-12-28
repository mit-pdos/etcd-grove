/-
The keep-alive loop's loan (`srvKaLoan`): the server's pools lend a goroutine what the lease server's `leaseKeepAlive`
loop runs on (moved from `Results.lean`, 2026-12-22, #102 item 6). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RunAdapt
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvLeaseKeepAlive

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1800000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api
  go_etcd_io.etcd.server.v3.etcdserver

namespace v3rpc

section loan
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- **The server's pools lend the keep-alive loop its resources** (`forkLoan`): a goroutine's thread
token splits into its levels; levels 1, 2 and 3 borrow `raftPool`'s `lgMu` reader, the inner pool's
`leadTimeMu` reader and `E.RD`, and the run pool's request's reader (`srvReqReader`), read-loop and `bemu` reader
slots (as a gRPC run's adapter, `srvStreamRunOk_of_pools`); level 0 and level 4 (`ctxErrLvl`) are its
own. The loop holds the renewals' `E.RD ∗ srvLgReader s ∗ srvReadReader s γr`
(`raftLeaseRenew_of_server`'s), the header's revision resource (`revRd E.γ true`, with level 0) and level 4, and gives them back for the
token. -/
theorem srvKaLoan (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (HL : srvLevels (GF := GF)) :
    srvRevokeBuilt s E ∗ srvRunPool s E γr ⊢
      forkLoan iprop((E.RD ∗ srvLgReader s ∗ srvReadReader s γr) ∗
        mvcc.api.revRd E.γ true ∗ levelTok v3rpc.ctxErrLvl) := by
  have HT : 5 ≤ threadBound GF := by
    have := HL; unfold srvLevels srvLevelK srvRevokeK at this; omega
  iintro ⟨#Hb, #Hrp⟩
  ihave ⟨%γ₁, %γ₂, #Hp1, #Hp2⟩ := srvRevokeBuilt_runPools s E $$ Hb
  iunfold srvRunPool at Hrp
  icases Hrp with ⟨%γ₃, #Hp3⟩
  unfold forkLoan
  iintro !> Htt Hlc
  icases (threadTok_level0 (GF := GF)).1 $$ Htt with ⟨Ht0, Htt⟩
  icases (threadTokFrom_succ (GF := GF) 1 (by omega)).1 $$ Htt with ⟨Ht1, Htt⟩
  icases (threadTokFrom_succ (GF := GF) 2 (by omega)).1 $$ Htt with ⟨Ht2, Htt⟩
  icases (threadTokFrom_succ (GF := GF) 3 (by omega)).1 $$ Htt with ⟨Ht3, Htt⟩
  icases (threadTokFrom_succ (GF := GF) 4 (by omega)).1 $$ Htt with ⟨Ht4, Htt⟩
  imod threadPool.borrowL raftPoolN 1 γ₁ (srvLgReader s) ⊤ (fun _ _ => CoPset.mem_full)
    $$ [Hp1 Ht1] with ⟨HB1, Hl1⟩
  · iframe; iframe #
  imod threadPool.borrowL srvRevokeInnerN 2 γ₂ iprop(srvLeadTimeReader s ∗ E.RD) ⊤
    (fun _ _ => CoPset.mem_full) $$ [Hp2 Ht2] with ⟨HB2, Hl2⟩
  · iframe; iframe #
  imod threadPool.borrowL srvRunN 3 γ₃
    iprop(srvReqReader s E ∗ srvReadReader s γr ∗ srvBemuReader s) ⊤
    (fun _ _ => CoPset.mem_full) $$ [Hp3 Ht3] with ⟨HB3, Hl3⟩
  · iframe; iframe #
  ihave HB : iprop(▷ (srvLgReader s ∗ (srvLeadTimeReader s ∗ E.RD) ∗
      (srvReqReader s E ∗ srvReadReader s γr ∗ srvBemuReader s))) $$ [HB1 HB2 HB3]
  · inext; iframe
  imod lc_fupd_elim_later (E := ⊤) $$ Hlc HB with ⟨Hlg, ⟨Hlt, HRD⟩, ⟨Hmv, Hrr, Hbe⟩⟩
  iunfold srvReqReader at Hmv
  icases Hmv with ⟨Hgs, Hsl⟩
  imodintro
  isplitl [HRD Ht0 Hlg Hrr Hsl Ht4]
  · iframe HRD Hlg Hrr Ht4
    iapply (mvcc.api.revRd_true_iff E.γ).2
    iframe
  iintro ⟨⟨HRD, Hlg, Hrr⟩, Hrev, Ht4⟩
  icases (mvcc.api.revRd_true_iff E.γ).1 $$ Hrev with ⟨Hsl, Ht0⟩
  ihave Hmv : srvReqReader s E $$ [Hgs Hsl]
  · iunfold srvReqReader; iframe
  imod threadPool.giveBackL raftPoolN 1 γ₁ (srvLgReader s) ⊤ (fun _ _ => CoPset.mem_full)
    $$ [Hp1 Hl1 Hlg] with Ht1
  · iframe; iframe #
  imod threadPool.giveBackL srvRevokeInnerN 2 γ₂ iprop(srvLeadTimeReader s ∗ E.RD) ⊤
    (fun _ _ => CoPset.mem_full) $$ [Hp2 Hl2 Hlt HRD] with Ht2
  · iframe; iframe #
  imod threadPool.giveBackL srvRunN 3 γ₃
    iprop(srvReqReader s E ∗ srvReadReader s γr ∗ srvBemuReader s) ⊤
    (fun _ _ => CoPset.mem_full) $$ [Hp3 Hl3 Hmv Hrr Hbe] with Ht3
  · iframe; iframe #
  imodintro
  iapply (threadTok_level0 (GF := GF)).2
  iframe Ht0
  iapply (threadTokFrom_succ (GF := GF) 1 (by omega)).2
  iframe Ht1
  iapply (threadTokFrom_succ (GF := GF) 2 (by omega)).2
  iframe Ht2
  iapply (threadTokFrom_succ (GF := GF) 3 (by omega)).2
  iframe Ht3
  iapply (threadTokFrom_succ (GF := GF) 4 (by omega)).2
  iframe

end loan

end v3rpc
end EtcdGrove
end Perennial
